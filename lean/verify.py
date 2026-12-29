"""Compile against pinned sources, audit axiom use and replay the union in Lean's kernel."""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = "11acb17ec6b07a8f9e9173e6845197929540936b"
MATHLIB = "87a66cd9524871ecee488615262236e366330c8db26ee62965d92aa9a7d88fa7"
THIN = "afc2e4d2b93a1d9f9ca436c4b6479cd5b227e89c7394d0694b31f854f8e498b1"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sources(thin):
    paths = {}
    for root in [thin / "lean", thin / "lean-real", ROOT]:
        files = list(root.glob("*.lean"))
        if root == thin / "lean":
            files.extend((root / "ThinMatmul").rglob("*.lean"))
        for path in files:
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            paths[name] = root, path
    deps = {}
    external = set()

    def visit(name):
        if name in deps:
            return
        _, path = paths[name]
        deps[name] = []
        for dep in re.findall(r"^(?:public )?import\s+([\w.]+)", path.read_text(), re.M):
            if dep == "Std" or dep.startswith("Mathlib."):
                external.add(dep)
            else:
                visit(dep)
                deps[name].append(dep)

    visit("RamCharged")
    upstream = set(deps)
    sums = "".join(f"{digest(p)}  {p.relative_to(thin).as_posix()}\n"
                   for p in sorted(paths[name][1] for name in upstream))
    if len(upstream) != 1472 or sha256(sums.encode()).hexdigest() != THIN:
        raise ValueError("Wrong thinmatmul sources")
    for name in ["CorollarySI", "SeparationSI", "ExamplesSI"]:
        visit(name)
    if (set(deps) - upstream != {p.stem for p in ROOT.glob("*.lean")}
            or len(deps) != 1494):
        raise ValueError("Missing or unreachable module")
    return paths, deps, upstream, sorted(external)


def verify(args, obj):
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        checksum, path = line.split("  ")
        if digest(ROOT / path) != checksum:
            raise ValueError(f"Wrong local source: {path}")
    if digest(args.mathlib / "lake-manifest.json") != MATHLIB:
        raise ValueError("Wrong Mathlib manifest")
    lean = shutil.which(args.lean)
    if not lean or subprocess.check_output([lean, "--githash"], text=True).strip() != LEAN:
        raise ValueError("Use the release build of Lean 4.35.0-rc2")
    lean = Path(lean).absolute()
    paths, deps, upstream, external = sources(args.thin)
    packages = args.mathlib / ".lake/packages"
    libs = [args.mathlib, *sorted(p for p in packages.iterdir() if p.is_dir())]
    libpaths = [p / ".lake/build/lib/lean" for p in libs]
    # Fresh local objects only. A previously built upstream tree may be
    # used explicitly; both sets of declarations still undergo replay.
    if args.upstream_objects:
        libpaths.insert(0, args.upstream_objects)
        if {p.relative_to(args.upstream_objects).with_suffix("").as_posix().replace("/", ".")
                for p in args.upstream_objects.rglob("*.olean")} != upstream:
            raise ValueError("Upstream objects must be exactly the RamCharged closure")
        deps = {k: [n for n in ds if n not in upstream]
                for k, ds in deps.items() if k not in upstream}
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *libpaths])),
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    strict = ["-DautoImplicit=false", "-DwarningAsError=true"]

    def build(name):
        root, source = paths[name]
        target = obj / source.relative_to(root).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-DautoImplicit=false"] if name in upstream else strict
        subprocess.run([lean, "-j1", *flags, "-o", target, source.relative_to(root)],
                       cwd=root, env=env, check=True)

    order = TopologicalSorter(deps)
    order.prepare()
    running = {}
    completed = 0
    print(f"Verified pins. Compiling {len(deps)} modules.", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                running[pool.submit(build, name)] = name
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                future.result()
                order.done(running.pop(future))
                completed += 1
                if completed % 100 == 0:
                    print(f"{completed}/{len(deps)}", flush=True)
    subprocess.run([lean, "-j2", *strict, "audit/Check.lean"], cwd=ROOT, env=env, check=True)
    subprocess.run([lean, "-j2", "-DwarningAsError=true", "--run", "audit/Replay.lean", *external],
                   cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib", required=True, type=Path, help="built Mathlib checkout")
    cli.add_argument("--thin", required=True, type=Path, help="thinmatmul/formalization")
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--imports", action="store_true", help="print required Mathlib modules only")
    cli.add_argument("--upstream-objects", type=Path, help="optional exact prebuilt external closure")
    args = cli.parse_args()
    args.thin = args.thin.resolve()
    args.mathlib = args.mathlib.resolve()
    if args.upstream_objects:
        args.upstream_objects = args.upstream_objects.resolve()
    if args.imports:
        print(" ".join(m for m in sources(args.thin)[3] if m != "Std"))
    else:
        with TemporaryDirectory(prefix="shared-index-") as tmp:
            verify(args, Path(tmp).resolve())
