# SetIntersection with one shared array — Lean 4.35.0-rc2

Start at [`Shared.reporting`](TheoremSI.lean) and
[`Shared.Parts.full_range`](CorollarySI.lean). The first result takes one
arithmetic supplier before the input size, and one index per family before
the two handles. For sufficiently large membership budgets `n`, the reader
returns a list without repetitions whose finite set is exactly `F i ∩ F j`.
The bounds on the defined charges are `O(n²)` for construction,
`O(n^(183/99))` for storage and `O(n^(14/99) + |F i ∩ F j|)` for a query.
The second theorem treats every fixed real `0 < τ < 1`, with
`T = ⌈n^τ⌉` and saving `min (τ/14) ((1-τ)/85)`.

[`Shared.separation`](SeparationSI.lean) uses a bounded private window.
For every fixed pair of natural numbers `C,k`, eventually
`C (1+⌊log₂ n⌋)^k storage T < n²`, where `T = 4^(14r)` and
`4^(99r) ≤ n < 4^(99(r+1))`. The schedule `r` is chosen before the family.
`Words.private_window` proves equality with the abstract reader using
`84r+4` bits for the sums, corrections and leaf tests. It performs two
addressed writes on a deletion. See [WordsSI](WordsSI.lean).

## What the cost statements mean

Read [the definitions of the charges](ChargesSI.lean) before interpreting
the theorem. These are mathematical bounds in an array and loop model.
They count the actual factor dimensions, the actual sum of squared window
areas, the long-pair count, rare copies, padded tables, vectors and scratch
allowances. `Installed.ready` includes the supplier's `Paid` and `IntegerRun`
statements for each positive inner dimension. These are the charges defined
in the pinned arithmetic development. Its `Space` predicate bounds address
capacity and word size. The query scratch allowance budgets the product
time bound in words; it is not a verified live allocation trace.

`Index.query` takes the stored tables and a multiplier. It does not take the
original family. Theorems concern mathematical functions and arrays, not
the speed of evaluating Lean lists. `Finset.toList`, equality on names,
row-major indexing, membership tests, sparse directory lookup, and
selection of witnesses stand for their mathematical operations. Handles
are any finite type. Empty sets represent missing identifiers. Names have
decidable equality and an inhabitant for the unused table slots.

In particular, the construction proof is existential and uses classical
choice among finite alternatives. It proves that the choices exist and
that the stated formulas are small. It does **not** compile preprocessing,
derive those charges by counting instructions of a fixed RAM program, or
prove that an allocator, sorting code and directory representation meet
them. The reader's private arithmetic words are finite; handles, original
names, other addresses and the control stack are abstract. This is not an
end-to-end instruction-level refutation in a specified word-RAM semantics.

## Proof map

* [Walk](WalkSI.lean) and [examples](ExamplesSI.lean): the pending-list
  invariant, recognition by one label sum, and a walk with one unit of
  fuel per start or deletion. The examples exercise Table 1, an empty
  window and the obstruction from parallel edges.
* [Components](ComponentsSI.lean) and [drawings](DrawingSI.lean): after
  a join, every nonempty edge subset has a leaf away from a specified
  vertex in each occupied component. The total of component sizes over
  vertices grows by twice the price. Two successive minima suffice to
  serve at least half the waiting pairs.
* [Windows](WindowSI.lean), [letters](LettersSI.lean), [address bits](BitsSI.lean)
  and [assembly](AssemblySI.lean): each endpoint contributes one rectangle.
  A single Mathlib product over all nonzero restrictions subtracts other
  layers. Its width is bounded using the number of visible cells and the
  sum of `2^agreements` over **all** other retained layouts.
* [Groups](GroupsSI.lean), [directory](DirectorySI.lean) and
  [reader](ReaderSI.lean): `Scale.reduction` constructs one certified index
  without importing multiplication. `Ticket.Sound` is its local contract.
  The proof permits extra empty stages, pads the drawings with all kept
  names, and permits any injection of eligible lists into groups of the
  required capacity. It need not reproduce a particular tie-break.
* [Gap](GapSI.lean) absorbs even the extra logarithm in the padded count.
  The exact choice is `β = log₂(12799/100)/14`. The reduction holds for
  all finite parameters satisfying its inequalities; the eventual results
  do not give a practical crossover size.
* [Arithmetic](ArithmeticSI.lean) specializes `ThinMatmul.WordRAM.charged_times`
  to outside exponents 1 and entries bounded by `B³`. The bridge flattens
  both factors, uses `Signed.integer`, and reads the exact Mathlib product
  in row order. Width zero bypasses the supplier. No multiplication
  hypothesis is needed in the final statements.
* [Installation](InstalledSI.lean), [accounting](ChargesSI.lean),
  [bounds](BoundsSI.lean) and [main result](TheoremSI.lean) connect the
  reader to the normalized counts. Constants are deliberately loose.
* [Partition](PartitionSI.lean), [rounding](RegimeSI.lean) and
  [corollary](CorollarySI.lean): parts are disjoint by name. A part is
  closed once half full; large names can have their own part or, above the
  budget, a support list. Dyadic rounding changes constant factors. Each
  ordinary part has a `Budget` proof; the envelope reserves a full local
  charge even for support lists.

## Rebuild

Use Python 3.11 or newer and the Linux Lean release in `lean-toolchain`.
Use clean, separate checkouts of
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55)
and [Uznański's thinmatmul](https://github.com/izulin/thinmatmul/tree/f0ff8b1c08585df3914ebe0dfd036a4f5131fe49).
The latter is an external dependency, not bundled. Only the `RamCharged`
import closure is needed. From the extracted directory:

```sh
sha256sum -c SHA256SUMS
SRC=$PWD
MATHLIB=/absolute/path/to/mathlib4
THIN=/absolute/path/to/thinmatmul/formalization
mods=$(python3 -B verify.py --mathlib "$MATHLIB" --thin "$THIN" --imports)
(cd "$MATHLIB" && lake exe cache get $mods)
python3 -B verify.py --mathlib "$MATHLIB" --thin "$THIN" --jobs 3
```

`--imports` lists the required external cache roots. The verifier checks
the compiler revision, Mathlib dependency manifest, digest of all 1,472
upstream source files and local manifest. It compiles in a fresh temporary
directory, with warnings fatal on the local modules, and executes
[Check.lean](audit/Check.lean) and [Replay.lean](audit/Replay.lean). Use
`TMPDIR` on a filesystem with space for the generated objects. The optional
`--upstream-objects DIR` reuses an already compiled `RamCharged` closure;
the check on the filenames is not verification of object provenance.
Omit that option for an independent build from source.

The axiom audit covers every local declaration and follows dependencies
of the final theorems. The separate replay starts with Mathlib and the
standard library, then submits the safe declarations of **both** projects
to Lean's kernel again. It excludes generated unsafe compiler recursors.
The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
