import CorollarySI
import SeparationSI
import ExamplesSI
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#check Shared.Scale.reduction
#check Shared.reporting
#check Shared.Parts.full_range
#check Shared.separation
#print axioms Shared.Scale.reduction
#print axioms Shared.Engine.exists_verified
#print axioms Shared.Engine.exact_product
#print axioms Shared.reporting
#print axioms Shared.Parts.full_range
#print axioms Shared.separation

set_option maxRecDepth 10000
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if let some i := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[i.toNat]!
      if mod.toString.endsWith "SI" then
        seen := seen.insert mod
        count := count + 1
        for ax in ← Lean.collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {name}"
  unless seen.size == 22 do throwError "Wrong module count {seen.size}"
  logInfo m!"Axiom audit: {count} local declarations in {seen.size} modules."
  let traceProof (root : Name) : Elab.Command.CommandElabM NameSet := do
    let mut visited : NameSet := {}
    let mut pending := [root]
    while !pending.isEmpty do
      let nm := pending.head!
      pending := pending.tail!
      if visited.contains nm then continue
      visited := visited.insert nm
      if let some i := env.getModuleIdxFor? nm then
        if seen.contains env.header.moduleNames[i.toNat]! then
          if let some info := env.find? nm then
            pending := info.getUsedConstantsAsSet.toList ++ pending
    return visited
  let reduction ← traceProof ``Shared.Scale.reduction
  unless !(reduction.contains ``ThinMatmul.WordRAM.charged_times) do
    throwError "Arithmetic dependency inside reduction"
  for root in #[``Shared.reporting, ``Shared.Parts.full_range, ``Shared.separation] do
    let reachable ← traceProof root
    for dep in #[``Shared.Scale.reduction, ``Shared.walk_correct, ``Shared.Bank.product,
                 ``Shared.half, ``Shared.layouts, ``Shared.Bits.cells,
                 ``Shared.Scale.enough, ``Shared.Engine.exact_product,
                 ``ThinMatmul.WordRAM.charged_times, ``Shared.Scale.Installed.areaSum,
                 ``Shared.Scale.Installed.factorSum, ``Shared.Scale.Installed.query_bound] do
      unless reachable.contains dep do throwError "{root} missed {dep}"
    if root == ``Shared.separation then
      unless reachable.contains ``Shared.Words.private_window do
        throwError "Separation missed the bounded reader"
    logInfo m!"Checked dependencies of {root}."
