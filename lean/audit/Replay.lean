import Lean

/- Check declarations from the imported objects a second time. Neither
the index nor the multiplication library is in the starting environment. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules (args.toArray.map fun m =>
    {module := m.toName, importAll := true}) {}
  let full ← importModules #[{module := `CorollarySI, importAll := true},
                              {module := `SeparationSI, importAll := true},
                              {module := `ExamplesSI, importAll := true}] {}
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut modules : NameSet := {}
  let mut localCount := 0
  let mut excluded := 0
  for (name, info) in full.constants do
    if !base.contains name then
      let some index := full.getModuleIdxFor? name
        | throw (IO.userError s!"Unattributed declaration: {name}")
      let mod := full.header.moduleNames[index.toNat]!
      modules := modules.insert mod
      if info.isAxiom || info.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Unproved declaration: {name}")
      if info.isUnsafe || info.isPartial then
        unless name.toString.endsWith "._unsafe_rec" do
          throw (IO.userError s!"Unexpected unsafe or partial declaration: {name}")
        excluded := excluded + 1
      else
        if mod.toString.endsWith "SI" then localCount := localCount + 1
        declarations := declarations.insert name info
  IO.println s!"Replaying {declarations.size} declarations ({localCount} local) in {modules.size} modules; {excluded} generated unsafe recursors excluded."
  unless modules.size == 1494 do throw (IO.userError "Wrong replay coverage")
  let checked ← base.toKernelEnv.replay declarations
  for name in [`Shared.Scale.reduction, `ThinMatmul.WordRAM.charged_times,
               `Shared.Engine.exact_product, `Shared.reporting, `Shared.Parts.full_range,
               `Shared.separation] do
    unless declarations.contains name && (checked.find? name).isSome do
      throw (IO.userError s!"Missing theorem {name}")
  for (name, _) in declarations do
    unless (checked.find? name).isSome do throw (IO.userError s!"Replay skipped {name}")
  IO.println "Kernel replay passed."
