import Lean.Replay

open Lean

/- Use the same replay function as leanchecker. Start with only external imports,
then add the project modules in dependency order, including private proofs.
The original project environment supplies data only. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Density}] {}
  let mods := src.header.moduleNames.zip src.header.moduleData
  let project := mods.filter (fun p => (`Density).isPrefixOf p.1)
  unless project.any (fun p => p.1 == `Density) do
    throw <| IO.userError "Missing project root"
  let mut imports : Array Import := #[]
  for (_, md) in project do
    for i in md.imports do
      unless (`Density).isPrefixOf i.module || imports.any (fun j => j.module == i.module) do
        imports := imports.push {module := i.module}
  let base ← importModules imports {}
  if base.header.moduleNames.any (fun n => (`Density).isPrefixOf n) then
    throw <| IO.userError "The starting environment already contains project modules"
  let mut env := base.toKernelEnv
  let mut num := 0
  let mut skipped := 0
  for (m, md) in project do
    let mut entries : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw <| IO.userError s!"Skipped proof {ci.name}"
        skipped := skipped + 1
      if ci.isTheorem then num := num + 1
      entries := entries.insert ci.name ci
    IO.println s!"replaying {m} ({entries.size} entries)"
    (← IO.getStdout).flush
    env ← env.replay entries
    for ci in md.constants do
      if ci.isTheorem then
        let some (.thmInfo th) := env.find? ci.name
          | throw <| IO.userError s!"Missing theorem {ci.name}"
        unless th.type == ci.type && th.levelParams == ci.levelParams do
          throw <| IO.userError s!"Theorem mismatch {ci.name}"
  IO.println s!"Replayed {project.size} modules, {num} theorem entries. Unsafe or partial non-theorem entries skipped by Lean replay: {skipped}."
  IO.println "All project modules replayed successfully."
