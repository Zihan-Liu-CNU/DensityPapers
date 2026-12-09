import Density
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashMap Name Name := {}
  for (m,md) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Density).isPrefixOf m do continue
    for ci in md.constants do
      if ci.isPartial || ci.isUnsafe then IO.println s!"skipped {m} {ci.name}"
      if ci.isTheorem then
        if let some old := seen[ci.name]? then IO.println s!"duplicate {ci.name} {old} {m}"
        let some i := env.getModuleIdxFor? ci.name | throwError "missing"
        let owner := env.header.moduleNames[i]!
        if !( (`Density).isPrefixOf owner) then IO.println s!"external owner {ci.name} {owner}"
        seen := seen.insert ci.name m
  IO.println s!"distinct {seen.size}"
