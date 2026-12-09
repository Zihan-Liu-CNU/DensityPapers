import Density
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut ns : Array Name := #[]
  let mut named := 0
  let mut modules : NameSet := {}
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx]!
    unless (`Density).isPrefixOf modName do continue
    modules := modules.insert modName
    if let .axiomInfo _ := ci then
      throwError "Unexpected project axiom {n} in {modName}"
    unless ci.isTheorem do continue
    ns := ns.push n
    if (`Density).isPrefixOf n && !n.isInternal then named := named + 1
  if ns.isEmpty then throwError "No project theorems found"
  for n in ns.qsort Name.lt do
    let axs ← collectAxioms n
    for a in axs do
      unless allowed.contains a do
        throwError "Unexpected dependency {a} in {n}"
    IO.println s!"{n}  {axs}"
  IO.println s!"Audited {ns.size} theorem declarations across {modules.toList.length} project modules."
  IO.println s!"Of these, {named} are named non-internal declarations under Density."
  IO.println "No axioms outside propext, Classical.choice and Quot.sound."

#print axioms Density.Grid.verified
#print axioms Density.Exact.verified
#print axioms Density.PaperI.theorem_1_4
#print axioms Density.PaperIII.theorem_1_5
#check Density.PaperII.theorem_1
#check Density.PaperII.four_classification
#check Density.PaperIV.only_disks
#check Density.PaperIV.theorem_1_6
#check Density.PaperV.proposition_5
#check Density.PaperV.exact_excess
#check Density.SecondOrder.Quantitative
#print axioms Density.PaperII.theorem_1
#print axioms Density.PaperIV.only_disks
#print axioms Density.PaperV.exact_excess
#check Density.SecondOrder.sharp_upper
#check Density.SecondOrder.corollary_bound
#check Density.PaperV.volume_asymptotics
#check Density.Growth.convex_asymptotics
#check Density.Growth.improves_high
#print axioms Density.SecondOrder.sharp_upper
#check Density.Design.lemma_10
#check Density.Design.dimension_975
#check Density.SecondOrder.both_limits
#check Density.SecondOrder.quantitative_of_prime_window
#check Density.PaperV.second_coefficient
#check Density.PaperV.convex_first_order
#check Density.PaperV.expansion_of_prime_window
#print axioms Density.SecondOrder.both_limits
#print axioms Density.PaperV.second_coefficient
#check Density.PaperI.theorem_1_4
#check Density.PaperI.theorem_1_5
#check Density.Packing.all_bounds
#check Density.Packing.corollary_5
#check Density.Packing.common
#check Density.PaperIII.theorem_1_4
#check Density.PaperIII.theorem_1_5
#check Density.PaperIV.theorem_1_4
#check Density.PaperIV.theorem_1_5
#check Density.PaperIV.proposition_3_1
#check Density.PaperIV.square_converse
#check Density.Prism.proposition_5_1
#check Density.PaperIV.lemma_5_2
#check Density.PaperIV.theorem_5_3
#check Density.PaperV.lemma_7
#check Density.Design.proposition_11
#check Density.PaperV.corollary_2
#print Density.SecondOrder.Gap12
#check Density.PaperV.theorem_1
#check Density.PaperV.theorem_3
#print axioms Density.PaperV.theorem_1
#print axioms Density.PaperV.theorem_3
#print axioms Density.Design.proposition_11
#print axioms Density.Prism.sets
#check Density.PaperIV.disk_iff
#check Density.PaperV.proposition_5_rho
#check Density.PaperV.tie_threshold
#check Density.PaperV.uniform_expansion
#print axioms Density.PaperV.corollary_2
#print axioms Density.Design.dimension_975
#print axioms Density.PaperV.convex_first_order
