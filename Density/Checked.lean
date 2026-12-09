module
public import Density.Checks
@[expose] public section
namespace Density.Exact

-- Keep the kernel's reduction cache local to one dimension.
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

private theorem dim4 : (checked 4 && radiusCheck 4) = true := by decide +kernel
private theorem dim5 : (checked 5 && radiusCheck 5) = true := by decide +kernel
private theorem dim6 : (checked 6 && radiusCheck 6) = true := by decide +kernel
private theorem dim7 : (checked 7 && radiusCheck 7) = true := by decide +kernel
private theorem dim8 : (checked 8 && radiusCheck 8) = true := by decide +kernel
private theorem dim9 : (checked 9 && radiusCheck 9) = true := by decide +kernel
private theorem dim10 : (checked 10 && radiusCheck 10) = true := by decide +kernel
private theorem dim11 : (checked 11 && radiusCheck 11) = true := by decide +kernel

/-- All inputs to the proved geometric exclusion theorem. -/
theorem verified : (List.range' 4 8).all (fun d => checked d && radiusCheck d) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  simp only [List.mem_range'] at hd
  have lo : 4 ≤ d := by omega
  have hi : d ≤ 11 := by omega
  interval_cases d
  · exact dim4
  · exact dim5
  · exact dim6
  · exact dim7
  · exact dim8
  · exact dim9
  · exact dim10
  · exact dim11

theorem checks (d : ℕ) (lo : 4 ≤ d) (hi : d ≤ 11) : checked d = true ∧ radiusCheck d = true := by
  have mem : d ∈ List.range' 4 8 := by interval_cases d <;> decide
  have h := List.all_eq_true.mp verified d mem
  simpa only [Bool.and_eq_true] using h
end Density.Exact
