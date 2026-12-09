module
public import Density.ConvexVolume
@[expose] public section
namespace Density.Prism
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- A rational rotation of the bottom square permits exact finite tests. -/
def table : Fin 8 → Fin 3 → ℚ :=
  ![![1/2,1/2,421/1000],![1/2,-1/2,421/1000],![-1/2,-1/2,421/1000],![-1/2,1/2,421/1000],
    ![8119/11482,1/11482,-421/1000],![-1/11482,8119/11482,-421/1000],
    ![-8119/11482,-1/11482,-421/1000],![1/11482,-8119/11482,-421/1000]]
def ds (i j : Fin 8) := ∑ k, (table i k-table j k)^2
def far (S : Finset (Fin 8)) (a : ℚ) := ∃ i ∈ S, ∃ j ∈ S, a^2 ≤ ds i j
instance (S : Finset (Fin 8)) (a : ℚ) : Decidable (far S a) := by unfold far; infer_instance

theorem norms : ∀ i, (∑ k, table i k ^2) = 677241/1000000 := by decide +kernel
theorem pairs : ∀ i j, ds i j ≤ (156/100)^2 ∧ (i ≠ j → 1 ≤ ds i j) := by decide +kernel
theorem triples : ∀ i j k, ds i j ≤ (101/100)^2 ∨ ds j k ≤ (101/100)^2 ∨
    ds k i ≤ (101/100)^2 := by decide +kernel
theorem sets : ∀ S ∈ (Finset.univ : Finset (Fin 8)).powerset,
    (4 ≤ S.card → far S (14/10)) ∧ (6 ≤ S.card → far S (155/100)) := by decide +kernel

end Density.Prism
