module
public import Density.Classification
public import Density.Certificate

@[expose] public section
noncomputable section
namespace Density.PaperII

/-- Dimension-three estimate, proved in PaperII.three_upper. -/
def ThreeUpper : Prop := ∀ (P : Finset (E 3)) b,
  (balls 3).Best P b → (balls 3).n P b ≤ 6

/-- Proved in PaperII.four_rigidity. Here ±v_i are the four antipodal pairs. -/
def FourRigidity : Prop :=
  ∀ (P : Finset (E 4)) δ, Closest P δ → ∀ b, (balls 4).Best P b →
    (balls 4).n P b = 8 →
    ∃ v : Fin 4 → E 4, (∀ i, ‖v i‖ = b.r) ∧
      (∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) ∧
      ∀ z, z ∈ hits P (Metric.closedBall b.c b.r) ↔
        ∃ i, z = b.c + v i ∨ z = b.c - v i

theorem three_of_upper (h : ThreeUpper) : (disk 3).K = 6 ∧ (disk 3).L = 6 := by
  obtain ⟨P,_,q,_,hq,he⟩ := Nat.sSup_mem ⟨2,((disk 3).two_input false).1⟩
    ((disk 3).bounded false)
  have le : (disk 3).L ≤ 6 :=
    he.ge.trans ((disk_n _ _).le.trans (h P _ ((disk_best _ _).mp hq.1)))
  have a := oct_lower
  have b := (disk 3).constants.2.1
  omega

/-- Reusable implication. PaperII.theorem_1 supplies both inputs. -/
theorem counts_of_estimates (three : ThreeUpper) (large : ∀ d, 4 ≤ d → Sharp.LargeCase d) :
    ((disk 3).K = 6 ∧ (disk 3).L = 6) ∧
    ((disk 4).K = 2 ∧ (disk 4).L = 8) ∧
    ∀ d [NeZero d], 5 ≤ d → (disk d).K = 2 ∧ (disk d).L = 2 := by
  refine ⟨three_of_upper three,?_,?_⟩
  · simpa using Sharp.constants (d := 4) (by decide) (large 4 (by decide))
  · intro d _ hd
    simpa [show d ≠ 4 by omega] using Sharp.constants (d := d) (by omega) (large d (by omega))
end Density.PaperII
