module
public import Density.Simplex
public import Density.PlanarFinal
public import Density.Asymptotics

@[expose] public section
noncomputable section
namespace Density.PaperIII
open Set

theorem theorem_1_4 {d : ℕ} [NeZero d] (C : Shape d) (P : Finset (E d)) (hp : 2 ≤ P.card) :
    (∃ q, C.family.VolumeBest P q) ∧
    (∀ δ, Closest P δ → ∀ q, C.family.VolumeBest P q →
      Metric.diam (C.region q) ≤ δ/(rootTwo d-1) ∧ C.family.n P q ≤ cap d) ∧
    2 ≤ C.K ∧ C.K ≤ C.L ∧ C.L ≤ uniformL d ∧ uniformL d ≤ cap d :=
  ⟨(C.compact_bound hp).1,(C.compact_bound hp).2,C.constants⟩

theorem theorem_1_5 :
    (uniformK 2 = 3 ∧ uniformL 2 = 4) ∧
    ∀ (C : Shape 2) (P : Finset (E 2)), 2 ≤ P.card →
      (∀ q, C.family.VolumeBest P q → C.family.n P q ≤ 4) ∧
      (∃ q, C.family.VolumeBest P q ∧ C.family.n P q ≤ 3) :=
  ⟨Plane.shape_constants,Plane.planar_copies⟩

theorem line : uniformK 1 = 2 ∧ uniformL 1 = 2 := by
  have h := (disk 1).constants.2.2.2
  norm_num [cap,rootTwo] at h
  have a := SecondOrder.ordered 1
  have b := Simplex.uniform_lower (d := 1)
  omega

theorem lower (d : ℕ) [NeZero d] : d+1 ≤ uniformK d ∧ d+1 ≤ uniformL d := Simplex.uniform_lower
end Density.PaperIII
