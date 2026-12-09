module
public import Density.Equality
public import Density.PaperIV
@[expose] public section
noncomputable section
open Metric Set MeasureTheory
namespace Density
theorem Shape.ball_of_a_eq {d : ℕ} [NeZero d] (C : Shape d) (e : C.a = unitVol d / 2^d) :
    ∃ p r, 0 < r ∧ C.carrier = closedBall p r := by
  have ne : C.carrier.Nonempty := by
    by_contra! he
    have t := C.positive
    simp [he] at t
  have h : Equality.Full (diam C.carrier) C.carrier := by
    refine ⟨C.diam_pos,C.compact.measurableSet,?_,fun _ hx _ hy =>
      dist_le_diam_of_mem C.compact.isBounded hx hy⟩
    rw [Shape.a,div_eq_iff (pow_pos C.diam_pos _).ne'] at e
    rw [e,div_pow]; ring
  obtain ⟨p,hp⟩ := Equality.ball_of_full h C.compact ne
  exact ⟨p,_,half_pos C.diam_pos,hp⟩

theorem PaperIV.only_disks : PaperIV.OnlyDisks := by
  intro C e
  apply C.ball_of_a_eq
  apply le_antisymm C.a_le
  rw [Plane.unit_area]
  obtain ⟨a,b⟩ := Plane.fixed C Grid.verified
  rcases e with h|h
  · rw [C.volume_suprema.1] at h
    have k : (C.K:ℝ) ≤ 3 := by exact_mod_cast a
    linarith [mul_le_mul_of_nonneg_left k C.a_pos.le]
  · rw [C.volume_suprema.2] at h
    have l : (C.L:ℝ) ≤ 4 := by exact_mod_cast b
    linarith [mul_le_mul_of_nonneg_left l C.a_pos.le]
end Density
