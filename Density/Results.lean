module

public import Density.Isodiametric
public import Density.Near
public import Density.Sharp

@[expose] public section

/-! Main unconditional statements, with the Euclidean inequality discharged. -/
noncomputable section
open Metric Set MeasureTheory
open scoped Classical
namespace Density

theorem cap_formula {d : ℕ} (hd : 0 < d) :
    cap d = ⌊(1 - (2:ℝ) ^ (-(1:ℝ)/d)) ^ (-(d:ℝ))⌋₊ := by
  have h : 1 < rootTwo d := Real.one_lt_rpow (by norm_num) (by positivity)
  have hp : 0 < rootTwo d := by linarith
  have he : 1+1/(rootTwo d-1) = (1-(rootTwo d)⁻¹)⁻¹ := by
    have := sub_pos.mpr h
    field_simp
    ring
  rw [cap,he,inv_pow,neg_div,one_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by
      change 0 ≤ 1-(rootTwo d)⁻¹
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le)),Real.rpow_natCast]
  rfl

/-- Point count per actual Lebesgue volume, on exactly the same feasible region. -/
def Family.VolumeBest {d : ℕ} {ι : Type} (F : Family d ι) (P : Finset (E d)) (i : ι) :=
  2 ≤ F.n P i ∧ ∀ j, 2 ≤ F.n P j →
    (F.n P j : ℝ) / volume.real (F.region j) ≤ (F.n P i : ℝ) / volume.real (F.region i)

theorem Family.volume_iff {d : ℕ} {ι : Type} (F : Family d ι) {v : ℝ} (hv : 0 < v)
    (he : ∀ j, volume.real (F.region j) = F.cost j * v) (P : Finset (E d)) (i : ι) :
    F.VolumeBest P i ↔ F.Best P i := by
  simp only [VolumeBest,Best,score,he,div_mul_eq_div_div,div_le_div_iff_of_pos_right hv]

variable {d : ℕ} [NeZero d]
theorem balls_volume_iff (P : Finset (E d)) (b : Ball d) :
    (balls d).VolumeBest P b ↔ (balls d).Best P b := by
  apply Family.volume_iff _ (unitVol_pos d)
  intro j
  change volume.real (closedBall j.c j.r) = _
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball,ballVol _ j.pos]
  rfl

namespace Shape
variable (C : Shape d)
omit [NeZero d] in
theorem volume_iff (P : Finset (E d)) (q : Copy d) :
    C.family.VolumeBest P q ↔ C.family.Best P q :=
  C.family.volume_iff C.positive C.volume_region P q

/-- Paper III, Theorem 1.4. The diameter and count bounds hold simultaneously. -/
theorem compact_bound {P : Finset (E d)} (hp : 2 ≤ P.card) :
    (∃ q, C.family.VolumeBest P q) ∧
    ∀ δ, Closest P δ → ∀ q, C.family.VolumeBest P q →
      diam (C.region q) ≤ δ/(rootTwo d-1) ∧ C.family.n P q ≤ cap d := by
  obtain ⟨q,hq⟩ := C.exists_best hp
  refine ⟨⟨q,(C.volume_iff P q).mpr hq⟩,fun δ h j hj => ?_⟩
  rw [C.diam_region]
  exact C.universal (Polar.euclidean d) (NeZero.pos d) h ((C.volume_iff P j).mp hj)

theorem bounded (low : Bool) : BddAbove (C.counts low) :=
  C.count_bounded (Polar.euclidean d) (NeZero.pos d) low

theorem constants : 2 ≤ C.K ∧ C.K ≤ C.L ∧ C.L ≤ uniformL d ∧ uniformL d ≤ cap d := by
  have hu := uniform_bound (NeZero.pos d) (Polar.euclidean d)
  have lmem := Nat.sSup_mem ⟨2,(C.two_input false).1⟩ (C.bounded false)
  have umem : (C.L : ℕ) ∈ uniformCounts d false := mem_iUnion.mpr ⟨C,lmem⟩
  refine ⟨le_csSup (C.bounded true) (C.two_input true).1,?_,le_csSup hu umem,?_⟩
  · obtain ⟨P,δ,q,h,hq,he⟩ := Nat.sSup_mem ⟨2,(C.two_input true).1⟩ (C.bounded true)
    exact le_csSup (C.bounded false) ⟨P,δ,q,h,⟨hq.1,by simp⟩,he⟩
  · obtain ⟨B,P,δ,q,h,hq,he⟩ := mem_iUnion.mp (Nat.sSup_mem ⟨_,umem⟩ hu)
    exact he.ge.trans (B.universal (Polar.euclidean d) (NeZero.pos d) h hq.1).2

theorem line (B : Shape 1) : B.K = 2 ∧ B.L = 2 := by
  obtain ⟨h1,h2,h3,h4⟩ := B.constants
  norm_num [cap,rootTwo] at h4
  omega

/-- Paper IV, Theorem 1.4. No extra geometric hypothesis. -/
theorem volume_theorem :
    IsLUB (C.volumes true) (C.a * C.K / 2) ∧
    IsGreatest (C.volumes false) (C.a * C.L / 2) ∧
    (C.a * C.K / 2 ∈ C.volumes true ↔ C.K = 2) ∧ IsLeast (C.volumes false) C.a :=
  C.fixed_shape (Polar.euclidean d)

theorem volume_suprema :
    sSup (C.volumes true) = C.a * C.K / 2 ∧ sSup (C.volumes false) = C.a * C.L / 2 :=
  ⟨C.volume_theorem.1.csSup_eq ⟨_,(C.two_input true).2⟩,
    C.volume_theorem.2.1.isLUB.csSup_eq ⟨_,(C.two_input false).2⟩⟩

/-- Paper V, Theorem 3, the full finite chain of inequalities. -/
theorem near_theorem {P : Finset (E d)} {δ : ℝ} (h : Closest P δ)
    {q} (hq : C.family.VolumeBest P q) {x y}
    (hx : x ∈ hits P (C.region q)) (hy : y ∈ hits P (C.region q)) (hne : x ≠ y) :
    1 ≤ dist x y / δ ∧ dist x y / δ ≤ diam (C.region q) / δ ∧
    diam (C.region q) / δ ≤ threshold d (uniformL d) := by
  have hb := (C.volume_iff P q).mp hq
  obtain ⟨a,b,_⟩ := C.near (NeZero.pos d) h hb hx hy hne
  exact ⟨a,b,C.uniform_near (NeZero.pos d)
    (uniform_bound (NeZero.pos d) (Polar.euclidean d)) h hb⟩
end Shape
end Density
