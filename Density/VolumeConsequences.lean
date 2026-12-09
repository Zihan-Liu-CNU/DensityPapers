module

public import Density.Planar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density
namespace Shape
variable {d : ℕ} [NeZero d] (C : Shape d)
theorem a_le : C.a ≤ unitVol d / 2^d := by
  have h := Polar.isodiametric C.compact.measurableSet C.diam_pos.le
    (fun _ hx _ hy => dist_le_diam_of_mem C.compact.isBounded hx hy)
  rw [div_pow] at h
  rw [a,div_le_iff₀ (pow_pos C.diam_pos _)]
  exact h.trans (by apply le_of_eq; ring)

def ratios : Set ℝ :=
  {r | ∃ P δ q j, Closest P δ ∧ C.family.Best P q ∧ C.family.Best P j ∧
    C.W δ q / C.W δ j = r}

omit [NeZero d] in
theorem ratio_counts {P : Finset (E d)} {δ : ℝ} {q j} (h : Closest P δ)
    (hq : C.family.Best P q) (hj : C.family.Best P j) :
    C.W δ q / C.W δ j = (C.family.n P q : ℝ) / C.family.n P j := by
  rw [C.factor h hq,C.factor h hj,C.rate_eq hq hj]
  have := C.a_pos
  have := C.rate_pos hj
  have := h.pos
  field_simp

/-- Paper IV, Corollary 2.3. Taking all ordered optimal pairs gives
the same maximum as taking the largest and smallest on each input. -/
theorem ratio_max : IsGreatest C.ratios ((C.L:ℝ)/2) := by
  constructor
  · obtain ⟨P,δ,q,h,hq,he⟩ := C.volume_theorem.2.1.1
    have hn : (C.family.n P q:ℝ) ≤ C.L :=
      Nat.cast_le.mpr (le_csSup (C.bounded false) ⟨P,δ,q,h,hq,rfl⟩)
    have hv := (C.bounds h hq.1).2
    have ha := C.a_pos
    have eq : (C.family.n P q:ℝ) = C.L := le_antisymm hn
      (le_of_mul_le_mul_left (by linarith) ha)
    have hp : 0 < (C.family.n P q:ℝ) := by
      exact_mod_cast (show 0 < C.family.n P q from lt_of_lt_of_le (by decide) hq.1.1)
    have base : C.rate P q * δ^d = 2 := by
      rw [C.factor h hq.1,← eq,div_eq_div_iff
        (mul_pos (C.rate_pos hq.1) (pow_pos h.pos _)).ne' two_ne_zero] at he
      exact (mul_left_cancel₀ (mul_pos ha hp).ne' he).symm
    obtain ⟨j,hj,h2⟩ := (C.baseline_eq h hq.1).mp base
    exact ⟨P,δ,q,j,h,hq.1,hj,by rw [C.ratio_counts h hq.1 hj,eq,h2,Nat.cast_ofNat]⟩
  · rintro _ ⟨P,δ,q,j,h,hq,hj,rfl⟩
    rw [C.ratio_counts h hq hj]
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (le_csSup (C.bounded false) ⟨P,δ,q,h,⟨hq,by simp⟩,rfl⟩)) two_pos (by exact_mod_cast hj.1)

theorem global_upper {v : ℝ} {low : Bool} (hv : v ∈ C.volumes low) :
    v ≤ unitVol d * (uniformL d:ℝ) / 2^(d+1) := by
  obtain ⟨P,δ,q,h,hq,rfl⟩ := hv
  have hn : C.family.n P q ≤ C.L := le_csSup (C.bounded false)
    ⟨P,δ,q,h,⟨hq.1,by simp⟩,rfl⟩
  have hu := hn.trans C.constants.2.2.1
  have a := mul_le_mul C.a_le (Nat.cast_le.mpr hu) (Nat.cast_nonneg _) (C.a_pos.le.trans C.a_le)
  exact (C.bounds h hq.1).2.trans ((div_le_div_of_nonneg_right a two_pos.le).trans
    (by rw [pow_succ]; apply le_of_eq; ring))
end Shape

namespace Plane
theorem unit_area : unitVol 2 = Real.pi := by
  rw [unitVol,measureReal_def,EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

/-- Paper IV, Theorem 1.5, exact suprema over shapes, achieved by the disk. -/
theorem volume_values (tests : Grid.Tests) :
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes true))) (3*Real.pi/8) ∧
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes false))) (Real.pi/2) := by
  obtain ⟨hk,hl⟩ := disk_exact tests
  have bound (C : Shape 2) : C.a ≤ Real.pi/4 := by
    simpa [unit_area,show (2:ℝ)^2=4 by norm_num] using C.a_le
  constructor
  · refine ⟨⟨disk 2,?_⟩,?_⟩
    · dsimp only
      rw [(disk 2).volume_suprema.1,hk,disk_a,unit_area]
      push_cast
      ring
    · rintro _ ⟨C,rfl⟩
      dsimp only
      rw [C.volume_suprema.1]
      have h : (C.K:ℝ) ≤ 3 := by exact_mod_cast (fixed C tests).1
      linarith [mul_le_mul_of_nonneg_left h C.a_pos.le,bound C]
  · refine ⟨⟨disk 2,?_⟩,?_⟩
    · dsimp only
      rw [(disk 2).volume_suprema.2,hl,disk_a,unit_area]
      push_cast
      ring
    · rintro _ ⟨C,rfl⟩
      dsimp only
      rw [C.volume_suprema.2]
      have h : (C.L:ℝ) ≤ 4 := by exact_mod_cast (fixed C tests).2
      linarith [mul_le_mul_of_nonneg_left h C.a_pos.le,bound C]
end Plane
end Density
