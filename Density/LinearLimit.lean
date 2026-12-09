module
public import Density.Bootstrap
@[expose] public section
noncomputable section
open Set Metric Filter Real
open scoped Classical Topology
namespace Density.SecondOrder
open MatrixBound

theorem negligible (k : ℕ) :
    Tendsto (fun d : ℕ => log (d:ℝ)^k / (d:ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    ((isLittleO_log_rpow_rpow_atTop (s := 1) (k:ℝ) one_pos).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

def tau (d : ℕ) := 8*log (d:ℝ)/d
theorem eventually_good : ∀ᶠ d : ℕ in atTop,
    0 < tau d ∧ tau d < 1 ∧ B (d+2)*tau d^3*(1+tau d) ≤ 1/2 ∧
    ((d:ℝ)+1)*(4*B (d+2)) < (d:ℝ)^4 ∧ ((d:ℝ)+1)*tau d^2 ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop 64,log_top.eventually (eventually_gt_atTop 0),
    (negligible 1).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    (negligible 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/256)),
    (negligible 3).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8192))]
    with d hd hl a b c
  have p : (64:ℝ) ≤ d := by exact_mod_cast hd
  have pos : 0 < (d:ℝ) := by linarith
  change 0 < log (d:ℝ) at hl
  change log (d:ℝ)^1/d < 1/8 at a
  change log (d:ℝ)^2/d < 1/256 at b
  change log (d:ℝ)^3/d < 1/8192 at c
  have t : 0 < tau d := by unfold tau; positivity
  have l : tau d < 1 := by unfold tau; rw [mul_div_assoc]; rw [pow_one] at a; linarith
  have bnd : B (d+2) ≤ 4*(d:ℝ)^2 := by unfold B; push_cast; nlinarith
  refine ⟨t,l,?_,?_,?_⟩
  · apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right bnd (pow_pos t 3).le)
      (show 1+tau d ≤ 2 by linarith) (by linarith) (by positivity))
    unfold tau
    field_simp at c ⊢
    linarith
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bnd (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (pow_pos pos 3).le,
      mul_nonneg (sub_nonneg.mpr p) (sq_nonneg (d:ℝ))]
  · apply le_trans (mul_le_mul_of_nonneg_right (show (d:ℝ)+1 ≤ 2*d by linarith) (sq_nonneg _))
    unfold tau
    field_simp at b ⊢
    linarith

/-- Paper V, Proposition 8, uniformly over the cardinality. -/
theorem proposition_8 : ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, 2 ≤ m → ∀ x : Fin m → E d,
    (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ threshold d m) →
    (threshold d m)^2 < 1/(1-tau d) := by
  filter_upwards [eventually_good,eventually_gt_atTop 0] with d h hd m hm x sep
  let _ : NeZero m := ⟨by omega⟩
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have mp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  let A := exp (4*log (d:ℝ)/d)
  have ap : 0 < A := exp_pos _
  have rel : 1-A⁻¹^2 ≤ tau d := by
    have eq : A⁻¹^2 = exp (-tau d) := by
      unfold A tau
      rw [← exp_neg,← exp_nat_mul]
      congr 1; push_cast; ring
    rw [eq]; linarith [add_one_le_exp (-tau d)]
  have eq : A^d = (d:ℝ)^4 := by
    unfold A
    rw [← exp_nat_mul,show (d:ℝ)*(4*log (d:ℝ)/d) = (4:ℕ)*log (d:ℝ) by push_cast; field_simp,
      exp_nat_mul,exp_log dp]
  have p : 0 < threshold d m := by unfold threshold; positivity
  have count : (m:ℝ)=2*(threshold d m)^d := by
    rw [threshold,Real.rpow_inv_natCast_pow (by positivity) hd.ne']; ring
  have t := bootstrap x p ap count sep h.1.le rel h.2.2.1 (eq.symm ▸ h.2.2.2.1)
  apply lt_of_lt_of_le (pow_lt_pow_left₀ t p.le (by decide : 2 ≠ 0))
  rw [inv_pow] at rel
  apply (le_div_iff₀ (sub_pos.mpr h.2.1)).mpr
  have a : 1-tau d ≤ (A^2)⁻¹ := by linarith
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg A)).trans_eq (mul_inv_cancel₀ (pow_pos ap _).ne')

theorem witness (d : ℕ) [NeZero d] :
    ∃ x : Fin (uniformL d) → E d, ∀ i j, i ≠ j →
      1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ threshold d (uniformL d) := by
  obtain ⟨C,hm⟩ := mem_iUnion.mp (PaperV.maximum_count d false).1
  obtain ⟨P,δ,q,h,hq,eq⟩ := hm
  change C.family.n P q = uniformL d at eq
  rw [← eq]
  exact C.normalized_config (NeZero.pos d) h hq.1

theorem preliminary : ∀ᶠ d : ℕ in atTop,
    (uniformL d:ℝ) ≤ (d:ℝ)+1+256*log (d:ℝ)^2 := by
  filter_upwards [eventually_good,proposition_8,eventually_gt_atTop 0] with d h prop hd
  let _ : NeZero d := ⟨hd.ne'⟩
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  have n := (Simplex.uniform_lower (d := d)).2
  have two : (2:ℝ) ≤ uniformL d := by exact_mod_cast (show 2 ≤ uniformL d by omega)
  obtain ⟨x,sep⟩ := witness d
  let D := threshold d (uniformL d)
  have a : D^2 < 1/(1-tau d) := prop _ (by omega) x sep
  have b : 1 ≤ D := Real.one_le_rpow (by linarith) (by positivity)
  have lo : 0 ≤ eps D := div_nonneg (by nlinarith) (by positivity)
  have hi : eps D ≤ tau d := by
    unfold eps
    rw [div_le_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ (sub_pos.mpr h.2.1)).mp a,h.1]
  let w := ((d:ℝ)+1)*eps D^2
  have le : w ≤ ((d:ℝ)+1)*tau d^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lo hi 2) (by positivity)
  have sm := le.trans h.2.2.2.2
  have g := distance_matrix x sep (show w < 1 by linarith)
  apply g.trans
  rw [add_le_add_iff_left, mul_assoc (d:ℝ)]
  change (d:ℝ)*w/(1-w) ≤ _
  have f : (d:ℝ)*w ≤ 128*log (d:ℝ)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (le.trans
      (mul_le_mul_of_nonneg_right (show (d:ℝ)+1 ≤ 2*d by linarith) (sq_nonneg _))) dp.le)
    unfold tau
    field_simp
    ring_nf
    exact le_rfl
  exact (div_le_iff₀ (by linarith : 0 < 1-w)).mpr
    (by linarith [mul_le_mul_of_nonneg_right sm (sq_nonneg (log (d:ℝ)))])

theorem linear_limit : Tendsto (fun d : ℕ => (uniformL d:ℝ)/d) atTop (𝓝 1) := by
  have hi := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)).add ((negligible 2).const_mul 256)
  norm_num at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [eventually_gt_atTop 0] with d hd
    let _ : NeZero d := ⟨hd.ne'⟩
    exact (one_le_div (by positivity : 0 < (d:ℝ))).mpr
      (Nat.cast_le.mpr (by have := (Simplex.uniform_lower (d := d)).2; omega))
  · filter_upwards [preliminary,eventually_gt_atTop 0] with d h hd
    apply le_trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))
    have p : (d:ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp

end Density.SecondOrder
namespace Density.PaperV
theorem volume_asymptotics : VolumeAsymptotics := Growth.volume_of_linear SecondOrder.linear_limit
end Density.PaperV
