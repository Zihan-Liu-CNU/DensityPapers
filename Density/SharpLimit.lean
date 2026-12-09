module
public import Density.Projection
public import Density.ConvexVolume
@[expose] public section
noncomputable section
open Filter Real Set
open scoped Topology Classical
namespace Density.SecondOrder
set_option maxHeartbeats 1600000
theorem invert {s l : ℝ} (hs : 2 ≤ s) (hl : 10 ≤ l)
    (h : Frame.f s ≤ l+1/l^4) : s^2 ≤ l^2+4/l := by
  have lp : 0 < l := by linarith
  rcases le_or_gt s l with e|e
  · nlinarith [show 0 < 4/l by positivity]
  have p : 0 < l^2+l-2 := by nlinarith
  have b : 2/(s^2+s-2) ≤ 2/(l^2+l-2) := div_le_div_of_nonneg_left (by norm_num) p (by nlinarith)
  unfold Frame.f at h
  apply le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ s)
    (show s ≤ l+1/l^4+2/(l^2+l-2) by linarith) 2)
  generalize eq : l^2+l-2 = a at p ⊢
  field_simp
  subst a
  rw [← sub_nonneg]
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hl
  ring_nf
  positivity

theorem log_error {D m l z : ℝ} (dp : 0 < D) (mp : 0 < m) (lp : 10 ≤ l)
    (lz : l ≤ z) (a : D ≤ m) (b : m ≤ D+1+256*z^2) (c : 2000*z^7 < D) :
    m*(l+log (m/D))/D ≤ l+1/l^4 := by
  have p : 0 < l := by linarith
  have q : 0 < z := by linarith
  have z1 : 1 ≤ z := by linarith
  have z2 : 1 ≤ z^2 := one_le_pow₀ z1
  have sm : m-D ≤ 257*z^2 := by linarith
  have big : m ≤ 2*D := by nlinarith [pow_le_pow_right₀ z1 (by decide : 2 ≤ 7)]
  have le : D*log (m/D) ≤ m-D := by
    have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos mp dp)) dp.le
    rw [sub_mul,div_mul_cancel₀ _ dp.ne'] at h; linarith
  have aux : m*log (m/D) ≤ 2*(m-D) := by
    have v := mul_le_mul_of_nonneg_left le mp.le
    apply le_of_mul_le_mul_left _ dp
    linarith [mul_le_mul_of_nonneg_right big (sub_nonneg.mpr a)]
  have t : m*(l+log (m/D))-D*l ≤ 771*z^3 := by
    nlinarith [mul_le_mul_of_nonneg_right sm p.le,mul_le_mul_of_nonneg_left lz (sq_nonneg z),
      pow_le_pow_right₀ z1 (by decide : 2 ≤ 3)]
  have h := mul_le_mul t (pow_le_pow_left₀ p.le lz 4) (by positivity) (by positivity)
  field_simp
  nlinarith [pow_pos q 7]

theorem sharp_upper : ∀ᶠ d : ℕ in atTop, (uniformL d:ℝ) ≤ upper d := by
  filter_upwards [eventually_gt_atTop 0,preliminary,ell_top.eventually (eventually_ge_atTop 10),
    (negligible 7).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2000))] with d hd pre hl sm
  let _ : NeZero d := ⟨hd.ne'⟩
  have dp : 0 < (d:ℝ) := by positivity
  have lp : 0 < ell d := by linarith
  have lo := (Simplex.uniform_lower (d := d)).2
  have a : (d:ℝ) ≤ uniformL d := by exact_mod_cast (show d ≤ uniformL d by omega)
  have mp : 0 < (uniformL d:ℝ) := dp.trans_le a
  unfold upper
  by_cases small : uniformL d ≤ d+2
  · have h : (uniformL d:ℝ) ≤ d+2 := by exact_mod_cast small
    nlinarith [show 0 < 4/ell d by positivity]
  obtain ⟨x,sep⟩ := witness d
  have two : (2:ℝ) ≤ uniformL d := by exact_mod_cast (show 2 ≤ uniformL d by omega)
  obtain ⟨s,hs,le,h⟩ := Frame.finite_bound x (by omega)
    (one_le_rpow (by linarith) (by positivity)) sep
  have e : log (threshold d (uniformL d)) =
      (ell d + log ((uniformL d:ℝ)/d))/d := by
    unfold threshold ell
    rw [log_rpow (by positivity),log_div mp.ne' two_ne_zero,log_div dp.ne' two_ne_zero,
      log_div mp.ne' dp.ne']; ring
  change Frame.f s ≤ (uniformL d:ℝ)*log (threshold d (uniformL d)) at h
  rw [e,← mul_div_assoc] at h
  have lz : ell d ≤ log (d:ℝ) := by
    unfold ell; rw [log_div dp.ne' two_ne_zero]; linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  change log (d:ℝ)^7/d < 1/2000 at sm
  have t := invert hs hl (h.trans (log_error dp mp hl lz a pre (by
    field_simp at sm; linarith)))
  linarith

theorem corollary_bound (low : Bool) : ∀ᶠ d : ℕ in atTop,
    ((d:ℝ)+1)*(1-((d:ℝ)+1)*Growth.decay^d) ≤ 2^(d+1)*Growth.V d low/unitVol d ∧
    2^(d+1)*Growth.V d low/unitVol d ≤ upper d := by
  filter_upwards [sharp_upper,eventually_gt_atTop 0] with d hi hd
  let _ : NeZero d := ⟨hd.ne'⟩
  have p := unitVol_pos d
  obtain ⟨a,b⟩ := Growth.sandwich d low
  constructor
  · rw [le_div_iff₀ p,pow_succ]
    field_simp at a
    linarith
  · apply le_trans _ hi
    rw [div_le_iff₀ p]
    linarith [(le_div_iff₀ (by positivity)).mp b]
end Density.SecondOrder
