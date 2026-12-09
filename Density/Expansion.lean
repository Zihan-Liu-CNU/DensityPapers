module
public import Density.ShortEdge
@[expose] public section
noncomputable section
open Real Filter Set Asymptotics
open scoped Classical Topology
namespace Density.PaperV
open SecondOrder
set_option maxHeartbeats 1600000

theorem log_small {x : ℝ} (p : 0 ≤ x) :
    x-x^2 ≤ log (1+x) ∧ log (1+x) ≤ x := by
  have q := log_le_sub_one_of_pos (show 0 < 1+x by positivity)
  have h := log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [log_inv,inv_eq_one_div] at h
  have t : 1-log (1+x) ≤ 1/(1+x) := by linarith
  have b := (le_div_iff₀ (by positivity)).mp t
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+x)
    nlinarith [pow_nonneg p 3]
  · linarith

theorem taylor {d l r : ℝ} (hl : 4 ≤ l) (hd : 10*l^4 < d) (rp : 0 ≤ r) (ru : r ≤ l^2) :
    |d^2*(exp ((l+log (1+r/d))/d)-1)-d*l-l^2/2-r| ≤ 4 := by
  have lp : 1 ≤ l := by linarith
  have p : 0 < d := by nlinarith [pow_nonneg (by linarith : 0 ≤ l) 4]
  have a := pow_le_pow_right₀ lp (by decide : 1 ≤ 4)
  have b := pow_le_pow_right₀ lp (by decide : 2 ≤ 4)
  have c := pow_le_pow_right₀ lp (by decide : 3 ≤ 4)
  rw [pow_one] at a
  let z := log (1+r/d)
  have zp : 0 ≤ z := log_nonneg (le_add_of_nonneg_right (by positivity))
  have h : r/d-(r/d)^2 ≤ z ∧ z ≤ r/d := log_small (by positivity)
  have ze : r-1 ≤ d*z ∧ d*z ≤ r := by
    have hi := (le_div_iff₀ p).mp h.2
    have lo := h.1
    field_simp at lo
    constructor
    · apply le_of_mul_le_mul_left _ p
      nlinarith [pow_le_pow_left₀ rp ru 2]
    · linarith
  have zl : z ≤ l := le_trans h.2 ((div_le_iff₀ p).mpr (by nlinarith))
  have cross : (l+z)^2 ≤ l^2+2 := by
    have k : l*z ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ p
      nlinarith [mul_le_mul_of_nonneg_left ze.2 (show 0 ≤ l by linarith),
        mul_le_mul_of_nonneg_left ru (show 0 ≤ l by linarith)]
    nlinarith
  let u := (l+z)/d
  have up : 0 ≤ u := by unfold u; positivity
  have ul : u ≤ 1 := (div_le_one p).mpr (by linarith)
  have e := exp_bound (show |u| ≤ 1 by rwa [abs_of_nonneg up]) (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg up] at e
  have err : d^2*u^3 ≤ 1 := by
    unfold u
    field_simp
    nlinarith [pow_le_pow_left₀ (show 0 ≤ l+z by linarith) (show l+z ≤ 2*l by linarith) 3]
  have t : d*u=l+z := by unfold u; field_simp
  have w : d^2*u^2=(l+z)^2 := by rw [← mul_pow,t]
  change |d^2*(exp u-1)-d*l-l^2/2-r| ≤ 4
  have f := mul_le_mul_of_nonneg_left (abs_le.mp e).1 (sq_nonneg d)
  have g := mul_le_mul_of_nonneg_left (abs_le.mp e).2 (sq_nonneg d)
  rw [abs_le]
  constructor <;> nlinarith [congrArg (d * ·) t,show 0 ≤ l*z by positivity]

def Emax (d : ℕ) := sSup (excess d)
def Econv (d : ℕ) := sSup (convexExcess d)
theorem uniform_expansion : ∀ᶠ d : ℕ in atTop,
    |(d:ℝ)^2*Emax d-d*ell d-ell d^2/2-((uniformL d:ℝ)-d)| ≤ 4 := by
  filter_upwards [sharp_upper,Design.ample,eventually_gt_atTop 0,ell_top.eventually
    (eventually_ge_atTop 4)] with d ub big hd l
  let _ : NeZero d := ⟨hd.ne'⟩
  have dp : 0 < (d:ℝ) := by positivity
  have lo : (d:ℝ) ≤ uniformL d := by exact_mod_cast (show d ≤ uniformL d by
    have := (Simplex.uniform_lower (d := d)).2; omega)
  have mp := dp.trans_le lo
  have ru : (uniformL d:ℝ)-d ≤ ell d^2 := by
    unfold upper at ub
    linarith [(div_le_one (show 0 < ell d by linarith)).mpr l]
  have eq : log ((uniformL d:ℝ)/2) = ell d+log (1+((uniformL d:ℝ)-d)/d) := by
    rw [show 1+((uniformL d:ℝ)-d)/d=(uniformL d:ℝ)/d by field_simp; ring,
      ell,log_div mp.ne' two_ne_zero,log_div dp.ne' two_ne_zero,log_div mp.ne' dp.ne']
    ring
  rw [Emax,distance_supremum,threshold,rpow_def_of_pos (by positivity),eq,← div_eq_mul_inv]
  exact taylor l big (sub_nonneg.mpr lo) ru

theorem second_coefficient :
    Tendsto (fun d : ℕ => ((d:ℝ)^2*Emax d-d*ell d)/ell d^2) atTop (𝓝 (3/2)) := by
  have t := (leading uniformL (fun d _ => ⟨ordered d,le_rfl⟩)).add_const (1/2:ℝ)
  have h := (ell_top.const_div_atTop 4).div_atTop ell_top
  have lo := t.sub h
  have hi := t.add h
  norm_num at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [uniform_expansion,ell_top.eventually (eventually_gt_atTop 0)] with d b hp
    have e := abs_le.mp b
    field_simp
    linarith

theorem first_order : Tendsto (fun d : ℕ => Emax d/(log d/d)) atTop (𝓝 1) := by
  have h := second_coefficient.mul (ell_ratio.mul (ell_ratio.mul (negligible 1)))
  have t := ell_ratio.add h
  norm_num at t
  apply t.congr'
  filter_upwards [ell_top.eventually (eventually_gt_atTop 0),log_top.eventually
    (eventually_gt_atTop 0),eventually_gt_atTop 0] with d l z hd
  change 0 < log (d:ℝ) at z
  field_simp
  ring

theorem convex_bounds {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ell d/d ≤ threshold d (d+1)-1 ∧ threshold d (d+1)-1 ≤ Econv d ∧ Econv d ≤ Emax d := by
  have dp : 0 < (d:ℝ) := by positivity
  have ne := convex_witness hd
  have bd : BddAbove (excess d) := ⟨_,excess_upper d⟩
  refine ⟨?_,le_csSup (bd.mono sub_excess) ne,csSup_le_csSup bd ⟨_,ne⟩ sub_excess⟩
  have h : ell d ≤ log (((d+1:ℕ):ℝ)/2) := by
    apply log_le_log (by positivity : 0 < (d:ℝ)/2)
    push_cast; linarith
  rw [threshold,rpow_def_of_pos (by positivity),← div_eq_mul_inv]
  linarith [div_le_div_of_nonneg_right h dp.le,add_one_le_exp (log (((d+1:ℕ):ℝ)/2)/d)]

theorem convex_first_order : Tendsto (fun d : ℕ => Econv d/(log d/d)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ell_ratio first_order
  all_goals
    filter_upwards [eventually_ge_atTop 2,log_top.eventually (eventually_gt_atTop 0)] with d hd hp
    let _ : NeZero d := ⟨by omega⟩
    change 0 < log (d:ℝ) at hp
    obtain ⟨a,b,c⟩ := convex_bounds hd
  · have t := div_le_div_of_nonneg_right (a.trans b) (show 0 ≤ log (d:ℝ)/d by positivity)
    simpa [div_div_div_cancel_right₀ (show (d:ℝ) ≠ 0 by positivity)] using t
  · exact div_le_div_of_nonneg_right c (by positivity)

theorem expansion_of_prime_window (pr : PrimeWindow) :
    (fun d : ℕ => Emax d-ell d/d-3*ell d^2/(2*d^2)) =O[atTop]
      (fun d => ell d^(3/2:ℝ)*log (ell d)/d^2) := by
  apply IsBigO.of_bound 6
  filter_upwards [quantitative_of_prime_window pr,uniform_expansion,eventually_gt_atTop 0,
    ell_top.eventually (eventually_ge_atTop 4),(tendsto_log_atTop.comp ell_top).eventually
    (eventually_ge_atTop 1)] with d h e hd l g
  let _ : NeZero d := ⟨hd.ne'⟩
  change 1 ≤ log (ell d) at g
  have a := h.1.trans (Nat.cast_le.mpr (ordered d))
  have b := h.2
  unfold lower at a; unfold upper at b
  have p : 1 ≤ ell d^(3/2:ℝ)*log (ell d) :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow (by linarith) (by norm_num)) g
  have f := (div_le_one (show 0 < ell d by linarith)).mpr l
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ell d^(3/2:ℝ)*log (ell d)/d^2
    from div_nonneg (by linarith) (sq_nonneg _))]
  rw [abs_le]
  constructor <;> field_simp <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2]
end Density.PaperV
