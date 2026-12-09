module
public import Density.Lower
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Classical Topology
namespace Density.SecondOrder
open Design
set_option maxHeartbeats 1200000

theorem leading_lower {a : ℝ} (ha : a < 1) :
    ∀ᶠ d : ℕ in atTop, a < ((uniformK d:ℝ)-d)/ell d^2 := by
  let r := max (1/2:ℝ) ((a+1)/2)
  have rp : 1/2 ≤ r := le_max_left _ _
  have rl : r < 1 := max_lt (by norm_num) (by linarith)
  have ar : a < r^2 := by nlinarith [show (a+1)/2 ≤ r from le_max_right _ _,sq_pos_of_neg (sub_neg.mpr rl)]
  obtain ⟨t,ht⟩ := exists_nat_gt (2+1/(1-r))
  have p := sub_pos.mpr rl
  have tp : 2 < (t:ℝ) := by linarith [show 0 < 1/(1-r) by positivity]
  have tn : 2 ≤ t := by exact_mod_cast tp.le
  let b := ((t:ℝ)-1)/t
  have bp : r < b := by
    unfold b; rw [lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ p).mp (show 1/(1-r)<t by linarith)]
  have bl : b ≤ 1 := (div_le_one (by positivity : 0 < (t:ℝ))).mpr (by linarith)
  filter_upwards [ample,eventually_ge_atTop 2,ell_top.eventually (eventually_gt_atTop (2*t:ℝ)),
    ell_top.eventually (eventually_gt_atTop ((1+t.factorial:ℝ)/(b-r)))] with d big hd h u
  have lp : 0 < ell d := by linarith
  have v := (div_lt_iff₀ (sub_pos.mpr bp)).mp u
  have z : 1 ≤ (ell d-1)*b := by nlinarith
  obtain ⟨q,co,hi,lo⟩ := round_down t z
  have lq : r*ell d < q := by linarith
  have tq : t ≤ q := by
    exact_mod_cast (show (t:ℝ) ≤ q by nlinarith)
  have ql : (q:ℝ) ≤ ell d := by nlinarith
  have gap : (t:ℝ)*q/(t-1) ≤ ell d-1 := by
    unfold b at hi
    have tp' : 0 < (t:ℝ)-1 := by linarith
    field_simp at hi ⊢
    linarith
  have g := grid_count hd (tn.trans tq) tn tq co ql big gap
  have g' : (d:ℝ)+(q:ℝ)^2 ≤ uniformK d := by exact_mod_cast g
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right ar (pow_pos lp 2),
    pow_lt_pow_left₀ lq (show 0 ≤ r*ell d by positivity) (by decide : 2 ≠ 0)]

theorem leading (F : ℕ → ℕ)
    (le : ∀ d [NeZero d], uniformK d ≤ F d ∧ F d ≤ uniformL d) :
    Tendsto (fun d => ((F d:ℝ)-d)/ell d^2) atTop (𝓝 1) := by
  have u : Tendsto (fun d => 1+((4/ell d-1)/ell d)/ell d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((((ell_top.const_div_atTop 4).sub_const 1).div_atTop ell_top).div_atTop ell_top)
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [leading_lower ha,eventually_gt_atTop 0] with d h hd
    let _ : NeZero d := ⟨hd.ne'⟩
    exact h.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right
      (Nat.cast_le.mpr (le d).1) _) (sq_nonneg _))
  · intro a ha
    filter_upwards [sharp_upper,u.eventually (gt_mem_nhds ha),eventually_gt_atTop 0,
      ell_top.eventually (eventually_gt_atTop 0)] with d h hu hd hp
    let _ : NeZero d := ⟨hd.ne'⟩
    apply lt_of_le_of_lt _ hu
    apply (div_le_div_of_nonneg_right (sub_le_sub_right ((Nat.cast_le.mpr (le d).2).trans h) (d:ℝ))
      (sq_nonneg (ell d))).trans_eq
    unfold upper; field_simp; ring

theorem normalized (F : ℕ → ℕ)
    (le : ∀ d [NeZero d], uniformK d ≤ F d ∧ F d ≤ uniformL d) :
    Tendsto (fun d => ((F d:ℝ)-d)/log d^2) atTop (𝓝 1) := by
  have h := (leading F le).mul (ell_ratio.pow 2)
  rw [one_pow,one_mul] at h
  apply h.congr'
  filter_upwards [ell_top.eventually (eventually_gt_atTop 0),log_top.eventually (eventually_gt_atTop 0)] with d a b
  change 0 < log (d:ℝ) at b
  field_simp

theorem both_limits :
    Tendsto (fun d : ℕ => ((uniformK d:ℝ)-d)/log d^2) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => ((uniformL d:ℝ)-d)/log d^2) atTop (𝓝 1) :=
  ⟨normalized _ (fun d _ => ⟨le_rfl,ordered d⟩),normalized _ (fun d _ => ⟨ordered d,le_rfl⟩)⟩

/-- Explicit external number-theory input. Only the sharper error term needs this. -/
def PrimeWindow : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ γ < 21/25 ∧ ∀ᶠ z : ℝ in atTop,
    ∃ q : ℕ, q.Prime ∧ (q:ℝ) ≤ z ∧ z-q ≤ γ*√z*log z

theorem quantitative_of_prime_window (pr : PrimeWindow) : Quantitative := by
  obtain ⟨g,gp,gl,h⟩ := pr
  have t : Tendsto (fun d => ell d-3) atTop atTop := by
    rw [tendsto_atTop]; intro b
    filter_upwards [ell_top.eventually (eventually_ge_atTop (b+3))] with d h
    linarith
  have u := (tendsto_sqrt_atTop.comp ell_top).eventually
    (eventually_gt_atTop (3/(21/25-g)))
  filter_upwards [sharp_upper,ample,eventually_ge_atTop 2,t.eventually h,u,
    (tendsto_log_atTop.comp ell_top).eventually (eventually_ge_atTop 1),
    ell_top.eventually (eventually_gt_atTop 5)] with d ub big hd w v lg lp
  obtain ⟨q,prime,hi,lo⟩ := w
  change (q:ℝ) ≤ ell d-3 at hi
  change ell d-3-q ≤ g*√(ell d-3)*log (ell d-3) at lo
  change 3/(21/25-g) < √(ell d) at v
  change 1 ≤ log (ell d) at lg
  have qp := prime.two_le
  have qr : (2:ℝ) ≤ q := by exact_mod_cast qp
  have gap : (q:ℝ)*q/(q-1) ≤ ell d-1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ ell d-3-q by linarith) (show 0 ≤ (q:ℝ)-1 by linarith)]
  have count : (d:ℝ)+(q:ℝ)^2 ≤ uniformK d := by
    exact_mod_cast grid_count hd qp qp le_rfl (prime_cop prime) (by linarith) big gap
  have s : 3 < (21/25-g)*√(ell d) := by linarith [(div_lt_iff₀ (sub_pos.mpr gl)).mp v]
  have a : g*√(ell d-3)*log (ell d-3) ≤ g*√(ell d)*log (ell d) := by
    have p : 0 ≤ log (ell d-3) := log_nonneg (by linarith)
    gcongr <;> linarith
  have b : ell d-q ≤ 21/25*√(ell d)*log (ell d) := by
    linarith [mul_le_mul_of_nonneg_right lg (show 0 ≤ (21/25-g)*√(ell d) by linarith)]
  have e : ell d^(3/2:ℝ) = ell d*√(ell d) := by
    rw [sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,rpow_add (by linarith : 0 < ell d),rpow_one]
  refine ⟨?_,ub⟩
  unfold lower
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ ell d by linarith),sq_nonneg (ell d-q)]
end Density.SecondOrder
