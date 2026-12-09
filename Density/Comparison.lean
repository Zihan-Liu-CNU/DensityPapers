module
public import Density.Packing
public import Density.LinearLimit
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Density.Packing
set_option maxHeartbeats 1300000
def a (d : ℕ) := (4/((d:ℝ)+2))^((d:ℝ)⁻¹)
def TV (d : ℕ) := 1/(2*rootTwo d-2)
def TB (d : ℕ) := 1/(2*a d-√2)
variable {d : ℕ}

theorem growth (h : 5 ≤ d) : (d:ℝ)+2 < 4*(8/7:ℝ)^d := by
  induction d, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have p : (5:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ,Nat.cast_succ]; linarith

theorem denominators (hd : 4 ≤ d) :
    0 < 2*rootTwo d-2 ∧ 2*rootTwo d-2 < 2*a d-√2 ∧ 2*a d-√2 < 2-√2 := by
  have dp : 0 < (d:ℝ) := by positivity
  have l : 1 < rootTwo d := Real.one_lt_rpow (by norm_num) (by positivity)
  have h : (4:ℝ) ≤ d := by exact_mod_cast hd
  have ap : 0 < a d := by unfold a; positivity
  have b : a d ^d=4/((d:ℝ)+2) := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have u : rootTwo d ^d=2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have lt : a d < 1 := lt_of_pow_lt_pow_left₀ d zero_le_one (by
    rw [b,one_pow,div_lt_one (by positivity)]; linarith)
  refine ⟨by linarith,?_,by linarith⟩
  have rt : √2 < 1415/1000 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  by_cases e : d=4
  · subst d
    have v : rootTwo 4 < 119/100 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [u]; norm_num)
    have w : 9/10 < a 4 := lt_of_pow_lt_pow_left₀ 4 ap.le (by rw [b]; norm_num)
    linarith
  have v : rootTwo d < 7/6 := lt_of_pow_lt_pow_left₀ d (by norm_num) (by
    rw [u]
    exact lt_of_lt_of_le (by norm_num : (2:ℝ)<(7/6)^5)
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have w : 7/8 < a d := lt_of_pow_lt_pow_left₀ d ap.le (by
    rw [b,show (7/8:ℝ)=(8/7)⁻¹ by norm_num,inv_pow,inv_eq_one_div,
      div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact growth (by omega))
  linarith

theorem compare_general {x b c w : ℝ} (hd : 4 ≤ d) (hx : 0 ≤ x) (bp : 0 < b)
    (cp : 0 ≤ c) (p : 0 < 2*b-c) (wp : 0 < w) (e : w*b^d=2) :
    (U d x < w*(1+c*x)^d ↔ x < 1/(2*b-c)) ∧
    (U d x ≤ w*(1+c*x)^d ↔ x ≤ 1/(2*b-c)) := by
  have eq : U d x=w*(b*(2*x))^d := by rw [U,mul_pow b,← mul_assoc,e]
  have n : d ≠ 0 := by omega
  rw [eq,mul_lt_mul_iff_right₀ wp,mul_le_mul_iff_right₀ wp,
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) n,
    pow_le_pow_iff_left₀ (by positivity) (by positivity) n,lt_div_iff₀ p,le_div_iff₀ p]
  constructor <;> constructor <;> intro h <;> linarith

/-- Both strict and weak comparisons specify equality and the reverse ordering too. -/
theorem corollary_5 (hd : 4 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (U d x < V d x ↔ x < TV d) ∧ (U d x ≤ V d x ↔ x ≤ TV d) ∧
    (U d x < B d x ↔ x < TB d) ∧ (U d x ≤ B d x ↔ x ≤ TB d) ∧
    1/(2-√2) < TB d ∧ TB d < TV d := by
  obtain ⟨p,h,g⟩ := denominators hd
  have v := compare_general hd hx (show 0 < rootTwo d by unfold rootTwo; positivity)
    (by norm_num : (0:ℝ) ≤ 2) p one_pos (by rw [one_mul,rootTwo,rpow_inv_natCast_pow (by norm_num) (by omega)])
  rw [one_mul] at v
  have b := compare_general hd hx (show 0 < a d by unfold a; positivity) (sqrt_nonneg 2)
    (p.trans h) (show 0 < ((d:ℝ)+2)/2 by positivity)
    (by rw [a,rpow_inv_natCast_pow (by positivity) (by omega)]; field_simp; norm_num)
  exact ⟨v.1,v.2,b.1,b.2,one_div_lt_one_div_of_lt (p.trans h) g,one_div_lt_one_div_of_lt p h⟩

theorem threshold_limit : Tendsto TB atTop (𝓝 (1/(2-√2))) := by
  have z : Tendsto (fun d : ℕ => log (((d:ℝ)+2)/4)/d) atTop (𝓝 0) := by
    have l := SecondOrder.negligible 1
    simp only [pow_one] at l
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    all_goals
      filter_upwards [eventually_ge_atTop 4] with d hd
      have p : (4:ℝ) ≤ d := by exact_mod_cast hd
    · exact div_nonneg (log_nonneg (by linarith)) (by positivity)
    · exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (by positivity)
  have l : Tendsto a atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp z.neg
    change Tendsto (fun d : ℕ => exp (-(log (((d:ℝ)+2)/4)/d))) atTop (𝓝 (exp (-0))) at h
    rw [neg_zero,exp_zero] at h
    apply h.congr
    intro d
    rw [a,rpow_def_of_pos (by positivity),show (4:ℝ)/(d+2)=(((d:ℝ)+2)/4)⁻¹ by rw [inv_div],log_inv]
    congr 1; ring
  have p : 2-√2 ≠ 0 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [mul_one] using! (tendsto_const_nhds (x := (1:ℝ))).div
    ((l.const_mul 2).sub_const (√2)) (by simpa using p)

theorem common {x : ℝ} (hx : 1/2 ≤ x) :
    (∀ d, 4 ≤ d → U d x < V d x ∧ U d x < B d x) ↔ x ≤ 1+1/√2 := by
  have e : 1/(2-√2)=1+1/√2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have p : 2-√2 ≠ 0 := by nlinarith
    rw [div_eq_iff p]; field_simp; nlinarith
  rw [← e]
  constructor
  · intro h
    exact ge_of_tendsto threshold_limit (by
      filter_upwards [eventually_ge_atTop 4] with d hd
      exact ((corollary_5 hd (show 0 ≤ x by linarith)).2.2.1.mp (h d hd).2).le)
  · intro h d hd
    obtain ⟨a,_,b,_,l,u⟩ := corollary_5 hd (show 0 ≤ x by linarith)
    exact ⟨a.mpr ((h.trans_lt l).trans u),b.mpr (h.trans_lt l)⟩
end Density.Packing
