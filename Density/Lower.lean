module
public import Density.FiniteCode
public import Density.SharpLimit
@[expose] public section
noncomputable section
open Real Filter
open scoped Classical Topology
namespace Density.Design
open SecondOrder
set_option maxHeartbeats 1200000
variable {d q t : ℕ}

def rows (d q t : ℕ) := t*q*order q*repeats d q t
theorem row_bounds (hq : 2 ≤ q) (ht : 2 ≤ t) (tq : t ≤ q) :
    rows d q t ≤ d+q^2 ∧ d+q^2 < rows d q t + 2*q^3 := by
  have ⟨a,b⟩ := order_range hq
  have op : 0 < order q := by omega
  have p : 0 < t*q*order q := by positivity
  have le : t*q*order q ≤ 2*q^3 := by
    calc
      _ ≤ q*q*(2*q) := by gcongr
      _ = _ := by ring
  unfold rows repeats
  have h := Nat.lt_mul_div_succ (d+q^2) p
  rw [mul_add,mul_one] at h
  exact ⟨by rw [mul_comm]; exact Nat.div_mul_le_self _ _,by omega⟩

theorem alpha_eq (hq : 2 ≤ q) (ht : 2 ≤ t) :
    alpha d q t = ((t:ℝ)*q/(t-1)) / rows d q t := by
  have a : 0 < (t:ℝ) := by positivity
  have b : 0 < (q:ℝ) := by positivity
  unfold alpha rows
  push_cast
  rw [div_div, mul_assoc (t:ℝ),mul_assoc (t:ℝ)]
  rw [show ((t:ℝ)-1)*(t*(q*order q*repeats d q t)) =
    ((t:ℝ)*q)*(((t:ℝ)-1)*repeats d q t*order q) by ring]
  rw [← div_div _ ((t:ℝ)*q),div_self (mul_pos a b).ne']

theorem log_ratio {a : ℝ} (ap : 0 ≤ a) (sm : a < 1) :
    log (ratio a) ≤ a/(1-a) := by
  have p := sub_pos.mpr sm
  rw [ratio,log_sqrt (by positivity)]
  have h := log_le_sub_one_of_pos (show 0 < (1+a)/(1-a) by positivity)
  rw [show (1+a)/(1-a)-1 = 2*(a/(1-a)) by field_simp; ring] at h
  linarith

theorem grid_count (hd : 2 ≤ d) (hq : 2 ≤ q) (ht : 2 ≤ t) (tq : t ≤ q)
    (co : cop q t) (ql : (q:ℝ) ≤ ell d) (big : 10*ell d^4 < (d:ℝ))
    (gap : (t:ℝ)*q/(t-1) ≤ ell d-1) : d+q^2 ≤ uniformK d := by
  let _ : NeZero d := ⟨by omega⟩
  let l := ell d
  let M : ℝ := rows d q t
  let b := (t:ℝ)*q/(t-1)
  have tp : 0 < (t:ℝ)-1 := sub_pos.mpr (by exact_mod_cast ht)
  have bp : 0 < b := by unfold b; positivity
  have lp : 2 ≤ l := (show (2:ℝ) ≤ q by exact_mod_cast hq).trans ql
  have r : (d:ℝ)+(q:ℝ)^2 < M+2*(q:ℝ)^3 := by
    unfold M; exact_mod_cast (row_bounds (d := d) hq ht tq).2
  have m : (d:ℝ) < M+2*l^3 := by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg q) ql 3]
  change b ≤ l-1 at gap
  change 10*l^4 < (d:ℝ) at big
  have aux : l*(M-b) > d*b := by
    have a := mul_lt_mul_of_pos_left m (show 0 < l by linarith)
    have c := pow_le_pow_right₀ (show 1 ≤ l by linarith) (by decide : 2 ≤ 4)
    nlinarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg d),mul_le_mul_of_nonneg_left gap (show 0 ≤ l by linarith)]
  have dp : 0 < (d:ℝ) := by positivity
  have mb : b < M := lt_of_mul_lt_mul_left (by nlinarith) (by linarith : 0 ≤ l)
  have mp := bp.trans mb
  have hp : 0 < repeats d q t := by
    by_contra! e
    have z : M = 0 := by simp [M,rows,Nat.eq_zero_of_le_zero e]
    linarith
  have c := lemma_10 hq ht co hp
  rw [alpha_eq hq ht] at c
  have sm : b/M < 1 := (div_lt_one mp).mpr mb
  apply c.count hd (by nlinarith) (div_pos bp mp).le sm
  have lo : 0 < ratio (b/M) := by unfold ratio; have := sub_pos.mpr sm; positivity
  have hi : 0 < threshold d (d+q^2) := by unfold threshold; positivity
  apply (log_lt_log_iff lo hi).mp
  rw [threshold,log_rpow (by positivity),inv_mul_eq_div]
  apply lt_of_le_of_lt (log_ratio (div_pos bp mp).le sm)
  rw [show b/M/(1-b/M) = b/(M-b) by have := sub_pos.mpr mb; field_simp]
  have le : l ≤ log (((d+q^2:ℕ):ℝ)/2) := by
    apply log_le_log (by positivity : 0 < (d:ℝ)/2)
    push_cast; gcongr; exact le_add_of_nonneg_right (by positivity)
  exact lt_of_lt_of_le ((div_lt_div_iff₀ (sub_pos.mpr mb) dp).mpr (by linarith) :
    b/(M-b)<l/d) (div_le_div_of_nonneg_right le dp.le)

theorem ample : ∀ᶠ d : ℕ in atTop, 10*ell d^4 < (d:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,ell_top.eventually (eventually_gt_atTop 0),
    (negligible 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10))] with d hd hp h
  have l : ell d ≤ log (d:ℝ) := by
    apply log_le_log (by positivity : 0 < (d:ℝ)/2); linarith [(Nat.cast_nonneg (α := ℝ) d)]
  change log (d:ℝ)^4/d < 1/10 at h
  field_simp at h
  linarith [pow_le_pow_left₀ hp.le l 4]

theorem round_down (t : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    ∃ q : ℕ, cop q t ∧ (q:ℝ) ≤ z ∧ z-t.factorial < q := by
  let n := ⌊(z-1)/t.factorial⌋₊
  have p : 0 < (t.factorial:ℝ) := by exact_mod_cast t.factorial_pos
  refine ⟨1+n*t.factorial,fun i hi it => Nat.Coprime.of_dvd_left
    (Nat.dvd_factorial hi it.le) ((Nat.coprime_add_mul_right_right _ 1 n).mpr (Nat.coprime_one_right _)),?_⟩
  push_cast
  have a : (n:ℝ) ≤ (z-1)/t.factorial := Nat.floor_le (by have := sub_nonneg.mpr hz; positivity)
  have b : (z-1)/t.factorial < (n:ℝ)+1 := Nat.lt_floor_add_one _
  constructor <;> linarith [(le_div_iff₀ p).mp a,(div_lt_iff₀ p).mp b]
end Density.Design
