module
public import Density.Incidence
@[expose] public section
noncomputable section
open Real
open scoped Classical
namespace Density.Design
variable {q t d m : ℕ}
def repeats (d q t : ℕ) := (d+q^2)/(t*q*order q)
def alpha (d q t : ℕ) : ℝ := 1/(((t:ℝ)-1)*repeats d q t*order q)
/-- Lemma 10. Write m = d + q². Padding by orthogonal rows is included. -/
theorem lemma_10 (hq : 2 ≤ q) (ht : 2 ≤ t) (co : cop q t) (hp : 0 < repeats d q t) :
    UnitCode (d+q^2) d (alpha d q t) := by
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨J,_,H,card,sg,ort⟩ := signs (exponent q)
  change Fintype.card J = order q at card
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ZMod q) ≤ Fintype.card J by rw [ZMod.card,card]; exact (order_range hq).1)
  have j : 0 < Fintype.card J := by rw [card]; have := (order_range hq).1; omega
  unfold alpha
  rw [← card]
  apply grid_aux ht co hp j (fun i x => H i (f x)) (fun _ _ => sg _ _)
  · intro x y
    rw [ort,card]
    simp [order,f.injective.eq_iff]
  · rw [card,mul_comm]
    exact Nat.div_mul_le_self _ _

def ratio (a : ℝ) := √((1+a)/(1-a))
theorem UnitCode.interval {a : ℝ} (c : UnitCode m d a) (ap : 0 ≤ a) (sm : a < 1) :
    ∃ y : Fin m → E d, ∀ i j, i ≠ j →
      1 ≤ dist (y i) (y j) ∧ dist (y i) (y j) ≤ ratio a := by
  obtain ⟨x,u,h⟩ := c
  let R := √(2*(1-a))
  have b := sub_pos.mpr sm
  have p : 0 < R := by unfold R; positivity
  have sq : R^2=2*(1-a) := Real.sq_sqrt (by positivity)
  refine ⟨fun i => R⁻¹ • x i,fun i j ne => ?_⟩
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_eq_div]
  have e := abs_le.mp (h i j ne)
  have l (k) : ‖x k‖^2=1 := by rw [← real_inner_self_eq_norm_sq,u]
  have z : dist (x i) (x j)^2 = 2-2*inner ℝ (x i) (x j) := by
    rw [dist_eq_norm,norm_sub_sq_real,l,l]; ring
  constructor
  · rw [one_le_div p]; nlinarith [show 0 ≤ dist (x i) (x j) from dist_nonneg]
  · have t : ratio a ^2 = (1+a)/(1-a) := Real.sq_sqrt (by positivity)
    have bnd : (dist (x i) (x j)/R)^2 ≤ ratio a ^2 := by
      rw [div_pow,t,sq]; field_simp; linarith
    nlinarith [show 0 ≤ ratio a from sqrt_nonneg _]

theorem UnitCode.count [NeZero d] {a : ℝ} (c : UnitCode m d a) (hd : 2 ≤ d)
    (hm : 3 ≤ m) (ap : 0 ≤ a) (sm : a < 1) (lt : ratio a < threshold d m) : m ≤ uniformK d := by
  obtain ⟨x,h⟩ := c.interval ap sm
  exact PaperV.strict_realization d hd m hm x fun i j ne => ⟨(h i j ne).1,(h i j ne).2.trans_lt lt⟩

theorem prime_cop (h : q.Prime) : cop q q := by
  intro a ha lt
  exact (h.coprime_iff_not_dvd.mpr (fun e => (not_le.mpr lt) (Nat.le_of_dvd ha e))).symm

theorem five : order 5 = 8 := by
  have a := order_range (q := 5) (by decide)
  unfold order at *
  have b : exponent 5 = 3 := by
    have u : exponent 5 < 4 := lt_of_not_ge fun e => by
      have := Nat.pow_le_pow_right (by decide : 0<2) e; omega
    interval_cases h : exponent 5 <;> simp_all
  rw [b]; norm_num

set_option exponentiation.threshold 1000 in
theorem dimension_975 : 1000 ≤ uniformK 975 := by
  have p : repeats 975 5 5 = 5 := by rw [repeats,five]; decide
  have c := lemma_10 (by decide : 2 ≤ 5) (by decide : 2 ≤ 5) (prime_cop (by decide)) (show 0 < repeats 975 5 5 by omega)
  rw [show alpha 975 5 5 = 1/160 by rw [alpha,p,five]; norm_num] at c
  apply c.count (by decide) (by decide) (by norm_num) (by norm_num)
  change ratio (1/160) < threshold 975 1000
  have a : (ratio (1/160))^2 = 161/159 := by
    rw [ratio,Real.sq_sqrt (by norm_num)]; norm_num
  have b : threshold 975 1000 ^ (975:ℕ) = 500 := by
    rw [threshold,Real.rpow_inv_natCast_pow (by positivity) (by decide)]; norm_num
  have h : (161:ℝ)^975 < 500^2*159^975 := by exact_mod_cast SecondOrder.example_975
  have t : (ratio (1/160)^975)^2 < (threshold 975 1000 ^ 975)^2 := by
    rw [pow_right_comm,a,b,div_pow,div_lt_iff₀ (by positivity)]
    exact h
  by_contra! bad
  exact (not_le.mpr t) (pow_le_pow_left₀ (pow_nonneg (by unfold threshold; positivity) _) (pow_le_pow_left₀
    (by unfold threshold; positivity) bad 975) 2)
end Density.Design
