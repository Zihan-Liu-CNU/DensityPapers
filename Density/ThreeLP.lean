module
public import Density.ThreeMoments
@[expose] public section
noncomputable section
open scoped Classical
namespace Density.Three
variable {ι : Type} [Fintype ι]

private theorem row_bound (v : ι → E 3) (unit : ∀ i, ‖v i‖ = 1) (f : ℝ → ℝ)
    (sign : ∀ i j, i ≠ j → f (inner ℝ (v i) (v j)) ≤ 0) :
    ∑ i, ∑ j, f (inner ℝ (v i) (v j)) ≤ (Fintype.card ι:ℝ)*f 1 := by
  have row (i) : ∑ j, f (inner ℝ (v i) (v j)) ≤ f 1 := by
    calc
      _ ≤ ∑ j, if i=j then f 1 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases e : i=j
        · simp [e,unit]
        · rw [ite_eq_right e]; exact sign i j e
      _ = _ := by simp
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)

set_option maxHeartbeats 1500000 in
/-- Both low-degree bounds follow from explicit sums of squares. -/
theorem lp (v : ι → E 3) (unit : ∀ i, ‖v i‖ = 1) {s : ℝ} (hi : s ≤ 1/2)
    (off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ s) (pos : 0 < Fintype.card ι) :
    (43*(Fintype.card ι:ℝ)-147)*(1-s) ≤ 19*Fintype.card ι ∧
    (55*(Fintype.card ι:ℝ)-270)*(1-s) ≤ 18*Fintype.card ι := by
  let g := fun i j => inner ℝ (v i) (v j)
  let M := (Fintype.card ι:ℝ)
  have p : 0 < M := by unfold M; exact_mod_cast pos
  have h1 : 0 ≤ ∑ i, ∑ j, g i j := by
    unfold g
    simp_rw [← inner_sum,← sum_inner]
    exact real_inner_self_nonneg
  have h2 := moment2 ι v
  have h3 := moment3 ι v
  have h4 := moment4 ι v
  simp only [unit,one_pow,one_mul,mul_one,div_eq_mul_inv,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h2 h3 h4
  unfold g at h1
  have a := mul_nonneg (show 0 ≤ 93-120*s by linarith) h1
  have b := mul_nonneg (show 0 ≤ 3/2-s by linarith) h2
  have c := mul_nonneg (show 0 ≤ 29-37*s by linarith) h1
  have e := mul_nonneg (show 0 ≤ 5/4-2*s by linarith) h2
  have t := mul_nonneg (show 0 ≤ 2-s by linarith) h3
  constructor
  · have z := row_bound v unit
      (fun x => x^3+(3/2-s)*x^2+(9/16-3*s/2)*x-(9*s/16)) (by
        intro i j ne
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (off i j ne))
          (sq_nonneg (inner ℝ (v i) (v j)+3/4))])
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
    apply le_of_mul_le_mul_left _ p
    unfold M
    linarith only [a,b,h3,z]
  · have z := row_bound v unit
      (fun x => x^4+(2-s)*x^3+(5/4-2*s)*x^2+(1/4-5*s/4)*x-s/4) (by
        intro i j ne
        have l := (abs_le.mp (abs_real_inner_le_norm (v i) (v j))).1
        rw [unit,unit] at l
        linarith [Sharp.kernel_sign (show -1 ≤ inner ℝ (v i) (v j) by linarith)
          (off i j ne) 1 (q := inner ℝ (v i) (v j)+1/2)])
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
    apply le_of_mul_le_mul_left _ p
    unfold M
    linarith only [c,e,t,h4,z]

private theorem gap {a b m w : ℝ} (_p : 0 < m) (pa : 0 ≤ a) (_pb : 0 ≤ b) (pw : 0 ≤ w)
    (test : b^3*m^5 < 32*a^3) (low : 32 ≤ m^2*w^3) : b*m < a*w := by
  apply lt_of_pow_lt_pow_left₀ 3 (mul_nonneg pa pw)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
  linarith [mul_le_mul_of_nonneg_left low (pow_nonneg pa 3)]

theorem exclude (v : ι → E 3) (unit : ∀ i, ‖v i‖ = 1)
    {R : ℝ} (_hr : 1/2 < R^2) (lt : R < 1) (p : 0 < R)
    (off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ 1-1/(2*R^2))
    (need : 16*R^3 ≤ (Fintype.card ι:ℝ)) (upper : Fintype.card ι ≤ 14) :
    Fintype.card ι ≤ 6 := by
  let m := Fintype.card ι
  change m ≤ 14 at upper
  by_contra! bad
  have hm : 7 ≤ m := bad
  have a : (7:ℝ) ≤ m := by exact_mod_cast hm
  have pm : 0 < (m:ℝ) := by linarith
  have hi : 1-1/(2*R^2) ≤ 1/2 := by
    have l : 1/2 ≤ 1/(2*R^2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have b := lp v unit hi off (show 0 < m by omega)
  rw [sub_sub_cancel] at b
  have low : 32 ≤ (m:ℝ)^2*(1/(2*R^2))^3 := by
    field_simp
    linarith [pow_le_pow_left₀ (by positivity) need 2]
  by_cases h : m ≤ 8
  · have test : (19:ℝ)^3*m^5 < 32*(43*(m:ℝ)-147)^3 := by interval_cases m <;> norm_num
    exact (gap pm (by linarith) (by norm_num) (by positivity) test low).not_ge b.1
  · have test : (18:ℝ)^3*m^5 < 32*(55*(m:ℝ)-270)^3 := by interval_cases m <;> norm_num
    exact (gap pm (by linarith) (by norm_num) (by positivity) test low).not_ge b.2
end Density.Three
