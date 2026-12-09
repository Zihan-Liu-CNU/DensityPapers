module

public import Density.Sharp

@[expose] public section

noncomputable section
open Metric Set
open scoped Classical
namespace Density.Sharp
variable {d : ℕ}

/-- Rankin's strict obtuse bound via the absolute values of the coefficients
of an affine dependence. -/
theorem obtuse {ι : Type} [Fintype ι] (x : ι → E d)
    (neg : ∀ i j, i ≠ j → inner ℝ (x i) (x j) < 0) : Fintype.card ι ≤ d+1 := by
  have li : LinearIndependent ℝ (fun i => (x i,(1:ℝ))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hx : ∑ j, c j • x j = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hc
    have hs : ∑ j, c j = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hc
    by_contra hi
    have opp : ∃ j, c i * c j < 0 := by
      by_contra! h
      have a := Finset.sum_pos' (s := Finset.univ) (fun j _ => h j)
        ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
      rw [← Finset.mul_sum,hs,mul_zero] at a
      exact lt_irrefl _ a
    obtain ⟨j,hj⟩ := opp
    have ne : i ≠ j := by rintro rfl; exact (mul_self_nonneg _).not_gt hj
    let v := ∑ k, |c k| • x k
    have bad : inner ℝ v v < inner ℝ (∑ k, c k • x k) (∑ k, c k • x k) := by
      unfold v
      simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← abs_mul]
      have le (a b) : |c a*c b| * inner ℝ (x a) (x b) ≤ c a*c b * inner ℝ (x a) (x b) := by
        by_cases h : a=b
        · subst b; rw [abs_of_nonneg (mul_self_nonneg _)]
        · exact mul_le_mul_of_nonpos_right (le_abs_self _) (neg a b h).le
      apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun b _ => le a b))
      refine ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun b _ => le i b) ⟨j,Finset.mem_univ _,?_⟩⟩
      exact mul_lt_mul_of_neg_right (hj.trans_le (abs_nonneg _)) (neg i j ne)
    rw [hx,inner_zero_right] at bad
    exact real_inner_self_nonneg.not_gt bad
  simpa [Module.finrank_prod,finrank_euclideanSpace] using li.fintype_card_le_finrank

private theorem growth (m : ℕ) (hm : 5 ≤ m) : (m:ℝ)^2 < 4*(8/5:ℝ)^(m-1) := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (5:ℝ) ≤ m := by exact_mod_cast hm
    rw [show m+1-1 = m-1+1 by omega,pow_succ (8/5:ℝ),Nat.cast_add,Nat.cast_one]
    nlinarith

private theorem numeric {m : ℕ} {X : ℝ} (hd : 4 ≤ d) (hm : 2 ≤ m) (hi : m ≤ d+1)
    (low : 2*((m:ℝ)-1) ≤ m*X) (up : 4*X^d ≤ (m:ℝ)^2) : m = 2 := by
  by_contra ne
  by_cases h : m < 5
  · have b : 3 ≤ m := by omega
    interval_cases m <;> norm_num at low up
    · have hx : 4/3 ≤ X := by linarith
      linarith [pow_le_pow_left₀ (by norm_num) hx 4,pow_le_pow_right₀ (by linarith : 1 ≤ X) hd]
    · have hx : 3/2 ≤ X := by linarith
      linarith [pow_le_pow_left₀ (by norm_num) hx 4,pow_le_pow_right₀ (by linarith : 1 ≤ X) hd]
  · have h' : (5:ℝ) ≤ m := by exact_mod_cast le_of_not_gt h
    have hx : 8/5 ≤ X := le_of_mul_le_mul_left (by linarith) (by linarith : (0:ℝ) < m)
    linarith [growth m (by omega),pow_le_pow_left₀ (by norm_num) hx (m-1),
      pow_le_pow_right₀ (by linarith : 1 ≤ X) (show m-1 ≤ d by omega)]

/-- Paper II, Lemma 4, written with R² < 1/2. -/
theorem small_radius (hd : 4 ≤ d) (S : Finset (E d)) {R : ℝ} (hp : 0 < R)
    (hr : R^2 < 1/2) (inside : ∀ x ∈ S, ‖x‖ ≤ R)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y)
    (hm : 2 ≤ S.card) (best : 2*(2*R)^d ≤ (S.card:ℝ)) : S.card = 2 := by
  have bound := obtuse (fun x : ↥S => x.val) (by
    intro i j ne
    have h := pow_le_pow_left₀ zero_le_one
      (sep _ i.property _ j.property (fun eq => ne (Subtype.ext eq))) 2
    rw [dist_eq_norm,norm_sub_sq_real] at h
    linarith [pow_le_pow_left₀ (norm_nonneg _) (inside _ i.property) 2,
      pow_le_pow_left₀ (norm_nonneg _) (inside _ j.property) 2])
  rw [Fintype.card_coe] at bound
  apply numeric (X := (2*R)^2) hd hm bound
  · have a := separated_radius S inside sep
    have p : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    apply le_of_mul_le_mul_left _ p
    linarith
  · have a := pow_le_pow_left₀ (by positivity) best 2
    rw [mul_pow,← pow_mul,mul_comm d 2,pow_mul] at a
    linarith

theorem small_best (hd : 4 ≤ d) {P : Finset (E d)} {δ : ℝ} (h : Closest P δ)
    {b : Ball d} (hb : (balls d).Best P b) (hr : (b.r/δ)^2 < 1/2) :
    (balls d).n P b = 2 := by
  let S := hits P (closedBall b.c b.r)
  let f := fun x : E d => δ⁻¹ • (x-b.c)
  have eq (x y) : dist (f x) (f y) = dist x y / δ := by
    unfold f
    rw [dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),inv_mul_eq_div]
  have inj : Function.Injective f := by
    intro x y e
    have a := eq x y
    rw [e,dist_self,eq_div_iff h.pos.ne',zero_mul] at a
    exact dist_eq_zero.mp a.symm
  have card : (S.image f).card = (balls d).n P b := Finset.card_image_of_injective _ inj
  rw [← card]
  apply small_radius hd _ (div_pos b.pos h.pos) hr
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have a := eq x b.c
    rw [show f b.c = 0 by simp [f],dist_zero_right] at a
    rw [a]
    exact div_le_div_of_nonneg_right (mem_closedBall.mp (Finset.mem_filter.mp hx).2) h.pos.le
  · intro z hz w hw ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    rw [eq,one_le_div h.pos]
    exact h.sep _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1 (fun e => ne (congrArg f e))
  · rw [card]; exact hb.1
  · rw [card,← mul_div_assoc]; exact Balls.lower h hb
end Density.Sharp
