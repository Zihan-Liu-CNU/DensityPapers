module
public import Density.Quartic
@[expose] public section
noncomputable section
open Module Real Set
open scoped Classical
namespace Density.Frame
set_option maxHeartbeats 1000000
variable {n m : ℕ}
theorem frame_bound (v : Fin m → E n) (s : ℝ) (hs : 2 ≤ s) (hn : (n:ℝ)=s^2-2)
    (tr : ∑ i, ‖v i‖^2 = (n:ℝ))
    (row : ∀ i, ∑ j, (inner ℝ (v i) (v j))^2 = ‖v i‖^2) :
    f s * (∑ i, ∑ j, |inner ℝ (v i) (v j)|) ≤ (m:ℝ)*n := by
  have np : 0 < (n:ℝ) := by nlinarith
  let k : Fin n := ⟨0,by exact_mod_cast np⟩
  let w := fun i => ‖v i‖
  let x := fun i => if w i = 0 then EuclideanSpace.single k (1:ℝ) else (w i)⁻¹ • v i
  have wp (i) : 0 ≤ w i := norm_nonneg _
  have u (i) : ‖x i‖ = 1 := by
    unfold x; split
    · simp
    · rename_i h
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (wp i)),inv_mul_cancel₀ h]
  have vx (i) : v i = w i • x i := by
    unfold x; split
    · rename_i h
      rw [h,zero_smul]; exact norm_eq_zero.mp h
    · rename_i h; rw [smul_smul,mul_inv_cancel₀ h,one_smul]
  let t := fun i j => inner ℝ (x i) (x j)
  let H := fun i j => inner ℝ (v i) (v j)
  have he (i j) : H i j = w i*w j*t i j := by
    unfold H t; rw [vx i,vx j,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  let g := fun i j => H i j ^2 / w i ^2
  have gs : (∑ i, ∑ j, g i j) ≤ (m:ℝ) := by
    apply le_trans (b := ∑ _ : Fin m, (1:ℝ)) _ (by simp)
    apply Finset.sum_le_sum; intro i _
    unfold g H w
    rw [← Finset.sum_div,row]
    exact div_self_le_one _
  have point (i j) : 2*(w i*w j*t i j^2) ≤ g i j+g j i := by
    have a : 0 ≤ g i j := by unfold g; positivity
    have b : 0 ≤ g j i := by unfold g; positivity
    by_cases z : w i = 0
    · simpa [z] using add_nonneg a b
    by_cases y : w j = 0
    · simpa [y] using add_nonneg a b
    unfold g
    rw [show H j i=H i j from real_inner_comm _ _,he,
      show (w i*w j*t i j)^2/w i^2=w j^2*t i j^2 by field_simp,
      show (w i*w j*t i j)^2/w j^2=w i^2*t i j^2 by field_simp]
    nlinarith [mul_nonneg (sq_nonneg (w i-w j)) (sq_nonneg (t i j))]
  have two : (∑ i, ∑ j, w i*w j*t i j^2) ≤ (m:ℝ) := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => point i j))
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at a
    rw [Finset.sum_comm (f := fun i j => g j i)] at a
    linarith
  have zero : (∑ i, ∑ j, w i*w j) ≤ (m:ℝ)*n := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1:ℝ)) w
    change ∑ i, w i^2 = (n:ℝ) at tr
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,tr] at h
    simp_rw [← Finset.mul_sum,← Finset.sum_mul]
    exact (sq (∑ i, w i)) ▸ h
  obtain ⟨bp,fp,eq⟩ := algebra hs
  rw [← hn] at eq
  have ap : 0 ≤ A s := by unfold A; positivity
  have cp : 0 < C s := by unfold C; positivity
  have pair (i j) : C s * |H i j| + s*(w i*w j*fourth n (t i j)) ≤
      A s*(w i*w j)+B s*(w i*w j*t i j^2) := by
    have ht : |t i j| ≤ 1 := by simpa [u,t] using abs_real_inner_le_norm (x i) (x j)
    have h := mul_le_mul_of_nonneg_left (majorant hs hn ht) (mul_nonneg (wp i) (wp j))
    rw [he,abs_mul,abs_of_nonneg (mul_nonneg (wp i) (wp j))]
    linarith
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair i j))
  simp only [Finset.sum_add_distrib] at a
  simp_rw [← Finset.mul_sum] at a
  have l : C s*(∑ i, ∑ j, |H i j|) ≤ (A s*n+B s)*m := by
    have e := mul_nonneg (show 0 ≤ s by linarith) (weighted np x u w)
    change 0 ≤ s*(∑ i, ∑ j, w i*w j*fourth n (t i j)) at e
    simp_rw [← Finset.mul_sum] at e zero two
    linarith [mul_le_mul_of_nonneg_left zero ap,mul_le_mul_of_nonneg_left two bp.le]
  apply le_of_mul_le_mul_left _ cp
  change C s * (f s * (∑ i, ∑ j, |H i j|)) ≤ _
  linarith [mul_le_mul_of_nonneg_left l fp.le,congrArg (· * (m:ℝ)) eq]
end Density.Frame
