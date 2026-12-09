module
public import Density.Raising
public import Density.LinearLimit
@[expose] public section
noncomputable section
open Module Real Set
open scoped Classical
namespace Density.Frame
open Zonal
set_option maxHeartbeats 1800000
def fourth (r t : ℝ) := (r+2)*(r+4)*t^4-6*(r+2)*t^2+3

theorem kernel_four (n : ℕ) :
    Kernel n (fun t => (n:ℝ)^2*(n+2)*(n+4)*fourth n t) := by
  let r : ℝ := n
  have a : Kernel n (fun t => t) := by
    have h := raising (Q := fun _ => 0) (R := fun _ => 0) (constant n)
      (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _) 1
    convert h using 1; funext t; simp [raise]
  have b : Kernel n (fun t => r*(r*t^2-1)) := by
    have h := raising (Q := fun _ => 1) (R := fun _ => 0) a
      (fun t => hasDerivAt_id' t) (fun _ => hasDerivAt_const _ _) (r-1)
    convert h using 1; funext t; unfold raise r; ring
  have c : Kernel n (fun t => r^2*(r+2)*((r+2)*t^3-3*t)) := by
    have h := raising (Q := fun t => 2*r^2*t) (R := fun _ => 2*r^2) b
      (fun t => by
        convert ((((hasDerivAt_id' t).pow 2).const_mul r).sub_const 1).const_mul r using 1
        ring) (fun t => by simpa using (hasDerivAt_id' t).const_mul (2*r^2)) r
    convert h using 1; funext t; unfold raise r; ring
  have h := raising (Q := fun t => r^2*(r+2)*((r+2)*(3*t^2)-3))
    (R := fun t => r^2*(r+2)*((r+2)*(6*t))) c
    (fun t => by
      convert (((((hasDerivAt_id' t).pow 3).const_mul (r+2)).sub
        ((hasDerivAt_id' t).const_mul 3))).const_mul (r^2*(r+2)) using 1
      ring)
    (fun t => by
      convert (((((hasDerivAt_id' t).pow 2).const_mul 3).const_mul (r+2)).sub_const 3).const_mul
        (r^2*(r+2)) using 1
      ring) (r+1)
  convert h using 1; funext t; unfold raise fourth r; ring

variable {n : ℕ} {ι : Type} [Fintype ι]
theorem weighted (hn : 0 < (n:ℝ)) (x : ι → E n) (u : ∀ i, ‖x i‖=1) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j*fourth n (inner ℝ (x i) (x j)) := by
  obtain ⟨κ,_,f,_,e⟩ := kernel_four n
  dsimp only at e
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (n:ℝ)^2*(n+2)*(n+4))
  simp only [Finset.mul_sum]
  have h (i j) : (n:ℝ)^2*(n+2)*(n+4)*(w i*w j*fourth n (inner ℝ (x i) (x j))) =
      ∑ k, (w i*f k (x i))*(w j*f k (x j)) := by
    rw [mul_left_comm,← e _ _ (u i) (u j),Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  simp_rw [show ∀ i, (∑ j, ∑ k, (w i*f k (x i))*(w j*f k (x j))) =
    ∑ k, ∑ j, (w i*f k (x i))*(w j*f k (x j)) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

def A (s : ℝ) := (s+2)*(s^2+2)+3*s
def B (s : ℝ) := (s^3+2*s^2+3*s)*(s^2+2)-6*s^3
def C (s : ℝ) := 2*(s+1)^2*(s^2+2)
def f (s : ℝ) := s-2/(s^2+s-2)
theorem majorant {s t r : ℝ} (hs : 2 ≤ s) (hr : r=s^2-2) (ht : |t| ≤ 1) :
    C s * |t| + s*fourth r t ≤ A s + B s*t^2 := by
  subst r
  have h := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (s*|t|-1)) (sub_nonneg.mpr ht))
    (show 0 ≤ s*|t|+s+2 by nlinarith [abs_nonneg t])) (by positivity : 0 ≤ s^2+2)
  have e4 : |t|^4 = t^4 := by rw [show (4:ℕ)=2*2 from rfl,pow_mul,sq_abs,pow_mul]
  rw [← sq_abs t,show fourth (s^2-2) t = fourth (s^2-2) |t| by simp [fourth,e4]]
  unfold A B C fourth
  linarith
theorem algebra {s : ℝ} (hs : 2 ≤ s) :
    0 < B s ∧ 0 < f s ∧ f s * (A s*(s^2-2)+B s) = C s*(s^2-2) := by
  have p : 0 < s^2+s-2 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · unfold B
    have h : 0 ≤ (s-2)*s^3 := mul_nonneg (by linarith) (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ s^2-4 by nlinarith) (by positivity : 0 ≤ s^3)]
  · unfold f; rw [sub_pos,div_lt_iff₀ p]; nlinarith [mul_nonneg (show 0 ≤ s-2 by linarith) (sq_nonneg s)]
  · unfold f A B C; nth_rw 1 [← mul_div_cancel_right₀ s p.ne']; rw [← sub_div,div_mul_eq_mul_div,div_eq_iff p.ne']; ring
end Density.Frame
