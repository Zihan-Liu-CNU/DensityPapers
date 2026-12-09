module
public import Density.High
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology
namespace Density.Zonal
variable {d : ℕ}
def tangent (i : Fin d) (x : E d) := EuclideanSpace.single i (1:ℝ) - x i • x
def path (i : Fin d) (x : E d) (t : ℝ) :=
  (Real.sqrt (1+t^2*‖tangent i x‖^2))⁻¹ • (x+t • tangent i x)
@[simp] theorem start (i : Fin d) (x : E d) : path i x 0 = x := by simp [path]

theorem along (i : Fin d) {x : E d} (hx : ‖x‖ = 1) (t : ℝ) : ‖path i x t‖ = 1 := by
  have ort : inner ℝ x (tangent i x) = 0 := by
    simp [tangent,inner_sub_right,real_inner_smul_right,EuclideanSpace.inner_single_right,hx]
  have n : ‖x+t • tangent i x‖ = Real.sqrt (1+t^2*‖tangent i x‖^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x+t • tangent i x)),norm_add_sq_real,real_inner_smul_right,
      ort,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hx]
    simp
  rw [path,norm_smul,n,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

theorem velocity (i : Fin d) (x : E d) : HasDerivAt (path i x) (tangent i x) 0 := by
  have a := HasDerivAt.sqrt ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖tangent i x‖^2)).const_add 1) (by norm_num)
  have b := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul (hasDerivAt_const 0 (tangent i x)))
  exact ((a.inv (by norm_num)).smul b).congr_deriv (by norm_num)

def up (a : ℝ) (i : Fin d) (f : E d → ℝ) (x : E d) := a*x i*f x - fderiv ℝ f x (tangent i x)
theorem smooth (a : ℝ) (i : Fin d) {f : E d → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (up a i f) := by
  have c : ContDiff ℝ ⊤ (fun x : E d => x i) := (PiLp.proj 2 (fun _ : Fin d => ℝ) i (𝕜 := ℝ)).contDiff
  exact ((contDiff_const.mul c).mul hf).sub ((hf.fderiv_right le_top).clm_apply
    (contDiff_const.sub (c.smul contDiff_id)))

variable {κ : Type} [Fintype κ]
theorem act (a : ℝ) (i : Fin d) (f : κ → E d → ℝ) (hf : ∀ k, ContDiff ℝ ⊤ (f k))
    (b : κ → ℝ) (g : E d → ℝ) (eq : ∀ x, ‖x‖ = 1 → ∑ k, f k x*b k = g x)
    (x : E d) (hx : ‖x‖=1) {t : ℝ} (der : HasDerivAt (fun s => g (path i x s)) t 0) :
    ∑ k, up a i (f k) x*b k = a*x i*g x-t := by
  have m (k) : HasDerivAt (fun s => f k (path i x s)*b k) (fderiv ℝ (f k) x (tangent i x)*b k) 0 := by
    have h := (((hf k).differentiable (by simp)) (path i x 0)).hasFDerivAt.comp_hasDerivAt 0 (velocity i x)
    simpa only [start,Function.comp_def] using h.mul_const (b k)
  have e := (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => m k)).unique
    (der.congr_of_eventuallyEq (Eventually.of_forall fun s => eq _ (along i hx s)))
  simp only [up,sub_mul,Finset.sum_sub_distrib,e,mul_assoc,← Finset.mul_sum,eq x hx]

def Kernel (d : ℕ) (P : ℝ → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (f : κ → E d → ℝ), (∀ k, ContDiff ℝ ⊤ (f k)) ∧
    ∀ x y, ‖x‖=1 → ‖y‖=1 → ∑ k, f k x*f k y = P (inner ℝ x y)

theorem constant (d : ℕ) : Kernel d (fun _ => 1) :=
  ⟨Unit,inferInstance,fun _ _ => 1,fun _ => contDiff_const,by simp⟩
theorem Kernel.nonneg {P} (h : Kernel d P) {ι : Type} [Fintype ι] (x : ι → E d) (u : ∀ i, ‖x i‖=1) :
    0 ≤ ∑ i, ∑ j, P (inner ℝ (x i) (x j)) := by
  obtain ⟨κ,_,f,_,e⟩ := h
  simp_rw [← show ∀ i j, ∑ k, f k (x i)*f k (x j) = P (inner ℝ (x i) (x j)) from fun i j => e _ _ (u i) (u j)]
  simp_rw [show ∀ i, (∑ j, ∑ k, f k (x i)*f k (x j)) =
    ∑ k, ∑ j, f k (x i)*f k (x j) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

theorem angle (i : Fin d) (x y : E d) :
    HasDerivAt (fun s => inner ℝ (path i x s) y) (y i - x i * inner ℝ x y) 0 := by
  have h := (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt 0 (velocity i x)
  change HasDerivAt (fun s => inner ℝ y (path i x s)) (inner ℝ y (tangent i x)) 0 at h
  simp_rw [← real_inner_comm y] at h
  simpa [tangent,inner_sub_left,real_inner_smul_left,EuclideanSpace.inner_single_left] using h

theorem coordinate (i : Fin d) (x : E d) :
    HasDerivAt (fun s => path i x s i) (1-x i^2) 0 := by
  have h := (PiLp.proj 2 (fun _ : Fin d => ℝ) i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt 0 (velocity i x)
  change HasDerivAt (fun s => path i x s i) (tangent i x i) 0 at h
  simpa [tangent,sq] using h

def raise (d : ℕ) (a : ℝ) (P Q R : ℝ → ℝ) (t : ℝ) :=
  a^2*t*P t + ((d:ℝ)-2+t^2-2*a*(1-t^2))*Q t - t*(1-t^2)*R t

set_option maxHeartbeats 1400000 in
/-- A differential sum-of-squares construction of zonal kernels. Apply
a times the coordinate minus the tangential derivative to each feature,
in each argument, and sum over coordinates. -/
theorem raising {P Q R : ℝ → ℝ} (h : Kernel d P)
    (p : ∀ t, HasDerivAt P (Q t) t) (q : ∀ t, HasDerivAt Q (R t) t) (a : ℝ) :
    Kernel d (raise d a P Q R) := by
  obtain ⟨κ,_,f,hf,e⟩ := h
  refine ⟨Fin d × κ,inferInstance,fun j => up a j.1 (f j.2),fun j => smooth _ _ (hf j.2),?_⟩
  intro x y hx hy
  let t := inner ℝ x y
  let G := fun (i : Fin d) (z : E d) =>
    a*x i*P (inner ℝ x z)-Q (inner ℝ x z)*(z i-x i*inner ℝ x z)
  have first (i) (z) (hz : ‖z‖=1) : ∑ k, f k z*up a i (f k) x = G i z := by
    simp_rw [mul_comm (f _ z)]
    apply act a i f hf (fun k => f k z) (fun w => P (inner ℝ w z)) (fun w hw => e w z hw hz) x hx
    simpa only [start,Function.comp_def] using (p _).comp 0 (angle i x z)
  -- The following coefficients collect x_i y_i, x_i² and y_i².
  have one (i : Fin d) :
      ∑ k, up a i (f k) x*up a i (f k) y =
        (a^2*P t+2*a*t*Q t+t*Q t+(1+t^2)*R t)*(y i*x i) +
        (-a*Q t-Q t-t*R t)*x i^2 + (-a*Q t-Q t-t*R t)*y i^2 + Q t := by
    have g : HasDerivAt (fun s => inner ℝ x (path i y s)) (x i-y i*t) 0 := by
      simp_rw [← real_inner_comm x]
      simpa only [t,real_inner_comm y x] using angle i y x
    have dp := (p _).comp 0 g
    have dq := (q _).comp 0 g
    have der := (dp.const_mul (a*x i)).sub (dq.mul ((coordinate i y).sub (g.const_mul (x i))))
    simp only [Function.comp_def,Pi.sub_apply,start] at der
    have eq := act a i f hf (fun k => up a i (f k) x) (G i) (first i) y hy
      (show HasDerivAt (fun s => G i (path i y s)) _ 0 from der)
    simp_rw [mul_comm (up a i _ x)]
    rw [eq]
    unfold G t
    ring
  have xy : ∑ i, y i*x i = t := by simp [t,PiLp.inner_apply]
  have sq (z : E d) (hz : ‖z‖=1) : ∑ i, z i^2 = 1 := by
    have z2 : ‖z‖^2 = 1 := by rw [hz,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at z2
    simpa [Real.norm_eq_abs,sq_abs] using z2
  rw [Fintype.sum_prod_type]
  simp only [one,Finset.sum_add_distrib,← Finset.mul_sum,xy,sq x hx,sq y hy,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ = raise d a P Q R t
  unfold raise
  ring
end Density.Zonal
