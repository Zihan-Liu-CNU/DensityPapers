module
public import Density.High
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Density.Three

/-- A positive sum kernel, only tested on finite lists with unit weights. -/
def Pos (K : E 3 → E 3 → ℝ) := ∀ (ι : Type) [Fintype ι] (v : ι → E 3), 0 ≤ ∑ i, ∑ j, K (v i) (v j)
theorem gram (a : ℝ) (ha : 0 ≤ a) (p : E 3 → ℝ) : Pos (fun x y => a*p x*p y) := by
  intro ι _ v
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_nonneg ha (mul_self_nonneg _)
theorem Pos.add {K L : E 3 → E 3 → ℝ} (a : Pos K) (b : Pos L) :
    Pos (fun x y => K x y + L x y) := by
  intro ι _ v
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (a ι v) (b ι v)

set_option maxHeartbeats 4000000 in
theorem moment2 : Pos (fun x y =>
    let g := inner ℝ x y
    let n := ‖x‖^2*‖y‖^2
    g^2-n/3) := by
  have p0 := gram (1/6) (by norm_num) (fun x => 2*x 0^2 - x 1^2 - x 2^2)
  have p1 := gram (2) (by norm_num) (fun x => x 0*x 1)
  have p2 := gram (2) (by norm_num) (fun x => x 0*x 2)
  have p3 := gram (1/2) (by norm_num) (fun x => x 1^2 - x 2^2)
  have p4 := gram (2) (by norm_num) (fun x => x 1*x 2)
  have p := ((((p0.add p1).add p2).add p3).add p4)
  refine Eq.mp (congrArg Pos ?_) p
  funext x y
  simp only [PiLp.inner_apply,Real.inner_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  ring

set_option maxHeartbeats 4000000 in
theorem moment3 : Pos (fun x y =>
    let g := inner ℝ x y
    let n := ‖x‖^2*‖y‖^2
    g^3-3*g*n/5) := by
  have p0 := gram (1/10) (by norm_num) (fun x => 2*x 0^3 - 3*x 0*x 1^2 - 3*x 0*x 2^2)
  have p1 := gram (3/20) (by norm_num) (fun x => 4*x 0^2*x 1 - x 1^3 - x 1*x 2^2)
  have p2 := gram (3/20) (by norm_num) (fun x => 4*x 0^2*x 2 - x 1^2*x 2 - x 2^3)
  have p3 := gram (3/2) (by norm_num) (fun x => x 0*x 1^2 - x 0*x 2^2)
  have p4 := gram (6) (by norm_num) (fun x => x 0*x 1*x 2)
  have p5 := gram (1/4) (by norm_num) (fun x => x 1^3 - 3*x 1*x 2^2)
  have p6 := gram (1/4) (by norm_num) (fun x => 3*x 1^2*x 2 - x 2^3)
  have p := ((((((p0.add p1).add p2).add p3).add p4).add p5).add p6)
  refine Eq.mp (congrArg Pos ?_) p
  funext x y
  simp only [PiLp.inner_apply,Real.inner_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  ring

set_option maxHeartbeats 4000000 in
theorem moment4 : Pos (fun x y =>
    let g := inner ℝ x y
    let n := ‖x‖^2*‖y‖^2
    g^4-n^2/5) := by
  have p0 := gram (1/20) (by norm_num) (fun x => 4*x 0^4 - 2*x 0^2*x 1^2 - 2*x 0^2*x 2^2 - x 1^4 - 2*x 1^2*x 2^2 - x 2^4)
  have p1 := gram (4) (by norm_num) (fun x => x 0^3*x 1)
  have p2 := gram (4) (by norm_num) (fun x => x 0^3*x 2)
  have p3 := gram (1/20) (by norm_num) (fun x => 10*x 0^2*x 1^2 - 2*x 0^2*x 2^2 - x 1^4 - 2*x 1^2*x 2^2 - x 2^4)
  have p4 := gram (12) (by norm_num) (fun x => x 0^2*x 1*x 2)
  have p5 := gram (3/40) (by norm_num) (fun x => 8*x 0^2*x 2^2 - x 1^4 - 2*x 1^2*x 2^2 - x 2^4)
  have p6 := gram (4) (by norm_num) (fun x => x 0*x 1^3)
  have p7 := gram (12) (by norm_num) (fun x => x 0*x 1^2*x 2)
  have p8 := gram (12) (by norm_num) (fun x => x 0*x 1*x 2^2)
  have p9 := gram (4) (by norm_num) (fun x => x 0*x 2^3)
  have p10 := gram (1/40) (by norm_num) (fun x => 5*x 1^4 - 6*x 1^2*x 2^2 - 3*x 2^4)
  have p11 := gram (4) (by norm_num) (fun x => x 1^3*x 2)
  have p12 := gram (2/5) (by norm_num) (fun x => 3*x 1^2*x 2^2 - x 2^4)
  have p13 := gram (4) (by norm_num) (fun x => x 1*x 2^3)
  have p := (((((((((((((p0.add p1).add p2).add p3).add p4).add p5).add p6).add p7).add p8).add p9).add p10).add p11).add p12).add p13)
  refine Eq.mp (congrArg Pos ?_) p
  funext x y
  simp only [PiLp.inner_apply,Real.inner_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  ring

end Density.Three
