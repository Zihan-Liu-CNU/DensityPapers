module
public import Density.PrismTests
@[expose] public section
namespace Density.Prism
noncomputable section
open Metric Set MeasureTheory
open scoped Classical
def x (i : Fin 8) : E 3 := WithLp.toLp 2 (fun k => (table i k:ℝ))
def P := Finset.univ.image x
def R := Real.sqrt (677241/1000000)
theorem radius : 0 < R ∧ R^2=677241/1000000 ∧ R < 823/1000 := by
  have a : 0 < R := by unfold R; positivity
  have b : R^2=677241/1000000 := Real.sq_sqrt (by norm_num)
  exact ⟨a,b,by nlinarith⟩
theorem norm (i) : ‖x i‖^2 = 677241/1000000 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [x,Real.norm_eq_abs,sq_abs]
  have h := congrArg (fun z : ℚ => (z:ℝ)) (norms i)
  push_cast at h; exact h
theorem distance (i j) : dist (x i) (x j)^2 = (ds i j:ℝ) := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp [x,ds,Real.norm_eq_abs]
theorem sep (i j) (ne : i ≠ j) : 1 ≤ dist (x i) (x j) := by
  have h : (1:ℝ) ≤ (ds i j:ℝ) := by exact_mod_cast (pairs i j).2 ne
  nlinarith [distance i j,show 0 ≤ dist (x i) (x j) from dist_nonneg]
theorem bound (i j) : dist (x i) (x j) ≤ 156/100 := by
  have h : (ds i j:ℝ) ≤ (156/100)^2 := by
    have e := Rat.cast_le (K := ℝ) |>.mpr (pairs i j).1
    push_cast at e; exact e
  nlinarith [distance i j]
theorem inj : Function.Injective x := by
  intro i j e; by_contra ne
  have h := sep i j ne; simp [e] at h; linarith
theorem card : P.card=8 := by simp [P,Finset.card_image_of_injective _ inj]
theorem mem (i) : x i ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ i)
theorem closest : Closest P 1 := by
  refine ⟨one_pos,?_,_,mem 0,_,mem 1,inj.ne (by decide),?_⟩
  · intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact sep i j (fun e => ne (congrArg x e))
  · have h := distance 0 1
    rw [show ds 0 1 = 1 by decide +kernel,Rat.cast_one] at h
    nlinarith [show 0 ≤ dist (x 0) (x 1) from dist_nonneg]
theorem balance : x 0+x 2+x 4+x 6=0 := by
  ext i; fin_cases i <;> norm_num [x,table]
end
end Density.Prism
