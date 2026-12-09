module

public import Density.UnitShape

@[expose] public section

noncomputable section
open Metric
open scoped Classical
namespace Density.Witness

-- Rational unit-circle points. Every squared edge exceeds 8/3.
def tri (i : Fin 3) : E 2 := WithLp.toLp 2 (fun k =>
  if k = 0 then (if i = 0 then 1 else -8/17) else
  (if i = 0 then 0 else if i = 1 then 15/17 else -15/17))
def triangle := Finset.univ.image tri

theorem tri_sep {i j} (hne : i ≠ j) : 8/3 < dist (tri i) (tri j)^2 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    norm_num [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs,tri]

theorem tri_card : triangle.card = 3 := by
  have hi : Function.Injective tri := by
    intro i j eq
    by_contra ne
    have h := tri_sep ne
    rw [eq,dist_self] at h
    norm_num at h
  simp [triangle,Finset.card_image_of_injective _ hi]

theorem tri_full {b} (h : (balls 2).Best triangle b) : (balls 2).n triangle b = 3 := by
  have full : (balls 2).n triangle (unit 2) = 3 := by
    change (hits triangle (closedBall 0 1)).card = 3
    rw [hits,Finset.filter_eq_self.mpr,tri_card]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [mem_closedBall,dist_zero_right]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one
    fin_cases i <;> norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,tri,Real.norm_eq_abs,sq_abs]
  have hu : (balls 2).n triangle b ≤ 3 :=
    (Finset.card_filter_le triangle (· ∈ closedBall b.c b.r)).trans tri_card.le
  have hn := h.1
  have a := h.2 (unit 2) (by omega)
  rw [Family.score,Family.score,full] at a
  change (3:ℕ) / (1:ℝ)^2 ≤ _ / b.r^2 at a
  by_contra he
  rw [show (balls 2).n triangle b = 2 by omega,le_div_iff₀ (pow_pos b.pos _)] at a
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (hits triangle (closedBall b.c b.r)).card from hn)
  obtain ⟨hx,hu⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hv⟩ := Finset.mem_filter.mp hy
  have le : dist x y ≤ 2*b.r := by
    linarith [mem_closedBall.mp hu,mem_closedBall.mp hv,dist_triangle x b.c y,dist_comm b.c y]
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  norm_num at a
  linarith [tri_sep (show i ≠ j from fun e => ne (congrArg tri e)),
    pow_le_pow_left₀ dist_nonneg le 2]

theorem triangle_lower : 3 ≤ (disk 2).K := by
  have hp : 2 ≤ triangle.card := by rw [tri_card]; decide
  obtain ⟨δ,h⟩ := closest_exists hp
  obtain ⟨q,hq⟩ := (disk 2).selected_exists true hp
  exact le_csSup ((disk 2).bounded true)
    ⟨_,δ,q,h,hq,(disk_n _ _).trans (tri_full ((disk_best _ _).mp hq.1))⟩
end Density.Witness
