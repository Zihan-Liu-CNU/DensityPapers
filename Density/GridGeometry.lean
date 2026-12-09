module

public import Density.Grid
public import Density.Bounds

@[expose] public section

noncomputable section
open scoped Classical
namespace Density.Grid

theorem plane_dist (x y : E 2) : dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

def Fits (x : E 2) (a : Cell) (r : ℤ) :=
  |x 0-a.1| ≤ (r:ℝ) ∧ |x 1-a.2| ≤ (r:ℝ)

private theorem coord {x y : ℝ} {a b r s : ℤ} (hx : |x-a| ≤ (r:ℝ)) (hy : |y-b| ≤ (s:ℝ)) :
    (low a b (r+s) : ℝ)^2 ≤ (x-y)^2 ∧ (x-y)^2 ≤ (high a b (r+s) : ℝ)^2 := by
  unfold low high
  push_cast
  have l : max 0 (|(a:ℝ)-b|-(r+s)) ≤ |x-y| := by
    refine max_le (abs_nonneg _) ?_
    linarith [abs_sub_le (a:ℝ) x b,abs_sub_le x y b,abs_sub_comm (a:ℝ) x]
  have u : |x-y| ≤ |(a:ℝ)-b|+(r+s) := by
    linarith [abs_sub_le x a y,abs_sub_le (a:ℝ) b y,abs_sub_comm (b:ℝ) y]
  rw [← sq_abs (x-y)]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) l 2,pow_le_pow_left₀ (abs_nonneg _) u 2⟩

theorem ok_of_dist {x y : E 2} {a b : Cell} {r s : ℤ} {m n : ℕ}
    (hx : Fits x a r) (hy : Fits y b s)
    (hi : dist x y ^ 2 ≤ (2*n:ℝ)^2) (lo : 2*(2*n:ℝ)^2 ≤ m*dist x y ^ 2) :
    ok m n (r+s) a b = true := by
  obtain ⟨a₁,a₂⟩ := coord hx.1 hy.1
  obtain ⟨b₁,b₂⟩ := coord hx.2 hy.2
  rw [plane_dist] at hi lo
  apply decide_eq_true
  constructor
  · exact_mod_cast (add_le_add a₁ b₁).trans hi
  · exact_mod_cast lo.trans (mul_le_mul_of_nonneg_left (add_le_add a₂ b₂) (Nat.cast_nonneg m))

def box (x : E 2) : Cell := (2*⌊x 0/2⌋+1,2*⌊x 1/2⌋+1)
theorem fits_box (x : E 2) : Fits x (box x) 1 := by
  have f (a : ℝ) : |a- (2*(⌊a/2⌋:ℝ)+1)| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [Int.floor_le (a/2),Int.lt_floor_add_one (a/2)])
  unfold Fits box
  push_cast
  exact ⟨f _,f _⟩

def pole (n : ℕ) : E 2 := EuclideanSpace.single 0 (2*n:ℝ)
theorem pole_zero (n : ℕ) : pole n 0 = 2*n := by simp [pole]
theorem pole_one (n : ℕ) : pole n 1 = 0 := by simp [pole]

private theorem in_cells {x : E 2} {m n : ℕ} (hn : 0 < n)
    (a : dist x 0 ^ 2 ≤ (2*n:ℝ)^2 ∧ 2*(2*n:ℝ)^2 ≤ m*dist x 0 ^ 2)
    (b : dist x (pole n)^2 ≤ (2*n:ℝ)^2 ∧ 2*(2*n:ℝ)^2 ≤ m*dist x (pole n)^2) :
    box x ∈ cells m n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < dist x 0 ^ 2 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) a.2) (Nat.cast_nonneg m)
  have h1 : 0 < dist x (pole n)^2 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) b.2) (Nat.cast_nonneg m)
  have ha := a.1
  have hb := b.1
  simp only [plane_dist,pole_zero,pole_one,PiLp.zero_apply,sub_zero] at ha hb h0 h1
  have u : 0 < x 0 := by nlinarith
  have v : x 0 < 2*n := by nlinarith
  have yl : -(2*n:ℝ) < x 1 := by nlinarith [sq_pos_of_pos u]
  have yu : x 1 < (2*n:ℝ) := by nlinarith [sq_pos_of_pos u]
  have i0 : (0:ℤ) ≤ ⌊x 0/2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have i1 : ⌊x 0/2⌋ < (n:ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
  have j0 : -(n:ℤ) ≤ ⌊x 1/2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have j1 : ⌊x 1/2⌋ < (n:ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
  apply List.mem_filter.mpr
  rw [Bool.and_eq_true]
  refine ⟨?_,?_,?_⟩
  · rw [List.mem_flatMap]
    refine ⟨⌊x 0/2⌋.toNat,List.mem_range.mpr (by omega),?_⟩
    rw [List.mem_map]
    refine ⟨(⌊x 1/2⌋+(n:ℤ)).toNat,List.mem_range.mpr (by omega),?_⟩
    unfold box
    apply Prod.ext <;> dsimp <;> omega
  · have t := @ok_of_dist x 0 (box x) (0,0) 1 0 m n (fits_box x) (by simp [Fits]) a.1 a.2
    rw [add_zero] at t
    exact t
  · have t := @ok_of_dist x (pole n) (box x) (2*n,0) 1 0 m n (fits_box x) (by simp [Fits,pole_zero,pole_one]) b.1 b.2
    rw [add_zero] at t
    exact t

private theorem align (a b : E 2) (hne : a ≠ b) (n : ℕ) (hn : 0 < n) :
    ∃ f : E 2 → E 2, f a = 0 ∧ f b = pole n ∧
      ∀ x y, dist (f x) (f y) = ((2*n:ℝ)/dist a b) * dist x y := by
  let r := (2*n:ℝ)/dist a b
  have hp := dist_pos.mpr hne
  have hr : 0 < r := div_pos (by positivity) hp
  let v := r • (b-a)
  have he : ‖v‖ = ‖pole n‖ := by
    rw [show v = r • (b-a) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm,
      dist_comm b a,show r * dist a b = 2*n from div_mul_cancel₀ _ hp.ne']
    simp [pole]
  let U := (ℝ ∙ (v-pole n))ᗮ.reflection
  refine ⟨fun x => U (r • (x-a)),by simp,Submodule.reflection_sub he,fun x y => ?_⟩
  rw [LinearIsometryEquiv.dist_map,dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,dist_sub_right]

set_option maxHeartbeats 800000 in
theorem exclude (tests : Tests) (S : Finset (E 2)) (lo : 5 ≤ S.card) (hi : S.card ≤ 11)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      2*dist a b^2 ≤ S.card*dist x y^2) : False := by
  let n := mesh S.card
  have hn : 0 < n := by unfold n; interval_cases S.card <;> decide
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨⟨a,b⟩,hab,hm⟩ := (S ×ˢ S).exists_max_image (fun p => dist p.1 p.2)
    ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩⟩
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  have hp : 0 < dist a b := (dist_pos.mpr ne).trans_le (hm (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩))
  have ne' := dist_pos.mp hp
  obtain ⟨f,fa,fb,fd⟩ := align a b ne' n hn
  have band (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      dist (f x) (f y)^2 ≤ (2*n:ℝ)^2 ∧ 2*(2*n:ℝ)^2 ≤ S.card * dist (f x) (f y)^2 := by
    have le : dist x y ≤ dist a b := hm (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
    rw [fd]
    constructor
    · apply pow_le_pow_left₀ (by positivity)
      exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2*n:ℝ)/dist a b)).trans
        (div_mul_cancel₀ _ hp.ne').le
    · have g := h a ha b hb x hx y hy hne
      field_simp
      nlinarith
  let T := (S.erase a).erase b
  have mem (x) (hx : x ∈ T) := Finset.mem_erase.mp hx
  have hmem (x) (hx : x ∈ T) : box (f x) ∈ cells S.card n := by
    obtain ⟨nb,hx⟩ := mem x hx
    obtain ⟨na,hx⟩ := Finset.mem_erase.mp hx
    apply in_cells hn
    · rw [← fa]; exact band x hx a ha na
    · rw [← fb]; exact band x hx b hb nb
  have adj (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hne : x ≠ y) :
      ok S.card n 2 (box (f x)) (box (f y)) = true := by
    have g := band x (Finset.mem_erase.mp (mem x hx).2).2 y (Finset.mem_erase.mp (mem y hy).2).2 hne
    have t := @ok_of_dist (f x) (f y) (box (f x)) (box (f y)) 1 1 S.card n (fits_box _) (fits_box _) g.1 g.2
    rw [show (1:ℤ)+1 = 2 by decide] at t
    exact t
  obtain ⟨_,test⟩ := tests _ lo hi
  have bad := Bits.run_sound (g := fun x => box (f x)) test T hmem adj
  unfold T at bad
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne'.symm,hb⟩),Finset.card_erase_of_mem ha] at bad
  omega
end Density.Grid
