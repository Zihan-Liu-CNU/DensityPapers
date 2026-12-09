module

public import Density.Results

@[expose] public section

noncomputable section
open Metric Set
open scoped Classical
namespace Density.Witness
variable {d : ℕ}

def unit (d : ℕ) : Ball d := ⟨0,1,one_pos⟩
def vertex (a : Fin d × Bool) : E d :=
  EuclideanSpace.single a.1 (if a.2 then (1:ℝ) else -1)
def cross (d : ℕ) := Finset.univ.image (@vertex d)

theorem gram (a b : Fin d × Bool) :
    inner ℝ (vertex a) (vertex b) =
      if a.1 = b.1 then (if a.2 = b.2 then 1 else -1) else 0 := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  by_cases he : i=j <;> cases s <;> cases t <;>
    simp [vertex,EuclideanSpace.inner_single_left,he,Ne.symm]

theorem norm_vertex (a : Fin d × Bool) : ‖vertex a‖ = 1 := by
  have h := gram a a
  rw [real_inner_self_eq_norm_sq] at h
  simp only [ite_true] at h
  nlinarith [norm_nonneg (vertex a)]

theorem distance (a b : Fin d × Bool) (hne : a ≠ b) :
    dist (vertex a) (vertex b)^2 = if a.1 = b.1 then 4 else 2 := by
  rw [dist_eq_norm,norm_sub_sq_real,norm_vertex,norm_vertex,gram]
  by_cases h : a.1 = b.1
  · have ht : a.2 ≠ b.2 := fun e => hne (Prod.ext h e)
    norm_num [h,ht]
  · norm_num [h]

theorem inj : Function.Injective (@vertex d) := by
  intro a b e
  by_contra h
  have eq := distance a b h
  rw [e,dist_self] at eq
  split at eq <;> norm_num at eq

theorem card_cross (d : ℕ) : (cross d).card = 2*d := by
  rw [cross,Finset.card_image_of_injective _ inj]
  simp [Nat.mul_comm]

theorem covers (d : ℕ) : (balls d).n (cross d) (unit d) = 2*d := by
  change (hits (cross d) (closedBall 0 1)).card = _
  rw [hits,Finset.filter_eq_self.mpr,card_cross]
  rintro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  simp [mem_closedBall,norm_vertex]

theorem small_count (b : Ball d) (hr : b.r < 1) : (balls d).n (cross d) b ≤ d := by
  let S := hits (cross d) (closedBall b.c b.r)
  have rep (x : ↥S) : ∃ a, vertex a = x.val := by
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp x.property).1
    exact ⟨a,he⟩
  choose f hf using rep
  have hi : Function.Injective (fun x => (f x).1) := by
    intro x y he
    by_contra ne
    have hn : f x ≠ f y := fun e => ne (Subtype.ext (by rw [← hf x,← hf y,e]))
    have eq := distance _ _ hn
    rw [ite_eq_left_iff.mpr (fun h => (h he).elim),hf,hf] at eq
    have hx := mem_closedBall.mp (Finset.mem_filter.mp x.property).2
    have hy := mem_closedBall.mp (Finset.mem_filter.mp y.property).2
    have a : dist x.val y.val < 2 := by linarith [dist_triangle x.val b.c y.val,dist_comm b.c y.val]
    nlinarith [dist_nonneg (x := x.val) (y := y.val)]
  have h := Fintype.card_le_of_injective _ hi
  change S.card ≤ d
  simpa only [Fintype.card_coe,Fintype.card_fin] using h

theorem radius_sq (b : Ball d) (hp : 2 ≤ (balls d).n (cross d) b) :
    ((balls d).n (cross d) b : ℝ) - 1 ≤ ((balls d).n (cross d) b : ℝ)*b.r^2 := by
  let A := hits (cross d) (closedBall b.c b.r)
  let S := A.image (· - b.c)
  have hc : S.card = (balls d).n (cross d) b :=
    Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hn : 0 < (S.card:ℝ) := by rw [hc]; exact_mod_cast (show 0 < (balls d).n (cross d) b by omega)
  have bound (x) (hx : x ∈ S) : ‖x‖ ≤ b.r := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    simpa [dist_eq_norm] using mem_closedBall.mp (Finset.mem_filter.mp hu).2
  have sep (x) (hx : x ∈ S) (y) (hy : y ∈ S) (ne : x ≠ y) : 2 ≤ dist x y ^ 2 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    rw [dist_sub_right,distance i j (by intro e; subst j; contradiction)]
    split <;> norm_num
  have row (x) (hx : x ∈ S) : 2*((S.card:ℝ)-1) ≤ ∑ y ∈ S, dist x y ^ 2 := by
    calc
      _ = ∑ y ∈ S, ((2:ℝ) - if x=y then 2 else 0) := by
        simp [Finset.sum_sub_distrib,hx]; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases he : x=y
        · simp [he]
        · simpa [he] using sep x hx y hy he
  have h := Finset.sum_le_sum row
  rw [Sharp.centroid,Finset.sum_const,nsmul_eq_mul] at h
  have g := Finset.sum_le_sum (fun x hx => pow_le_pow_left₀ (norm_nonneg x) (bound x hx) 2)
  rw [Finset.sum_const,nsmul_eq_mul] at g
  rw [← hc]
  apply le_of_mul_le_mul_left _ hn
  nlinarith [mul_le_mul_of_nonneg_left g hn.le,sq_nonneg ‖∑ x ∈ S, x‖]

private theorem large (b : Ball d) (hr : 1 ≤ b.r) :
    ((balls d).n (cross d) b : ℝ) ≤ (2*d:ℝ)*b.r^d := by
  have h : (balls d).n (cross d) b ≤ 2*d :=
    (Finset.card_filter_le (cross d) (· ∈ closedBall b.c b.r)).trans (card_cross d).le
  exact (show ((balls d).n (cross d) b : ℝ) ≤ 2*d by exact_mod_cast h).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))

private theorem oct_small (b : Ball 3) (hp : 2 ≤ (balls 3).n (cross 3) b) (hr : b.r < 1) :
    ((balls 3).n (cross 3) b : ℝ) < 6*b.r^3 := by
  have h := radius_sq b hp
  have hi := small_count b hr
  have pos := b.pos
  interval_cases (balls 3).n (cross 3) b <;> norm_num at h ⊢
  · have a : 7/10 < b.r := by nlinarith
    nlinarith [pow_lt_pow_left₀ a (by norm_num) (by decide : 3 ≠ 0)]
  · have a : 4/5 < b.r := by nlinarith
    nlinarith [pow_lt_pow_left₀ a (by norm_num) (by decide : 3 ≠ 0)]

theorem unit_best (hd : d=2 ∨ d=3 ∨ d=4) : (balls d).Best (cross d) (unit d) := by
  refine ⟨by rw [covers]; omega,fun b hb => ?_⟩
  unfold Family.score
  rw [covers]
  change _ / b.r^d ≤ _ / (1:ℝ)^d
  rw [one_pow,div_one,div_le_iff₀ (pow_pos b.pos _)]
  push_cast
  rcases le_or_gt 1 b.r with h|h
  · exact large b h
  have lo := radius_sq b hb
  have hi := small_count b h
  rcases hd with rfl|rfl|rfl
  · have e := le_antisymm hi hb
    rw [e] at lo ⊢
    norm_num at lo ⊢
    linarith
  · norm_num
    exact (oct_small b hb h).le
  · interval_cases (balls 4).n (cross 4) b <;> norm_num at lo ⊢ <;> nlinarith [sq_nonneg (b.r^2-1/2)]

theorem octahedron {b : Ball 3} (hb : (balls 3).Best (cross 3) b) :
    (balls 3).n (cross 3) b = 6 := by
  have a := hb.2 (unit 3) (by rw [covers]; decide)
  unfold Family.score at a
  rw [covers] at a
  change ((2*3:ℕ):ℝ) / (1:ℝ)^3 ≤ _ / b.r^3 at a
  norm_num at a
  rw [le_div_iff₀ (pow_pos b.pos _)] at a
  have hr : 1 ≤ b.r := le_of_not_gt (fun lt => (oct_small b hb.1 lt).not_ge a)
  have lo : 6 ≤ ((balls 3).n (cross 3) b : ℝ) := by linarith [one_le_pow₀ (n := 3) hr]
  exact le_antisymm ((Finset.card_filter_le (cross 3) (· ∈ closedBall b.c b.r)).trans (card_cross 3).le)
    (by exact_mod_cast lo)
end Density.Witness
