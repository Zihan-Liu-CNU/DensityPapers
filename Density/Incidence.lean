module
public import Density.Walsh
@[expose] public section
noncomputable section
open Module Real Set
open scoped Classical
namespace Density.Design
set_option maxHeartbeats 1600000
variable {q t p d : ℕ} [NeZero q] {J : Type} [Fintype J]

def weight (H : J → ZMod q → ℝ) (p : ℕ) (a : Fin t) (b : ZMod q) (j : J)
    (k : ZMod q × ZMod q) : ℝ :=
  if b=intercept a k then H j k.1 / √((p:ℝ)*Fintype.card J) else 0

theorem parallel_lines (hp : 0 < p) (hj : 0 < Fintype.card J) (H : J → ZMod q → ℝ)
    (ort : ∀ x y, ∑ j, H j x*H j y = if x=y then (Fintype.card J:ℝ) else 0)
    (a : Fin t) (k l : ZMod q × ZMod q) :
    (∑ b, ∑ j, ∑ _ : Fin p, weight H p a b j k * weight H p a b j l) =
      if k=l then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem (intercept a k) (Finset.mem_univ _) (by
    intro b _ ne; simp [weight,ne])]
  by_cases h : intercept a k = intercept a l
  · let R := (p:ℝ)*Fintype.card J
    have rp : 0 < R := by unfold R; positivity
    have e (j) : (∑ _ : Fin p, weight H p a (intercept a k) j k * weight H p a (intercept a k) j l) =
        (p:ℝ)*(H j k.1*H j l.1/R) := by
      simp only [weight,h,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [div_mul_div_comm,← sq,Real.sq_sqrt rp.le]
    simp_rw [e,← Finset.mul_sum,← Finset.sum_div,ort]
    by_cases u : k.1=l.1
    · have v : k=l := by
        unfold intercept at h; rw [u] at h
        exact Prod.ext u (sub_left_inj.mp h)
      simp only [v,ite_true]
      unfold R; field_simp
    · simp [u,show k ≠ l from fun e => u (congrArg Prod.fst e)]
  · simp [weight,h,show k ≠ l from fun e => h (congrArg (intercept a) e)]

theorem cross_lines (hp : 0 < p) (hj : 0 < Fintype.card J) (H : J → ZMod q → ℝ)
    (sg : ∀ i j, |H i j|=1) (co : cop q t) (a b : Fin t) (ne : a ≠ b)
    (u v : ZMod q) (i j : J) :
    |∑ k, weight H p a u i k * weight H p b v j k| ≤ 1/((p:ℝ)*Fintype.card J) := by
  apply thin_sum _ _ (by positivity)
  · intro k
    unfold weight
    split <;> split
    · rw [abs_mul,abs_div,abs_div,sg,sg,abs_of_nonneg (sqrt_nonneg _),div_mul_div_comm,
        one_mul,Real.mul_self_sqrt (by positivity)]
    all_goals simp; positivity
  · intro k l hk hl
    simp only [weight,ne_eq,mul_eq_zero,not_or] at hk hl
    apply unique_cross co ne
    · have u1 : u=intercept a k := by by_contra e; exact hk.1 (by simp [e])
      have u2 : u=intercept a l := by by_contra e; exact hl.1 (by simp [e])
      exact u1.symm.trans u2
    · have v1 : v=intercept b k := by by_contra e; exact hk.2 (by simp [e])
      have v2 : v=intercept b l := by by_contra e; exact hl.2 (by simp [e])
      exact v1.symm.trans v2

def UnitCode (m d : ℕ) (α : ℝ) : Prop :=
  ∃ x : Fin m → E d, (∀ i, inner ℝ (x i) (x i) = 1) ∧
    ∀ i j, i ≠ j → |inner ℝ (x i) (x j)| ≤ α

theorem grid_aux (ht : 2 ≤ t) (co : cop q t) (hp : 0 < p) (hj : 0 < Fintype.card J)
    (H : J → ZMod q → ℝ) (sg : ∀ i j, |H i j|=1)
    (ort : ∀ x y, ∑ j, H j x*H j y = if x=y then (Fintype.card J:ℝ) else 0)
    (size : t*q*Fintype.card J*p ≤ d+q^2) :
    UnitCode (d+q^2) d (1/(((t:ℝ)-1)*p*Fintype.card J)) := by
  let I := (Fin t × ZMod q × J × Fin p) ⊕ Fin (d+q^2-t*q*Fintype.card J*p)
  let tag : I → Fin t := Sum.elim Prod.fst (fun _ => ⟨0,by omega⟩)
  let w : I → (ZMod q × ZMod q) → ℝ :=
    Sum.elim (fun i => weight H p i.1 i.2.1 i.2.2.1) (fun _ _ => 0)
  let c := fun a k => (WithLp.toLp 2 (fun i => if tag i=a then w i k else 0) : EuclideanSpace ℝ I)
  have card : Fintype.card I = d+q^2 := by
    simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card,← mul_assoc]
    omega
  have dim : Fintype.card I = d+Fintype.card (ZMod q × ZMod q) := by simp [card,ZMod.card,sq]
  have ortho (a k b l) : inner ℝ (c a k) (c b l) = if a=b then (if k=l then 1 else 0) else 0 := by
    rw [PiLp.inner_apply]
    simp only [c,Real.inner_apply]
    by_cases e : a=b
    · subst b
      rw [ite_eq_left rfl,Fintype.sum_sum_type,Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (by
        intro b _ ne; simp [tag,ne])]
      by_cases z : (⟨0,by omega⟩ : Fin t)=a <;> simpa [w,tag,z,Fintype.sum_prod_type,mul_comm] using parallel_lines hp hj H ort a k l
    · rw [ite_eq_right e]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : tag i=a <;> simp [h,e]
  obtain ⟨x,hx⟩ := blocks ht dim tag w c (fun _ _ _ => rfl) (by
    intro a k b l; rw [ortho]; by_cases h : k=l <;> simp [h])
  let f := (Fintype.equivFinOfCardEq card).symm
  have tp : 0 < (t:ℝ)-1 := sub_pos.mpr (by exact_mod_cast ht)
  refine ⟨fun i => x (f i),fun i => by rw [hx]; simp,fun i j ne => ?_⟩
  rw [hx,ite_eq_right (f.injective.ne ne),zero_add]
  split
  · rw [zero_mul,abs_zero]; positivity
  rename_i e
  have cross : |∑ k, w (f i) k*w (f j) k| ≤ 1/((p:ℝ)*Fintype.card J) := by
    generalize f i = u, f j = v at e ⊢
    cases u with
    | inr => simp [w]; positivity
    | inl u =>
      cases v with
      | inr => simp [w]; positivity
      | inl v => exact cross_lines hp hj H sg co u.1 v.1 e _ _ _ _
  rw [abs_mul,neg_div,abs_neg,abs_of_pos (by positivity : 0 < 1/((t:ℝ)-1))]
  apply (mul_le_mul_of_nonneg_left cross (by positivity)).trans_eq
  rw [div_mul_div_comm,one_mul,mul_assoc]
end Density.Design
