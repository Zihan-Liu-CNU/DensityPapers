module
public import Density.Radius
@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace Density.Exact
variable {d : ℕ} {ι : Type} [Fintype ι] {R : ℝ} {x : ι → E d}

structure Model (R : ℝ) (x : ι → E d) : Prop where
  pos : 0 < R
  many : floorCount d ≤ Fintype.card ι
  size : (Fintype.card ι:ℝ) = 2*(2*R)^d
  pack : (Fintype.card ι:ℝ) ≤ (2*R+1)^d
  inside : ∀ i, ‖x i‖ ≤ R
  sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)
  localBound : ∀ L : ℝ, 0 < L →
    ((Finset.univ.filter (fun i => ‖x i‖ ≤ L)).card:ℝ) ≤ max 1 (2*(2*L)^d)

theorem Model.inner_le (H : Model R x) {b : ℚ} (pb : 0 < b) (rb : R ≤ b) :
    ((Finset.univ.filter (fun i => ‖x i‖ ≤ max 0 ((b:ℝ)-1/b))).card:ℝ) ≤ (I d b:ℝ) := by
  have p : 0 < (b:ℝ) := by exact_mod_cast pb
  let L := max 0 ((b:ℝ)-1/b)
  let T := Finset.univ.filter (fun i => ‖x i‖ ≤ L)
  change (T.card:ℝ) ≤ _
  have big : 1 < Fintype.card ι := lt_of_lt_of_le (by unfold floorCount; split <;> omega) H.many
  by_cases lt : b < 1
  · have a : (b:ℝ) < 1 := by exact_mod_cast lt
    have e : L=0 := max_eq_left (sub_nonpos.mpr ((le_div_iff₀ p).mpr (by nlinarith)))
    have empty : T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j,_,ne⟩ := Finset.exists_mem_ne (s := Finset.univ) (by simpa using big) i
      have z := (Finset.mem_filter.mp hi).2
      rw [e,norm_le_zero_iff] at z
      have t := H.sep j i ne
      rw [z,dist_zero_right] at t
      linarith [H.inside j]
    simp [empty,I,lt]
  rw [I,ite_eq_right lt]
  push_cast
  have a : 1 ≤ (b:ℝ) := by exact_mod_cast le_of_not_gt lt
  have e : L = (b:ℝ)-1/b := max_eq_right (sub_nonneg.mpr ((div_le_iff₀ p).mpr (by nlinarith)))
  by_cases l : 0 < L
  · rw [← e]; exact H.localBound L l
  have few : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    linarith [H.sep i j ne,dist_triangle (x i) 0 (x j),dist_zero_right (x i),dist_zero_left (x j),
      (Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2]
  exact le_trans (by exact_mod_cast few : (T.card:ℝ) ≤ 1) (le_max_left _ _)

theorem cell_sound (H : Model R x) {a b : ℚ} {w} (ok : cell d a b w = true)
    (lo : (a:ℝ) ≤ R) (hi : R ≤ b) : False := by
  rw [cell.eq_def,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pa,ab⟩,ok⟩ := ok
  have p : 0 < (a:ℝ) := by exact_mod_cast pa
  have pb := pa.trans ab
  have size : M d a ≤ Fintype.card ι := by
    apply max_le H.many
    apply Nat.ceil_le.mpr
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [H.size]
    gcongr
  have need : (M d a:ℝ) ≤ Fintype.card ι := by exact_mod_cast size
  cases w with
  | none =>
    rcases of_decide_eq_true ok with h|h
    · have t := (Rat.cast_lt (K := ℝ)).mpr h
      push_cast at t
      rw [H.size] at need
      exact t.not_ge (need.trans (by have := H.pos; gcongr))
    · have t := (Rat.cast_lt (K := ℝ)).mpr h
      push_cast at t
      have u := pow_le_pow_left₀ (by have := H.pos; positivity)
        (show (2*R+1)*a ≤ (2*a+1)*R by linarith) d
      have v := H.size.ge.trans H.pack
      rw [mul_pow,mul_pow] at u
      rw [mul_pow] at v t
      linarith [mul_le_mul_of_nonneg_right v (pow_nonneg p.le d),
        mul_lt_mul_of_pos_right t (pow_pos H.pos d)]
  | some ke =>
    obtain ⟨k,e⟩ := ke
    change (decide (0 < (M d a:ℚ)-I d b) && IntPoly.test d k e (1-1/(2*b^2)) (M d a-I d b)) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    let L := max 0 ((b:ℝ)-1/b)
    let S := Finset.univ.filter (fun i => ¬ ‖x i‖ ≤ L)
    let T := Finset.univ.filter (fun i => ‖x i‖ ≤ L)
    have cnt : (T.card:ℝ)+S.card = Fintype.card ι := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i => ‖x i‖ ≤ L)).trans Finset.card_univ
    have ub : (T.card:ℝ) ≤ (I d b:ℝ) := H.inner_le pb hi
    have pos := (Rat.cast_lt (K := ℝ)).mpr ok.1
    push_cast at pos
    have l (i : ↥S) : L < ‖x i‖ := lt_of_not_ge (Finset.mem_filter.mp i.property).2
    apply IntPoly.test_sound ok.2 (fun i : ↥S => ‖x i‖⁻¹ • x i)
    · intro i
      have z := (le_max_left _ _).trans_lt (l i)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr z),inv_mul_cancel₀ z.ne']
    · intro i j ne
      push_cast
      exact Sharp.shell (H.pos.trans_le hi) (l i) (l j) ((H.inside i).trans hi)
        ((H.inside j).trans hi) (H.sep i j (fun eq => ne (Subtype.ext eq)))
    · rw [Fintype.card_coe]; push_cast; linarith
    · rw [Fintype.card_coe]
      exact_mod_cast (show (0:ℝ) < S.card by linarith)

theorem column_sound (H : Model R x) {xs a} (ok : column d a xs = true) (lo : (a:ℝ) ≤ R)
    (hi : R < 3) : False := by
  induction xs generalizing a with
  | nil =>
    have e : (3:ℚ) ≤ a := of_decide_eq_true ok
    linarith [show (3:ℝ) ≤ a by exact_mod_cast e]
  | cons z xs ih =>
    obtain ⟨b,w⟩ := z
    rw [column,Bool.and_eq_true] at ok
    rcases le_total R (b:ℝ) with h|h
    · exact (cell_sound H ok.1 lo h).elim
    · exact ih ok.2 h

theorem rejected (H : Model R x) (hd : 4 ≤ d) (ok : checked d = true) (rad : radiusCheck d = true) : False := by
  have hi := radius H.pos x H.inside H.sep H.size.ge rad
  have lo : (1/2:ℝ) ≤ R := by
    by_contra! lt
    have e := pow_lt_pow_left₀ (show 2*R < 1 by linarith) (by have := H.pos; positivity) (show d ≠ 0 by omega)
    rw [one_pow] at e
    have a : 3 ≤ Fintype.card ι := le_trans (by unfold floorCount; split <;> omega) H.many
    linarith [H.size,show (3:ℝ) ≤ Fintype.card ι by exact_mod_cast a]
  obtain ⟨⟨n,xs⟩,_,h⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨rfl,h⟩ := h
  exact column_sound H h (by push_cast; exact lo) hi
end Density.Exact
