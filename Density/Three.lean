module
public import Density.ThreeLP
public import Density.CapThree
@[expose] public section
noncomputable section
open Set Metric Module
open scoped Classical
namespace Density.Three

private theorem algebra {R : ℝ} (a : 1 ≤ R) (b : R < 2) :
    (R-1/R)^3 ≤ R^3-R^2 := by
  have p : 0 < R := by linarith
  let t := R-1
  have pt : 0 ≤ t := by unfold t; linarith
  have lt : t ≤ 1 := by unfold t; linarith
  have g : t^5+2*t^4 ≤ 2*t^3+5*t^2+t := by
    linarith [pow_le_pow_of_le_one pt lt (show 2 ≤ 5 by decide),
      pow_le_pow_of_le_one pt lt (show 2 ≤ 4 by decide),pow_nonneg pt 3,sq_nonneg t]
  unfold t at g
  field_simp
  linarith

private theorem large_impossible {R m n k : ℝ} (a : 1 ≤ R) (b : R < 2)
    (need : 16*R^3 ≤ m) (split : m = n+k) (cap : n < 16*R^2-1)
    (inner : k ≤ 1 ∨ k*R^3 ≤ m*(R-1/R)^3) : False := by
  have p : 0 < R := by linarith
  have m0 : 0 ≤ m := le_trans (by positivity) need
  rcases inner with e|e
  · linarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr a)]
  · have h := mul_le_mul_of_nonneg_left (algebra a b) m0
    have f := mul_le_mul_of_nonneg_right need (sq_nonneg R)
    have g := mul_lt_mul_of_pos_right cap (pow_pos p 3)
    rw [split] at h f e
    linarith [pow_pos p 3]

private theorem reduce {ι : Type} [Fintype ι] {R : ℝ} (p : 0 < R) (lt : R < 2)
    (x : ι → E 3) (inside : ∀ i, ‖x i‖ ≤ R)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    (need : 16*R^3 ≤ (Fintype.card ι:ℝ))
    (core : ∀ L : ℝ, 0 < L → let k := (Finset.univ.filter (fun i => ‖x i‖ ≤ L)).card
      2 ≤ k → (k:ℝ)*R^3 ≤ (Fintype.card ι:ℝ)*L^3) :
    Fintype.card ι ≤ 6 := by
  by_contra! bad
  have nz (small : R < 1) (i) : x i ≠ 0 := by
    obtain ⟨j,_,ne⟩ := Finset.exists_mem_ne
      (s := (Finset.univ : Finset ι)) (by rw [Finset.card_univ]; omega) i
    intro e
    have a := sep j i ne
    rw [e,dist_zero_right] at a
    linarith [inside j]
  by_cases lo : R^2 ≤ 1/2
  · have b := (Sharp.rankin ⊤ Finset.univ x (by simp)
      (fun i _ => nz (by nlinarith) i) (by
        intro i _ j _ ne
        have h := pow_le_pow_left₀ zero_le_one (sep i j ne) 2
        rw [dist_eq_norm,norm_sub_sq_real] at h
        linarith [pow_le_pow_left₀ (norm_nonneg _) (inside i) 2,
          pow_le_pow_left₀ (norm_nonneg _) (inside j) 2])).1
    simp [finrank_euclideanSpace] at b
    omega
  let L := max 0 (R-1/R)
  let v := fun i => ‖x i‖⁻¹ • x i
  have norm (i) (h : L < ‖x i‖) : ‖v i‖ = 1 := by
    have a := (le_max_left _ _).trans_lt h
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),inv_mul_cancel₀ a.ne']
  have off (i j) (hi : L < ‖x i‖) (hj : L < ‖x j‖) (ne : i ≠ j) :=
    Sharp.shell p hi hj (inside i) (inside j) (sep i j ne)
  by_cases a : R < 1
  · have all (i) : L < ‖x i‖ := max_lt (norm_pos_iff.mpr (nz a i))
      (lt_of_le_of_lt (sub_nonpos.mpr ((le_div_iff₀ p).mpr (by nlinarith))) (norm_pos_iff.mpr (nz a i)))
    have u := fun i => norm i (all i)
    have o := fun i j => off i j (all i) (all j)
    have bound := Sector.three_bound v u p (lt_of_not_ge lo) o
    have le : (Fintype.card ι:ℝ) < 15 := by nlinarith
    exact bad.not_ge (exclude v u (lt_of_not_ge lo) a p o need
      (by have : Fintype.card ι < 15 := by exact_mod_cast le
          omega))
  let S := Finset.univ.filter (fun i => ¬ ‖x i‖ ≤ L)
  let T := Finset.univ.filter (fun i => ‖x i‖ ≤ L)
  have mem (i : ↥S) := lt_of_not_ge (Finset.mem_filter.mp i.property).2
  have b := Sector.three_bound (fun i : ↥S => v i) (fun i => norm i (mem i)) p
    (lt_of_not_ge lo) (fun i j ne => off i j (mem i) (mem j) (fun e => ne (Subtype.ext e)))
  rw [Fintype.card_coe] at b
  have e : T.card + S.card = Fintype.card ι :=
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => ‖x i‖ ≤ L)).trans Finset.card_univ
  apply large_impossible (k := T.card) (le_of_not_gt a) lt need
    (by exact_mod_cast (show Fintype.card ι = S.card+T.card by omega)) b
  by_cases k : T.card ≤ 1
  · left; exact_mod_cast k
  have l : 0 < L := by
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge k)
    linarith [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,sep i j ne,
      dist_triangle (x i) 0 (x j),dist_zero_right (x i),dist_zero_left (x j)]
  have eq : L = R-1/R := max_eq_right (by
    by_contra! h
    unfold L at l
    rw [max_eq_left h.le] at l; exact lt_irrefl _ l)
  right
  rw [← eq]
  exact core L l (by change 2 ≤ T.card; omega)

theorem upper : PaperII.ThreeUpper := by
  intro P b hb
  obtain ⟨δ,h⟩ := closest_exists (hb.1.trans (Finset.card_filter_le _ _))
  let S := hits P (closedBall b.c b.r)
  let R := b.r/δ
  have p : 0 < R := div_pos b.pos h.pos
  let x := fun i : ↥S => δ⁻¹ • (i.val-b.c)
  have norm (i) : ‖x i‖ = dist i.val b.c/δ := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),← dist_eq_norm,inv_mul_eq_div]
  have ins (i) : ‖x i‖ ≤ R := by
    rw [norm]
    exact div_le_div_of_nonneg_right (mem_closedBall.mp (Finset.mem_filter.mp i.property).2) h.pos.le
  have sep (i j) (ne : i ≠ j) : 1 ≤ dist (x i) (x j) := by
    unfold x
    rw [dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),inv_mul_eq_div,one_le_div h.pos]
    exact h.sep _ (Finset.mem_filter.mp i.property).1 _ (Finset.mem_filter.mp j.property).1
      (fun e => ne (Subtype.ext e))
  have need : 16*R^3 ≤ (Fintype.card ↥S:ℝ) := by
    have t := Balls.lower h hb
    rw [mul_div_assoc] at t
    rw [Fintype.card_coe]
    change 2*(2*R)^3 ≤ (S.card:ℝ) at t
    linarith
  have lt : R < 2 := by
    have t := packing h b.c b.pos
    rw [mul_div_assoc] at t
    change (S.card:ℝ) ≤ (1+2*R)^3 at t
    rw [Fintype.card_coe] at need
    by_contra! ge
    nlinarith [pow_nonneg (sub_nonneg.mpr ge) 3,sq_nonneg (R-2)]
  change S.card ≤ 6
  rw [← Fintype.card_coe]
  apply reduce p lt x ins sep need
  intro L pl
  let T := Finset.univ.filter (fun i => ‖x i‖ ≤ L)
  let j : Ball 3 := ⟨b.c,L*δ,mul_pos pl h.pos⟩
  have le : T.card ≤ (balls 3).n P j := by
    apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    have a := (Finset.mem_filter.mp hi).2
    rw [norm] at a
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp i.property).1,
      mem_closedBall.mpr ((div_le_iff₀ h.pos).mp a)⟩
  intro _ hk
  have t := hb.2 j (le_trans hk le)
  change ((balls 3).n P j:ℝ)/(L*δ)^3 ≤ (S.card:ℝ)/b.r^3 at t
  rw [div_le_div_iff₀ (pow_pos (mul_pos pl h.pos) _) (pow_pos b.pos _)] at t
  have a := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (pow_pos b.pos 3).le).trans t
  rw [Fintype.card_coe]
  change (T.card:ℝ)*(b.r/δ)^3 ≤ _
  have := h.pos
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith
end Density.Three

namespace Density.PaperII
theorem three_upper : ThreeUpper := Three.upper
theorem counts_three : (disk 3).K = 6 ∧ (disk 3).L = 6 := three_of_upper three_upper
end Density.PaperII
