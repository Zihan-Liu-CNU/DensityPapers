module

public import Density.DistanceMatrix
public import Mathlib.Data.Sym.Card

@[expose] public section
noncomputable section
open Module Set
open scoped Classical
namespace Density.MatrixBound
variable {m n : ℕ}

/-- Schur powers of a real Gram matrix are positive semidefinite. -/
theorem power_sum (x : Fin m → E n) (k : ℕ) (c : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * inner ℝ (x i) (x j)^k := by
  induction k generalizing c with
  | zero =>
    simp only [pow_zero,mul_one,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_self_nonneg _
  | succ k ih =>
    have h := Finset.sum_nonneg (s := Finset.univ)
      (fun a _ => ih (fun i => c i * x i a))
    rw [Finset.sum_comm] at h
    apply h.trans_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    conv_rhs => rhs; rhs; rw [PiLp.inner_apply]
    rw [Finset.mul_sum,Finset.mul_sum]
    simp_rw [Real.inner_apply]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def B (n : ℕ) : ℝ := n*(n+1:ℝ)/2

private def features (x : Fin m → E n) : Sym2 (Fin n) → E m :=
  Sym2.lift ⟨fun a b => WithLp.toLp 2 (fun i => x i a * x i b),by
    intro a b; ext i; exact mul_comm _ _⟩

private theorem square_row (x : Fin m → E n) (i : Fin m) :
    WithLp.toLp 2 (fun j => inner ℝ (x i) (x j)^2) ∈ Submodule.span ℝ (range (features x)) := by
  let V := Submodule.span ℝ (range (features x))
  have mem (a b : Fin n) : (x i a * x i b) • features x s(a,b) ∈ V :=
    V.smul_mem _ (Submodule.subset_span (mem_range_self _))
  have h := V.sum_mem (t := Finset.univ) (fun a _ =>
    V.sum_mem (t := Finset.univ) (fun b _ => mem a b))
  have eq : (∑ a, ∑ b, (x i a * x i b) • features x s(a,b)) =
      WithLp.toLp 2 (fun j => inner ℝ (x i) (x j)^2) := by
    ext j
    let e : E m →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin m => ℝ) j
    change e (∑ a, ∑ b, (x i a * x i b) • features x s(a,b)) = inner ℝ (x i) (x j)^2
    simp only [map_sum,map_smul,smul_eq_mul,features,Sym2.lift_mk,PiLp.inner_apply,Real.inner_apply,
      sq,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change x i a * x i b * (x j a * x j b) = _
    ring
  rw [← eq]
  exact h

theorem fourth (x : Fin m → E n) (unit : ∀ i, ‖x i‖ = 1) :
    (m:ℝ)^2 ≤ B n * ∑ i, ∑ j, inner ℝ (x i) (x j)^4 := by
  let V := Submodule.span ℝ (range (features x))
  have dim : (finrank ℝ V:ℝ) ≤ B n := by
    have h := finrank_range_le_card (R := ℝ) (features x)
    rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel] at h
    have g : 2 * finrank ℝ V ≤ (n+1)*n :=
      (Nat.mul_le_mul_left 2 h).trans (Nat.mul_div_le _ _)
    have a : 2 * (finrank ℝ V:ℝ) ≤ ((n:ℝ)+1)*n := by exact_mod_cast g
    unfold B
    linarith
  have row (i) : ∑ j, proj V i j * inner ℝ (x i) (x j)^2 = 1 := by
    have h := reproduce V (square_row x i) i
    change (∑ j, proj V i j * inner ℝ (x i) (x j)^2) = inner ℝ (x i) (x i)^2 at h
    simpa only [real_inner_self_eq_norm_sq,unit,one_pow] using h
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun a => proj V a.1 a.2) (fun a => inner ℝ (x a.1) (x a.2)^2)
  simp only [Fintype.sum_prod_type,row,mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  simp_rw [show ∀ a : ℝ, (a^2)^2 = a^4 from fun a => by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right dim (by positivity))

/-- Paper V, Lemma 6. The inner products need only a one-sided bound. -/
theorem one_sided (x : Fin m → E n) (unit : ∀ i, ‖x i‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (off : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ t)
    (small : B n * t^3 * (1+t) ≤ 1/2) : (m:ℝ) ≤ 4*B n := by
  have bp : 0 ≤ B n := by unfold B; positivity
  by_cases hm : m = 0
  · subst m; simp; exact bp
  have mp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let g i j := inner ℝ (x i) (x j)
  let u := t^3*(1+t)
  have up : 0 ≤ u := by unfold u; positivity
  have row (i) : ∑ j, (g i j^3 + g i j^4) ≤ 2 + m*u := by
    calc
      _ ≤ ∑ j, ((if i=j then (2:ℝ) else 0) + u) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases he : i=j
        · subst j
          simp only [ite_true,g,real_inner_self_eq_norm_sq,unit,one_pow]
          linarith
        rw [ite_eq_right he,zero_add,show g i j^3+g i j^4 = g i j^3*(1+g i j) by ring]
        have ge : -1 ≤ g i j := by
          have a := abs_real_inner_le_norm (x i) (x j)
          rw [unit,unit,one_mul] at a
          exact (abs_le.mp a).1
        have le : g i j ≤ t := off i j he
        rcases le_total (g i j) 0 with h|h
        · have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g i j)) h
          exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : g i j^3 ≤ 0) (by linarith : 0 ≤ 1+g i j)).trans up
        · exact mul_le_mul (pow_le_pow_left₀ h le 3) (by linarith) (by linarith) (by positivity)
      _ = _ := by simp [Finset.sum_add_distrib]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have b := power_sum x 3 (fun _ => 1)
  simp only [one_mul] at b
  unfold g at a
  have w := fourth x unit
  have k : B n * u ≤ 1/2 := by unfold u; linarith
  apply le_of_mul_le_mul_left _ mp
  linarith [mul_le_mul_of_nonneg_left a bp,mul_nonneg bp b,mul_le_mul_of_nonneg_left k (sq_nonneg (m:ℝ))]
end Density.MatrixBound
