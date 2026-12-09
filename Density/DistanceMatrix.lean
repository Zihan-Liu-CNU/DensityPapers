module

public import Density.Core

@[expose] public section

/-! Paper V, Lemma 9. An alternative proof using the orthogonal projection
onto the span of the constant vector and the coordinate columns. -/
noncomputable section
open Set Module
open scoped Classical
namespace Density.MatrixBound
variable {m d : ℕ}
def proj (V : Submodule ℝ (E m)) (i j : Fin m) :=
  ∑ k, ((stdOrthonormalBasis ℝ V k).val i) * ((stdOrthonormalBasis ℝ V k).val j)

private theorem sym (V : Submodule ℝ (E m)) (i j : Fin m) : proj V i j = proj V j i := by
  unfold proj
  simp_rw [mul_comm]

theorem reproduce (V : Submodule ℝ (E m)) {x : E m} (hx : x ∈ V) (i : Fin m) :
    ∑ j, proj V i j * x j = x i := by
  let b := stdOrthonormalBasis ℝ V
  let e : E m →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin m => ℝ) i
  have h := congrArg (fun y : V => e y.val) (b.sum_repr' ⟨x,hx⟩)
  dsimp only at h
  rw [Submodule.coe_sum,map_sum] at h
  simp only [Submodule.coe_smul,map_smul,smul_eq_mul] at h
  unfold proj
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ = e x
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro k _
  change (∑ j, (b k).val i * (b k).val j * x j) =
    inner ℝ (b k).val x * (b k).val i
  rw [PiLp.inner_apply,Finset.sum_mul]
  simp_rw [Real.inner_apply]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem mass (V : Submodule ℝ (E m)) :
    ∑ i, ∑ j, (proj V i j)^2 = (finrank ℝ V : ℝ) := by
  let b := stdOrthonormalBasis ℝ V
  have row (i : Fin m) : ∑ j, (proj V i j)^2 = proj V i i := by
    simp_rw [sq]
    calc
      _ = ∑ j, proj V i j * (∑ k, (b k).val i * (b k).val j) := rfl
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        unfold proj
        apply Finset.sum_congr rfl
        intro k _
        have h := reproduce V (b k).property i
        change (∑ j, proj V i j * ((b k).val i * (b k).val j)) = (b k).val i * (b k).val i
        conv_rhs => rhs; rw [← h]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [row,proj]
  rw [Finset.sum_comm]
  have unit (k) : ∑ i, (b k).val i * (b k).val i = 1 := by
    have h := orthonormal_iff_ite.mp b.orthonormal k k
    change inner ℝ (b k).val (b k).val = _ at h
    simpa only [ite_true,PiLp.inner_apply,Real.inner_apply] using h
  change (∑ k, ∑ i, (b k).val i * (b k).val i) = _
  simp [unit]

private theorem trace_identity (x : Fin m → E d) (p : Fin m → Fin m → ℝ)
    (hs : ∀ i j, p i j = p j i) (hc : ∀ i, ∑ j, p i j = 1)
    (hx : ∀ i k, ∑ j, p i j * x j k = x i k) (c : ℝ) :
    ∑ i, ∑ j, p i j * (1 - c * dist (x i) (x j)^2) = (m : ℝ) := by
  have gram (i) : ∑ j, p i j * inner ℝ (x i) (x j) = ‖x i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    conv_rhs => rhs; rw [← hx i k]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have diag (i) : ∑ j, p i j * ‖x i‖^2 = ‖x i‖^2 := by rw [← Finset.sum_mul,hc,one_mul]
  have other : ∑ i, ∑ j, p i j * ‖x j‖^2 = ∑ i, ‖x i‖^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact (Finset.sum_congr rfl (fun i _ => congrArg (· * ‖x j‖^2) (hs i j))).trans (diag j)
  have he (i j) : p i j * (1 - c * dist (x i) (x j)^2) =
      p i j - c * (p i j * ‖x i‖^2 - 2 * (p i j * inner ℝ (x i) (x j)) + p i j * ‖x j‖^2) := by
    rw [dist_eq_norm,norm_sub_sq_real]; ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,diag,gram,hc]
  rw [other]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Frobenius Cauchy–Schwarz. No positivity assumption on the distance matrix. -/
theorem trace_bound (x : Fin m → E d) (c : ℝ) :
    (m:ℝ)^2 ≤ (d+1:ℝ) * ∑ i, ∑ j, (1 - c * dist (x i) (x j)^2)^2 := by
  let f : Option (Fin d) → E m
    | none => WithLp.toLp 2 (fun _ => 1)
    | some k => WithLp.toLp 2 (fun i => x i k)
  let V := Submodule.span ℝ (range f)
  have hd : finrank ℝ V ≤ d+1 := by
    have h := finrank_range_le_card (R := ℝ) f
    rw [Fintype.card_option,Fintype.card_fin] at h
    exact h
  have mem (k) : f k ∈ V := Submodule.subset_span (mem_range_self k)
  have hc (i) : ∑ j, proj V i j = 1 := by
    have h := reproduce V (mem none) i
    change ∑ j, proj V i j * 1 = 1 at h
    simpa using h
  have ht := trace_identity x (proj V) (sym V) hc
    (fun i k => reproduce V (mem (some k)) i) c
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun a => proj V a.1 a.2) (fun a => 1 - c * dist (x a.1) (x a.2)^2)
  simp only [Fintype.sum_prod_type,ht,mass] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd : (finrank ℝ V : ℝ) ≤ d+1)
    (by positivity))

def eps (D : ℝ) := (D^2-1)/(D^2+1)

theorem entry {D t : ℝ} (lo : 1 ≤ t) (hi : t ≤ D) :
    (1 - 2/(1+D^2)*t^2)^2 ≤ eps D ^ 2 := by
  have hp : 0 < 1+D^2 := by positivity
  have hu : 1 - 2/(1+D^2)*t^2 ≤ eps D := by
    unfold eps
    rw [add_comm (D^2) 1]
    field_simp
    nlinarith
  have hl : -(eps D) ≤ 1 - 2/(1+D^2)*t^2 := by
    unfold eps
    rw [add_comm (D^2) 1]
    field_simp
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

theorem distance_matrix (x : Fin m → E d) {D : ℝ}
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ D)
    (small : (d+1:ℝ)*eps D^2 < 1) :
    (m:ℝ) ≤ d+1 + (d:ℝ)*(d+1)*eps D^2/(1-(d+1:ℝ)*eps D^2) := by
  have hp := sub_pos.mpr small
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero]
    positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have row (i) : ∑ j, (1-2/(1+D^2)*dist (x i) (x j)^2)^2 ≤ 1+((m:ℝ)-1)*eps D^2 := by
    calc
      _ ≤ ∑ j, ((if i=j then 1-eps D^2 else 0) + eps D^2) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i=j
        · subst j; simp
        · simpa [h] using entry (sep i j h).1 (sep i j h).2
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have h := (trace_bound x (2/(1+D^2))).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => row i)) (by positivity))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have ha : (m:ℝ) ≤ (d+1:ℝ)*(1+((m:ℝ)-1)*eps D^2) := by
    apply le_of_mul_le_mul_left _ hm'
    linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith
end Density.MatrixBound
