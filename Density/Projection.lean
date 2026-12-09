module
public import Density.Frame
@[expose] public section
noncomputable section
open Module Real Set
open scoped Classical
namespace Density.Frame
open MatrixBound
set_option maxHeartbeats 1000000
variable {m d : ℕ}
theorem projection (V : Submodule ℝ (E m)) (s : ℝ) (hs : 2 ≤ s) (hr : (finrank ℝ V:ℝ)=s^2-2) :
    (∑ i, proj V i i) = (finrank ℝ V:ℝ) ∧ (∀ i, 0 ≤ proj V i i) ∧
    f s * (∑ i, ∑ j, |proj V i j|) ≤ (m:ℝ)*finrank ℝ V := by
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
  have tr := mass V
  simp_rw [row] at tr
  let v : Fin m → E (finrank ℝ V) := fun i => WithLp.toLp 2 (fun k => (b k).val i)
  have he (i j) : inner ℝ (v i) (v j) = proj V i j := by
    simp [PiLp.inner_apply,proj,v,b,mul_comm]
  have eq (i) : ‖v i‖^2 = proj V i i := by rw [← he,real_inner_self_eq_norm_sq]
  refine ⟨tr,fun i => (eq i) ▸ sq_nonneg _,?_⟩
  simp_rw [← he]
  exact frame_bound v s hs hr (by simpa only [eq]) (by simp only [he,eq,row,implies_true])

theorem kill (V : Submodule ℝ (E m)) {x : E m} (hx : x ∈ V) (i : Fin m) :
    ∑ j, proj Vᗮ i j * x j = 0 := by
  unfold proj
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have h := (V.mem_orthogonal _).mp (stdOrthonormalBasis ℝ Vᗮ k).property x hx
  simp only [PiLp.inner_apply,Real.inner_apply] at h
  simp_rw [mul_assoc,← Finset.mul_sum]
  rw [show (∑ j, ((stdOrthonormalBasis ℝ Vᗮ k).val j)*x j) = 0 by simpa [mul_comm] using h,mul_zero]

theorem trace_zero (x : Fin m → E d) (p : Fin m → Fin m → ℝ)
    (hs : ∀ i j, p i j = p j i) (hc : ∀ i, ∑ j, p i j = 0)
    (hx : ∀ i k, ∑ j, p i j * x j k = 0) (c : ℝ) :
    ∑ i, ∑ j, p i j * (1 - c * dist (x i) (x j)^2) = 0 := by
  have gram (i) : ∑ j, p i j * inner ℝ (x i) (x j) = 0 := by
    simp_rw [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    have e := congrArg (fun a : ℝ => a * x i k) (hx i k)
    dsimp only at e
    rw [Finset.sum_mul,zero_mul] at e
    exact (Finset.sum_congr rfl (fun j _ => by ring)).trans e
  have diag (i) : ∑ j, p i j * ‖x i‖^2 = 0 := by rw [← Finset.sum_mul,hc,zero_mul]
  have other : ∑ i, ∑ j, p i j * ‖x j‖^2 = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    exact (Finset.sum_congr rfl (fun i _ => congrArg (· * ‖x j‖^2) (hs i j))).trans (diag j)
  have he (i j) : p i j * (1 - c * dist (x i) (x j)^2) =
      p i j - c * (p i j * ‖x i‖^2 - 2 * (p i j * inner ℝ (x i) (x j)) + p i j * ‖x j‖^2) := by
    rw [dist_eq_norm,norm_sub_sq_real]; ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,diag,gram,hc]
  rw [other]
  simp

/-- The finite Bukh–Cox bound, applied directly to a normalized distance interval. -/
theorem finite_bound (x : Fin m → E d) (hm : d+3 ≤ m) {D : ℝ} (hd : 1 ≤ D)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ D) :
    ∃ s : ℝ, 2 ≤ s ∧ (m:ℝ) ≤ d+s^2-1 ∧ f s ≤ m*log D := by
  let g : Option (Fin d) → E m
    | none => WithLp.toLp 2 (fun _ => 1)
    | some k => WithLp.toLp 2 (fun i => x i k)
  let V := Submodule.span ℝ (range g)
  have dim : finrank ℝ V ≤ d+1 := by
    have h := finrank_range_le_card (R := ℝ) g
    rw [Fintype.card_option,Fintype.card_fin] at h
    exact h
  let r : ℝ := finrank ℝ Vᗮ
  have rank := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at rank
  have rp : 2 ≤ r := by unfold r; exact_mod_cast (show 2 ≤ finrank ℝ Vᗮ by omega)
  have count : (m:ℝ) ≤ d+1+r := by unfold r; exact_mod_cast (show m ≤ d+1+finrank ℝ Vᗮ by omega)
  let s := √(r+2)
  have sq : s^2 = r+2 := Real.sq_sqrt (by linarith)
  have hs : 2 ≤ s := by nlinarith [show 0 ≤ s from sqrt_nonneg _]
  refine ⟨s,hs,by linarith,?_⟩
  let H := proj Vᗮ
  obtain ⟨tr,diag,bound⟩ := projection Vᗮ s hs (show r=s^2-2 by linarith)
  have mem (k) : g k ∈ V := Submodule.subset_span (mem_range_self k)
  have hc (i) : ∑ j, H i j = 0 := by
    have h := kill V (mem none) i
    change ∑ j, H i j * 1 = 0 at h
    simpa using h
  have symm (i j) : H i j=H j i := by unfold H proj; simp_rw [mul_comm]
  let T := fun i j => 1-2/(1+D^2)*dist (x i) (x j)^2
  have zero : ∑ i, ∑ j, H i j*T i j = 0 :=
    trace_zero x H symm hc (fun i k => kill V (mem (some k)) i) _
  have ep : 0 ≤ eps D := div_nonneg (by nlinarith) (by positivity)
  have pt (i j) :
      (if j=i then (1+eps D)*H i i else 0) ≤ H i j*T i j + eps D*|H i j| := by
    by_cases e : j=i
    · subst j
      rw [ite_eq_left rfl,abs_of_nonneg (diag i)]
      simp [T,add_mul,H]
    rw [ite_eq_right e]
    have h : T i j ^2 ≤ eps D ^2 := entry (sep i j (Ne.symm e)).1 (sep i j (Ne.symm e)).2
    have a : |T i j| ≤ eps D := by nlinarith [sq_abs (T i j)]
    have b := mul_le_mul_of_nonneg_right a (abs_nonneg (H i j))
    rw [← abs_mul] at b
    linarith [(abs_le.mp b).1]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pt i j))
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_add_distrib,zero,zero_add] at a
  simp_rw [← Finset.mul_sum] at a
  change (1+eps D)*(∑ i, H i i) ≤ eps D*(∑ i, ∑ j, |H i j|) at a
  change ∑ i, H i i = r at tr
  rw [tr] at a
  change f s*(∑ i, ∑ j, |H i j|) ≤ (m:ℝ)*r at bound
  have b : f s*(1+eps D) ≤ m*eps D := by
    apply le_of_mul_le_mul_right _ (show 0 < r by linarith)
    linarith [mul_le_mul_of_nonneg_left a (algebra hs).2.1.le,mul_le_mul_of_nonneg_left bound ep]
  have dp : 0 < D := by linarith
  have c := add_one_le_exp (-((2:ℕ)*log D))
  rw [exp_neg,exp_nat_mul,exp_log dp] at c
  push_cast at c
  have e : eps D ≤ log D*(1+eps D) := by
    unfold eps
    field_simp at c ⊢
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < 1+eps D by linarith)
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)]
end Density.Frame
