module
public import Density.Excess
@[expose] public section
noncomputable section
open Module Real Set
open scoped Classical
namespace Density.Design
set_option maxHeartbeats 1500000
variable {I K : Type} [Fintype I] [Fintype K] {t d : ℕ}

def coef (a b : Fin t) : ℝ :=
  (√((t:ℝ)/(t-1))-1)*(if a=b then 1 else 0) - √((t:ℝ)/(t-1))/t
theorem coeff_sum (ht : 2 ≤ t) (a : Fin t) : ∑ b, coef a b = -1 := by
  have p : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  simp only [coef,Finset.sum_sub_distrib,← Finset.mul_sum,Fintype.sum_ite_eq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp; ring

theorem coeff_prod (ht : 2 ≤ t) (a b : Fin t) :
    coef a b + coef b a + ∑ j, coef a j*coef b j =
      if a=b then 0 else -1/((t:ℝ)-1) := by
  have p : 1 < (t:ℝ) := by exact_mod_cast ht
  have q := sub_pos.mpr p
  have sq := Real.sq_sqrt (show 0 ≤ (t:ℝ)/(t-1) by positivity)
  let z := √((t:ℝ)/(t-1))
  have e : (∑ j, coef a j*coef b j) = (z-1)*coef b a+z/t := by
    simp_rw [show ∀ j, coef a j*coef b j =
      (if a=j then (z-1)*coef b j else 0) - z/t*coef b j from fun j => by
        unfold coef z; split <;> ring]
    rw [Finset.sum_sub_distrib,Fintype.sum_ite_eq,← Finset.mul_sum,coeff_sum ht]; ring
  rw [e]
  change z^2 = (t:ℝ)/(t-1) at sq
  rw [eq_div_iff q.ne'] at sq
  change ((z-1)*(if a=b then 1 else 0)-z/t) + ((z-1)*(if b=a then 1 else 0)-z/t) +
    ((z-1)*((z-1)*(if b=a then 1 else 0)-z/t)+z/t) = _
  by_cases h : a=b
  · simp only [h,ite_true]
    field_simp
    linarith
  · simp only [h,Ne.symm h,ite_false]
    field_simp
    linarith

/-- Factor the grid Gram matrix explicitly and remove the common column space. -/
theorem blocks (ht : 2 ≤ t) (dim : Fintype.card I = d + Fintype.card K)
    (tag : I → Fin t) (w : I → K → ℝ) (c : Fin t → K → EuclideanSpace ℝ I)
    (coord : ∀ a k i, c a k i = if tag i=a then w i k else 0)
    (orth : ∀ a k b l, inner ℝ (c a k) (c b l) = if a=b then (if k=l then 1 else 0) else 0) :
    ∃ x : I → E d, ∀ i j, inner ℝ (x i) (x j) = (if i=j then 1 else 0) +
      (if tag i=tag j then 0 else -1/((t:ℝ)-1))*(∑ k, w i k*w j k) := by
  let e := fun i : I => EuclideanSpace.single i (1:ℝ)
  let y := fun i => e i + ∑ a, ∑ k, (coef (tag i) a*w i k) • c a k
  have ec (i a k) : inner ℝ (e i) (c a k) = if tag i=a then w i k else 0 := by
    simp [e,EuclideanSpace.inner_single_left,coord]
  have yc (i b l) : inner ℝ (y i) (c b l) =
      (if tag i=b then w i l else 0) + coef (tag i) b*w i l := by
    unfold y
    simp only [inner_add_left,ec,sum_inner,real_inner_smul_left,orth,mul_ite,mul_zero,mul_one]
    simp
  have ye (i j) : inner ℝ (y i) (e j) = (if i=j then 1 else 0) +
      coef (tag i) (tag j)*(∑ k, w i k*w j k) := by
    rw [real_inner_comm]
    unfold y
    simp only [inner_add_right,inner_sum,real_inner_smul_right,ec,mul_ite,mul_zero]
    simp [e,EuclideanSpace.inner_single_left,Finset.mul_sum,mul_assoc,eq_comm]
  let z := fun k => (√(t:ℝ))⁻¹ • ∑ a, c a k
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have on : Orthonormal ℝ z := by
    rw [orthonormal_iff_ite]
    intro k l
    unfold z
    rw [real_inner_smul_left,real_inner_smul_right]
    simp only [sum_inner,inner_sum,orth,Fintype.sum_ite_eq',Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    split
    · field_simp ; nlinarith [Real.sq_sqrt tp.le]
    · ring
  let V := Submodule.span ℝ (range z)
  have dim' : finrank ℝ Vᗮ = d := by
    have a := V.finrank_add_finrank_orthogonal
    have b : finrank ℝ V = Fintype.card K := finrank_span_eq_card on.linearIndependent
    rw [finrank_euclideanSpace,dim,b] at a
    omega
  have mem (i) : y i ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    change v ∈ Submodule.span ℝ (range z) at hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨k,rfl⟩ := h
      rw [real_inner_comm]
      unfold z
      simp only [real_inner_smul_right,inner_sum,yc,Finset.sum_add_distrib,Fintype.sum_ite_eq,
        ← Finset.sum_mul,coeff_sum ht]
      ring
    | zero => simp
    | add _ _ _ _ a b => rw [inner_add_left,a,b,add_zero]
    | smul _ _ _ h => rw [real_inner_smul_left,h,mul_zero]
  let L := ((stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr dim')).repr
  refine ⟨fun i => L ⟨y i,mem i⟩,fun i j => ?_⟩
  rw [L.inner_map_map]
  change inner ℝ (y i) (y j) = _
  conv_lhs => rhs; unfold y
  rw [inner_add_right,ye,← coeff_prod ht]
  simp only [inner_sum,real_inner_smul_right,yc]
  have aux (a) : (∑ k, coef (tag j) a*w j k*((if tag i=a then w i k else 0)+
      coef (tag i) a*w i k)) =
      (if tag i=a then coef (tag j) a*(∑ k, w i k*w j k) else 0) +
        coef (tag i) a*coef (tag j) a*(∑ k, w i k*w j k) := by
    split <;> rename_i h
    · simp only [h,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [zero_add,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [aux,Finset.sum_add_distrib,Fintype.sum_ite_eq,← Finset.sum_mul]
  ring
end Density.Design
