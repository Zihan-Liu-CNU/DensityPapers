module
public import Density.Results

@[expose] public section
noncomputable section
open Metric Set
namespace Density.Shape
variable {d : ℕ} [NeZero d] (C : Shape d)

def diameters (low : Bool) : Set ℝ :=
  {v | ∃ P δ q, Closest P δ ∧ C.Selected low P q ∧ diam (C.region q)/δ = v}

theorem power_link (low : Bool) (x : ℝ) (hx : 0 ≤ x) :
    x ∈ C.diameters low ↔ C.a*x^d ∈ C.volumes low := by
  constructor
  · rintro ⟨P,δ,q,h,hq,rfl⟩
    exact ⟨P,δ,q,h,hq,by rw [C.W_eq,C.diam_region]⟩
  · rintro ⟨P,δ,q,h,hq,he⟩
    rw [C.W_eq] at he
    have e := mul_left_cancel₀ C.a_pos.ne' he
    have hp := div_pos (C.D_pos q) h.pos
    refine ⟨P,δ,q,h,hq,?_⟩
    rw [C.diam_region]
    exact le_antisymm (le_of_pow_le_pow_left₀ (NeZero.ne d) hx e.le)
      (le_of_pow_le_pow_left₀ (NeZero.ne d) hp.le e.ge)

theorem diameter_lub (low : Bool) :
    IsLUB (C.diameters low) (threshold d (sSup (C.counts low))) := by
  let n := sSup (C.counts low)
  let t := threshold d n
  have ht : 0 ≤ t := by unfold t threshold; positivity
  have eq : t^d = (n:ℝ)/2 := Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d)
  have hv : IsLUB (C.volumes low) (C.a*n/2) := by
    cases low
    · exact C.volume_theorem.2.1.isLUB
    · exact C.volume_theorem.1
  have pos {P δ q} (h : Closest P δ) (hq : C.Selected low P q) :
      0 < diam (C.region q)/δ := by rw [C.diam_region]; exact div_pos (C.D_pos q) h.pos
  constructor
  · rintro x ⟨P,δ,q,h,hq,rfl⟩
    have a := hv.1 ((C.power_link low _ (pos h hq).le).mp ⟨P,δ,q,h,hq,rfl⟩)
    change _ ≤ t
    apply le_of_pow_le_pow_left₀ (NeZero.ne d) ht
    rw [eq]
    exact le_of_mul_le_mul_left (by linarith) C.a_pos
  · intro b hb
    obtain ⟨P,δ,q,h,hq,_⟩ := (C.two_input low).2
    have bp := (pos h hq).trans_le (hb ⟨P,δ,q,h,hq,rfl⟩)
    have a : C.a*n/2 ≤ C.a*b^d := by
      apply hv.2
      rintro _ ⟨A,r,j,ha,hj,rfl⟩
      have le := hb (show diam (C.region j)/r ∈ C.diameters low from ⟨A,r,j,ha,hj,rfl⟩)
      rw [C.W_eq,← C.diam_region]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos ha hj).le le _) C.a_pos.le
    change t ≤ b
    apply le_of_pow_le_pow_left₀ (NeZero.ne d) bp.le
    rw [eq]
    exact le_of_mul_le_mul_left (by linarith) C.a_pos

theorem diameter_attainment :
    threshold d C.L ∈ C.diameters false ∧
    (threshold d C.K ∈ C.diameters true ↔ C.K = 2) := by
  have he (m : ℕ) : C.a*(threshold d m)^d = C.a*m/2 := by
    rw [threshold,Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d),mul_div_assoc]
  rw [C.power_link _ _ (by unfold threshold; positivity),
    C.power_link _ _ (by unfold threshold; positivity),he,he]
  exact ⟨C.volume_theorem.2.1.1,C.volume_theorem.2.2.1⟩
end Density.Shape
