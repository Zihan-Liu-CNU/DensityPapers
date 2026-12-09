module

public import Density.Extrema
public import Density.DistanceMatrix

@[expose] public section

noncomputable section
open Set Metric
open scoped Classical
namespace Density
open MatrixBound
def threshold (d m : ℕ) := ((m:ℝ)/2)^((d:ℝ)⁻¹)
def uniformCounts (d : ℕ) (low : Bool) := ⋃ C : Shape d, C.counts low
def uniformL (d : ℕ) := sSup (uniformCounts d false)
def uniformK (d : ℕ) := sSup (uniformCounts d true)

namespace Shape
variable {d : ℕ} (C : Shape d) {P : Finset (E d)} {δ : ℝ} {q : Copy d}
theorem diameter_threshold (hd : 0 < d) (h : Closest P δ) (hq : C.family.Best P q) :
    C.D q / δ ≤ threshold d (C.family.n P q) := by
  apply le_of_pow_le_pow_left₀ hd.ne' (by unfold threshold; positivity)
  rw [threshold,Real.rpow_inv_natCast_pow (by positivity) hd.ne']
  linarith [C.lower h hq]

theorem strict_threshold (hd : 0 < d) (h : Closest P δ) (hq : C.Selected true P q)
    (hm : 2 < C.family.n P q) : C.D q / δ < threshold d (C.family.n P q) := by
  apply lt_of_le_of_ne (C.diameter_threshold hd h hq.1)
  intro he
  have ht : (C.family.n P q : ℝ) ≤ 2 * (C.D q / δ)^d := by
    rw [he,threshold,Real.rpow_inv_natCast_pow (by positivity) hd.ne']
    linarith
  obtain ⟨j,hj,hn⟩ := C.tie h hq.1 ht
  exact hm.not_ge ((hq.2 rfl j hj).trans hn.le)

theorem near (hd : 0 < d) (h : Closest P δ) (hq : C.family.Best P q)
    {x y} (hx : x ∈ hits P (C.region q)) (hy : y ∈ hits P (C.region q)) (hne : x ≠ y) :
    1 ≤ dist x y / δ ∧ dist x y / δ ≤ diam (C.region q) / δ ∧
    diam (C.region q) / δ ≤ threshold d (C.family.n P q) := by
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  rw [C.diam_region]
  exact ⟨(one_le_div h.pos).mpr (h.sep x hx y hy hne),
    div_le_div_of_nonneg_right (C.span_le q hx' hy') h.pos.le,C.diameter_threshold hd h hq⟩

theorem uniform_bound (hd : 0 < d) (iso : Isodiametry d) :
    BddAbove (uniformCounts d false) := by
  refine ⟨cap d,?_⟩
  intro m hm
  obtain ⟨B,P,δ,q,h,hq,rfl⟩ := mem_iUnion.mp hm
  exact (B.universal iso hd h hq.1).2

theorem uniform_near (hd : 0 < d) (hb : BddAbove (uniformCounts d false))
    (h : Closest P δ) (hq : C.family.Best P q) :
    diam (C.region q) / δ ≤ threshold d (uniformL d) := by
  have hm : C.family.n P q ∈ uniformCounts d false :=
    mem_iUnion.mpr ⟨C,P,δ,q,h,⟨hq,by simp⟩,rfl⟩
  rw [C.diam_region]
  exact (C.diameter_threshold hd h hq).trans (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_csSup hb hm)) two_pos.le) (by positivity))

theorem normalized_config (hd : 0 < d) (h : Closest P δ) (hq : C.family.Best P q) :
    ∃ x : Fin (C.family.n P q) → E d, ∀ i j, i ≠ j →
      1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ threshold d (C.family.n P q) := by
  let S := hits P (C.region q)
  let e : Fin (C.family.n P q) ≃ ↥S := S.equivFin.symm
  refine ⟨fun i => δ⁻¹ • (e i).val,fun i j hij => ?_⟩
  have ne : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he))
  obtain ⟨a,b,c⟩ := C.near hd h hq (e i).property (e j).property ne
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),inv_mul_eq_div]
  exact ⟨a,b.trans c⟩

/-- Apply Lemma 9 directly to every maximizing similarity copy. -/
theorem finite_second_order (hd : 0 < d) (h : Closest P δ) (hq : C.family.Best P q)
    (small : (d+1:ℝ)*eps (threshold d (C.family.n P q))^2 < 1) :
    (C.family.n P q : ℝ) ≤ d+1 + (d:ℝ)*(d+1)*eps (threshold d (C.family.n P q))^2 /
      (1-(d+1:ℝ)*eps (threshold d (C.family.n P q))^2) := by
  obtain ⟨x,hx⟩ := C.normalized_config hd h hq
  exact distance_matrix x hx small
end Shape
end Density
