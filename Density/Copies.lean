module

public import Density.Geometry

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Shape
variable {d : ℕ} (C : Shape d) {P : Finset (E d)} {δ : ℝ}

private abbrev Params (C : Shape d) (S : Finset (E d)) :=
  ℝ × Rot d × (↥S → ↥C.carrier)

private def offset {S : Finset (E d)} (p : C.Params S) (x : ↥S) : E d :=
  x.val - p.1 • p.2.1.val (p.2.2 x).val

private theorem cont_offset {S : Finset (E d)} (x : ↥S) :
    Continuous (fun p : C.Params S => C.offset p x) := by
  unfold offset
  fun_prop

/- Anchor the translation at one input point. The remaining parameters
live in a compact product, including a preimage in C for each covered point. -/
set_option maxHeartbeats 900000 in
theorem min_scale (S : Finset (E d)) (hs : 2 ≤ S.card)
    (hf : ∃ q, ↑S ⊆ C.region q) :
    ∃ q, ↑S ⊆ C.region q ∧ ∀ j, ↑S ⊆ C.region j → q.r ≤ j.r := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hs
  let a : ↥S := ⟨x,hx⟩
  let : CompactSpace (Rot d) := isCompact_iff_compactSpace.mp (compact_rotations d)
  let : CompactSpace ↥C.carrier := isCompact_iff_compactSpace.mp C.compact
  let A : Set (C.Params S) := (Icc 0 b.r ×ˢ univ) ∩
    ⋂ z : ↥S, {p | C.offset p z = C.offset p a}
  have hc : IsCompact A := (isCompact_Icc.prod isCompact_univ).inter_right
    (isClosed_iInter fun z => isClosed_eq (C.cont_offset z) (C.cont_offset a))
  have liftQ (t : Copy d) (ht : ↑S ⊆ C.region t) (hr : t.r ≤ b.r) :
      ∃ p ∈ A, p.1 = t.r := by
    have hw (z : ↥S) : ∃ u : ↥C.carrier, t.act u.val = z.val := by
      obtain ⟨u,hu,he⟩ := ht z.property
      exact ⟨⟨u,hu⟩,he⟩
    choose f h using hw
    let p : C.Params S := (t.r,t.U,f)
    have he (z : ↥S) : C.offset p z = t.b := by
      change z.val - t.r • t.U.val (f z).val = t.b
      rw [← h z,Copy.act,add_sub_cancel_right]
    exact ⟨p,⟨⟨⟨t.pos.le,hr⟩,mem_univ _⟩,mem_iInter.mpr fun z => (he z).trans (he a).symm⟩,rfl⟩
  obtain ⟨w,hw,_⟩ := liftQ b hb le_rfl
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ⟨w,hw⟩ continuous_fst.continuousOn
  have he (z : ↥S) : C.offset p a + p.1 • p.2.1.val (p.2.2 z).val = z.val := by
    have hh : C.offset p z = C.offset p a := mem_iInter.mp hp.2 z
    rw [← hh,offset,sub_add_cancel]
  have hr : 0 < p.1 := by
    apply lt_of_le_of_ne hp.1.1.1
    intro hz
    have ex := he a
    have ey := he ⟨y,hy⟩
    rw [← hz,zero_smul,add_zero] at ex ey
    exact hne (ex.symm.trans ey)
  refine ⟨⟨C.offset p a,p.1,hr,p.2.1⟩,fun z hz =>
    ⟨_,(p.2.2 ⟨z,hz⟩).property,he ⟨z,hz⟩⟩,fun j hj => ?_⟩
  rcases le_total j.r b.r with h|h
  · obtain ⟨t,ht,eq⟩ := liftQ j hj h
    exact eq ▸ (show p.1 ≤ t.1 from hm ht)
  · exact hp.1.1.2.trans h

theorem pair (h : Closest P δ) : ∃ q, 2 ≤ C.family.n P q ∧ C.D q = δ := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := h.attained
  obtain ⟨q,h1,h2,h3⟩ := C.cover_pair hne
  exact ⟨q,two_hits hx hy hne h1 h2,h3.trans he⟩

theorem exists_best (hp : 2 ≤ P.card) : ∃ q, C.family.Best P q := by
  obtain ⟨_,h⟩ := closest_exists hp
  obtain ⟨q,hq,_⟩ := C.pair h
  apply Family.exists_best _ _ ⟨q,hq⟩
  intro S hs hf
  obtain ⟨j,hj,hm⟩ := C.min_scale S hs hf
  exact ⟨j,hj,fun t ht => pow_le_pow_left₀ j.pos.le (hm t ht) d⟩

theorem minimal (hd : 0 < d) {q j : Copy d} (hq : C.family.Best P q)
    (hj : hits P (C.region q) ⊆ hits P (C.region j)) : q.r ≤ j.r :=
  le_of_pow_le_pow_left₀ hd.ne' j.pos.le (Family.min_cost _ _ hq hj)

theorem feasible_span (h : Closest P δ) {q} (hq : 2 ≤ C.family.n P q) : δ ≤ C.D q := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < (hits P (C.region q)).card from hq)
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  exact (h.sep x hx y hy hne).trans (C.span_le q hx' hy')

theorem ratio (q j : Copy d) : C.family.cost q / C.family.cost j = (C.D q / C.D j)^d := by
  unfold D
  rw [mul_div_mul_right _ _ C.diam_pos.ne',div_pow]
  rfl

theorem lower (h : Closest P δ) {q} (hq : C.family.Best P q) :
    2 * (C.D q / δ)^d ≤ (C.family.n P q : ℝ) := by
  obtain ⟨j,hj,he⟩ := C.pair h
  have a := benchmark hq hj
  rwa [C.ratio,he] at a

theorem tie (h : Closest P δ) {q} (hq : C.family.Best P q)
    (he : (C.family.n P q : ℝ) ≤ 2 * (C.D q / δ)^d) :
    ∃ j, C.family.Best P j ∧ C.family.n P j = 2 := by
  obtain ⟨j,hj,hd⟩ := C.pair h
  exact ⟨j,benchmark_tie hq hj (by rwa [C.ratio,hd])⟩

/-- Euclidean isodiametry restricted to the bounded unions used in Paper III. -/
def Isodiametry (d : ℕ) : Prop :=
  ∀ (S : Finset (E d)) (δ T : ℝ), 0 < δ → 0 ≤ T →
    (∀ x ∈ thick S δ, ∀ y ∈ thick S δ, dist x y ≤ T) →
    volume.real (thick S δ) ≤ (T/2)^d * unitVol d

theorem universal (iso : Isodiametry d) (hd : 0 < d) (h : Closest P δ)
    {q} (hq : C.family.Best P q) :
    C.D q ≤ δ / (rootTwo d - 1) ∧ C.family.n P q ≤ cap d := by
  let S := hits P (C.region q)
  have hp := h.pos
  have hr := C.D_pos q
  have hv := iso S δ (C.D q + δ) hp (by linarith) (by
    intro x hx y hy
    obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.mp hx
    obtain ⟨v,hv,hyv⟩ := mem_iUnion₂.mp hy
    have a := C.span_le q (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    linarith [mem_ball.mp hxu,mem_ball.mp hyv,dist_triangle x u y,dist_triangle u v y,dist_comm v y])
  rw [thick_vol h (show S ⊆ P from Finset.filter_subset _ _),← mul_assoc] at hv
  have hi : (C.family.n P q : ℝ) ≤ (1 + C.D q/δ)^d := by
    rw [show 1+C.D q/δ = ((C.D q+δ)/2)/(δ/2) by field_simp; ring,div_pow]
    exact (le_div_iff₀ (by positivity : 0 < (δ/2)^d)).mpr (le_of_mul_le_mul_right hv (unitVol_pos d))
  obtain ⟨a,m⟩ := sandwich hd (by positivity) (C.lower h hq) hi
  refine ⟨?_,m⟩
  have ht : 1 < rootTwo d := Real.one_lt_rpow (by norm_num) (by positivity)
  rw [div_le_div_iff₀ hp (sub_pos.mpr ht)] at a
  exact (le_div_iff₀ (sub_pos.mpr ht)).mpr (by linarith)
end Density.Shape
