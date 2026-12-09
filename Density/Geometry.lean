module

public import Density.Bounds

@[expose] public section

noncomputable section
open Set Metric MeasureTheory Module
open scoped Classical
namespace Density
variable {d : ℕ}
abbrev Op (d : ℕ) := E d →L[ℝ] E d
def rotations (d : ℕ) : Set (Op d) :=
  {U | U.det = 1 ∧ ∀ x, ‖U x‖ = ‖x‖}
abbrev Rot (d : ℕ) := ↥(rotations d)

theorem compact_rotations (d : ℕ) : IsCompact (rotations d) := by
  apply (isCompact_closedBall (0 : Op d) 1).of_isClosed_subset
  · have eq : rotations d = {U : Op d | U.det = 1} ∩ ⋂ x : E d, {U : Op d | ‖U x‖ = ‖x‖} := by
      ext; simp [rotations]
    rw [eq]
    exact (isClosed_eq ContinuousLinearMap.continuous_det continuous_const).inter
      (isClosed_iInter fun x => isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const)
  · intro U h
    rw [mem_closedBall,dist_zero_right]
    exact U.opNorm_le_bound one_pos.le fun x => by rw [h.2,one_mul]

private theorem det_mirror {x : E d} (h : x ≠ 0) :
    LinearMap.det (ℝ ∙ x)ᗮ.reflection.toLinearEquiv.toLinearMap = -1 := by
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton h,pow_one]

/-- Two reflections allow an unordered pair to be aligned even in dimension one. -/
theorem align {v w : E d} (hw : w ≠ 0) (h : ‖v‖ = ‖w‖) :
    ∃ U : Rot d, U.val v = w ∨ U.val v = -w := by
  by_cases he : v = w
  · refine ⟨⟨ContinuousLinearMap.id ℝ (E d),?_,fun _ => rfl⟩,Or.inl he⟩
    exact LinearMap.det_id
  let A := (ℝ ∙ (v-w))ᗮ.reflection
  let B := (ℝ ∙ w)ᗮ.reflection
  let U := (A.trans B).toContinuousLinearEquiv.toContinuousLinearMap
  have det : U.det = 1 := by
    change LinearMap.det (B.toLinearEquiv.toLinearMap.comp A.toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp,det_mirror hw,det_mirror (sub_ne_zero.mpr he)]
    norm_num
  refine ⟨⟨U,det,(A.trans B).norm_map⟩,Or.inr ?_⟩
  change B (A v) = -w
  rw [show A v = w from Submodule.reflection_sub h]
  exact (Submodule.reflection_orthogonal_apply _ _).trans
    (congrArg Neg.neg (Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self w)))

structure Shape (d : ℕ) where
  carrier : Set (E d)
  compact : IsCompact carrier
  positive : 0 < volume.real carrier
  diam_pos : 0 < diam carrier

/-- The diameter condition in Shape follows from the other two in positive dimension. -/
def shapeOfCompact [NeZero d] (S : Set (E d)) (hc : IsCompact S) (hv : 0 < volume.real S) :
    Shape d := by
  refine ⟨S,hc,hv,?_⟩
  by_contra! h
  have hs : S.Subsingleton := fun _ hx _ hy =>
    dist_le_zero.mp ((dist_le_diam_of_mem hc.isBounded hx hy).trans h)
  simp [measureReal_def,hs.measure_zero] at hv

structure Copy (d : ℕ) where
  b : E d
  r : ℝ
  pos : 0 < r
  U : Rot d

def Copy.act (q : Copy d) (x : E d) := q.b + q.r • q.U.val x
def Shape.region (C : Shape d) (q : Copy d) := q.act '' C.carrier
def Shape.D (C : Shape d) (q : Copy d) := q.r * diam C.carrier
def Shape.a (C : Shape d) := volume.real C.carrier / diam C.carrier ^ d
def Shape.family (C : Shape d) : Family d (Copy d) where
  region := C.region
  cost q := q.r^d
  pos q := pow_pos q.pos _

theorem Copy.scales (q : Copy d) (x y : E d) :
    dist (q.act x) (q.act y) = q.r * dist x y := by
  rw [act,act,dist_add_left,dist_eq_norm,← smul_sub,← map_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos q.pos,q.U.property.2,dist_eq_norm]

namespace Shape
variable (C : Shape d)
set_option maxHeartbeats 700000 in
theorem endpoints : ∃ x ∈ C.carrier, ∃ y ∈ C.carrier, dist x y = diam C.carrier := by
  have ne : C.carrier.Nonempty := by
    by_contra! he
    have := C.diam_pos
    simp [he] at this
  obtain ⟨⟨x,y⟩,h,hm⟩ := (C.compact.prod C.compact).exists_isMaxOn (ne.prod ne)
    (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨x,h.1,y,h.2,le_antisymm (dist_le_diam_of_mem C.compact.isBounded h.1 h.2)
    (diam_le_of_forall_dist_le dist_nonneg (fun u hu v hv => @hm (u,v) ⟨hu,hv⟩))⟩

theorem D_pos (q : Copy d) : 0 < C.D q := mul_pos q.pos C.diam_pos
theorem span_le (q : Copy d) {x y} (hx : x ∈ C.region q) (hy : y ∈ C.region q) :
    dist x y ≤ C.D q := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [Copy.scales]
  exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem C.compact.isBounded hu hv) q.pos.le

theorem diam_region (q : Copy d) : diam (C.region q) = C.D q := by
  obtain ⟨u,hu,v,hv,he⟩ := C.endpoints
  have hc : IsCompact (C.region q) := C.compact.image (by unfold Copy.act; fun_prop)
  refine le_antisymm (diam_le_of_forall_dist_le (C.D_pos q).le (fun _ hx _ hy => C.span_le q hx hy)) ?_
  have h := dist_le_diam_of_mem hc.isBounded (mem_image_of_mem q.act hu) (mem_image_of_mem q.act hv)
  rwa [Copy.scales,he] at h

theorem cover_pair {x y : E d} (hne : x ≠ y) :
    ∃ q, x ∈ C.region q ∧ y ∈ C.region q ∧ C.D q = dist x y := by
  obtain ⟨u,hu,v,hv,he⟩ := C.endpoints
  let r := dist x y / diam C.carrier
  have hr := div_pos (dist_pos.mpr hne) C.diam_pos
  have eq : r * diam C.carrier = dist x y := div_mul_cancel₀ _ C.diam_pos.ne'
  have hn : ‖r • (u-v)‖ = ‖x-y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm,he,eq,dist_eq_norm]
  obtain ⟨U,h⟩ := align (sub_ne_zero.mpr hne) hn
  rw [map_smul,map_sub,smul_sub] at h
  rcases h with h|h
  · refine ⟨⟨x-r • U.val u,r,hr,U⟩,⟨u,hu,sub_add_cancel _ _⟩,⟨v,hv,?_⟩,eq⟩
    change x - r • U.val u + r • U.val v = y
    calc
      _ = x - (r • U.val u - r • U.val v) := by abel
      _ = _ := by rw [h,sub_sub_cancel]
  · refine ⟨⟨y-r • U.val u,r,hr,U⟩,⟨v,hv,?_⟩,⟨u,hu,sub_add_cancel _ _⟩,eq⟩
    change y - r • U.val u + r • U.val v = x
    rw [neg_sub] at h
    calc
      _ = y - (r • U.val u - r • U.val v) := by abel
      _ = _ := by rw [h,sub_sub_cancel]
open scoped Pointwise in
theorem volume_region (q : Copy d) :
    volume.real (C.region q) = q.r^d * volume.real C.carrier := by
  have eq : C.region q = (q.b + ·) '' (q.r • (q.U.val '' C.carrier)) := by
    change _ = (q.b + ·) '' ((q.r • ·) '' (q.U.val '' C.carrier))
    rw [image_image,image_image]
    rfl
  have hd : LinearMap.det q.U.val.toLinearMap = 1 := q.U.property.1
  rw [eq,measureReal_def,image_add_left,measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume q.pos.le,
      Measure.addHaar_image_continuousLinearMap,hd,abs_one,ENNReal.ofReal_one,one_mul,
      finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg q.pos.le _)]
  rfl
end Shape
end Density
