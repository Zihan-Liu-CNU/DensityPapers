module
public import Density.Excess
public import Density.Unique
@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Growth
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Center a unit-edge simplex. The squared distance from the centroid is
constant because all rows of the squared distance matrix have the same sum. -/
theorem centered_exact {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → E d)
    (sep : ∀ i j, i ≠ j → dist (v i) (v j) = 1) :
    ∃ c, ∀ i, 2*(Fintype.card ι:ℝ)*‖v i - c‖^2 = (Fintype.card ι:ℝ)-1 := by
  let n := Fintype.card ι
  have np : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos
  let c := (n:ℝ)⁻¹ • ∑ i, v i
  let w := fun i => v i - c
  have zero : ∑ i, w i = 0 := by
    simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ]
    change (∑ i, v i) - n • c = 0
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    unfold c
    rw [smul_smul,mul_inv_cancel₀ np.ne',one_smul,sub_self]
  let S := ∑ i, ‖w i‖^2
  have row (i) : (n:ℝ)-1 = n*‖w i‖^2+S := by
    have eq (j) : dist (w i) (w j)^2 = 1 - if i=j then (1:ℝ) else 0 := by
      by_cases e : i=j
      · simp [e]
      · simp [w,e,sep i j e]
    have a := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq j)
    simp only [dist_eq_norm,norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← inner_sum,zero,inner_zero_right,mul_zero,sub_zero,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one] at a
    simpa [n,S] using a.symm
  have tot := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => row i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,Finset.card_univ] at tot
  simp only [nsmul_eq_mul] at tot
  change (n:ℝ)*(n-1:ℝ) = n*S+n*S at tot
  have t : (n:ℝ)-1 = 2*S := mul_left_cancel₀ np.ne' (by linarith)
  refine ⟨c,fun i => ?_⟩
  change 2*(n:ℝ)*‖w i‖^2 = (n:ℝ)-1
  linarith [row i]

omit [NeZero d] in
theorem centered {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → E d)
    (sep : ∀ i j, i ≠ j → dist (v i) (v j) = 1) :
    ∃ c, ∀ i, ‖v i - c‖^2 < 1/2 := by
  obtain ⟨c,h⟩ := centered_exact v sep
  refine ⟨c,fun i => lt_of_mul_lt_mul_left ?_ (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))⟩
  linarith [h i]

theorem simplex : ∃ P : Finset (E d), P.card = d+1 ∧ (∀ x ∈ P, ‖x‖^2 < 1/2) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = 1) := by
  let v := fun i : Option (Fin d) => (Real.sqrt 2)⁻¹ • Simplex.point i
  have s (i j) (ne : i ≠ j) : dist (v i) (v j) = 1 := by
    unfold v
    rw [dist_smul₀,Simplex.sep ne,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]
  obtain ⟨c,h⟩ := centered v s
  let w := fun i => v i - c
  have eq (i j) (ne : i ≠ j) : dist (w i) (w j) = 1 := by unfold w; rw [dist_sub_right,s i j ne]
  have inj : Function.Injective w := by
    intro i j e
    by_contra ne
    have a := eq i j ne
    simp [e] at a
  refine ⟨Finset.univ.image w,by simp [Finset.card_image_of_injective _ inj],?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h i
  · intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact eq i j (fun e => ne (congrArg w e))

def core (P : Finset (E d)) := closedBall (0:E d) (1/2) ∩ ⋂ x ∈ P, closedBall x 1
def hull (P : Finset (E d)) := closure (convexHull ℝ (core P ∪ (P : Set (E d))))

omit [NeZero d] in
theorem hull_bound {S : Set (E d)} (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    ∀ x ∈ closure (convexHull ℝ S), ∀ y ∈ closure (convexHull ℝ S), dist x y ≤ 1 := by
  have ext (z : E d) (hz : ∀ x ∈ S, dist x z ≤ 1) :
      closure (convexHull ℝ S) ⊆ closedBall z 1 :=
    closure_minimal (convexHull_min (fun x hx => mem_closedBall.mpr (hz x hx))
      (convex_closedBall _ _)) isClosed_closedBall
  intro x hx y hy
  rw [dist_comm]
  exact mem_closedBall.mp (ext x (fun z hz => (dist_comm z x).le.trans
    (mem_closedBall.mp (ext z (fun t ht => h t ht z hz) hx))) hy)

/-- The convex body in Paper IV, Lemma 5.2. The closure also avoids a
separate appeal to compactness of the convex hull. -/
theorem construction (P : Finset (E d)) (hm : 2 ≤ P.card)
    (norm : ∀ x ∈ P, ‖x‖^2 < 1/2) (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = 1) :
    ∃ C : Shape d, C.carrier = hull P ∧ Convex ℝ C.carrier ∧
      (interior C.carrier).Nonempty ∧ diam C.carrier = 1 ∧ P.card ≤ C.K := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp hm
  have inc : core P ∪ (P : Set (E d)) ⊆ hull P :=
    (subset_convexHull ℝ _).trans subset_closure
  have sub : (P : Set (E d)) ⊆ hull P := subset_union_right.trans inc
  have bd : ∀ a ∈ hull P, ∀ b ∈ hull P, dist a b ≤ 1 := by
    apply hull_bound
    rintro a (ha|ha) b (hb|hb)
    · linarith [mem_closedBall.mp ha.1,mem_closedBall.mp hb.1,dist_triangle a 0 b,dist_comm b 0]
    · exact mem_closedBall.mp (mem_iInter₂.mp ha.2 b hb)
    · rw [dist_comm]; exact mem_closedBall.mp (mem_iInter₂.mp hb.2 a ha)
    · by_cases e : a=b
      · simp [e]
      exact (sep a ha b hb e).le
  have K : IsCompact (hull P) := (isCompact_closedBall x 1).of_isClosed_subset isClosed_closure
    (fun z hz => mem_closedBall.mpr (bd z hz x (sub hx)))
  have D : diam (hull P) = 1 := le_antisymm (diam_le_of_forall_dist_le zero_le_one bd)
    ((sep x hx y hy ne).ge.trans (dist_le_diam_of_mem K.isBounded (sub hx) (sub hy)))
  have ins : ball (0:E d) (1/4) ⊆ hull P := by
    intro z hz
    refine inc (Or.inl ⟨mem_closedBall.mpr (by linarith [mem_ball.mp hz]),mem_iInter₂.mpr ?_⟩)
    intro p hp
    apply mem_closedBall.mpr
    nlinarith [norm p hp,mem_ball.mp hz,dist_triangle z 0 p,dist_zero_left p]
  let C : Shape d := ⟨hull P,K,(show 0 < volume.real (ball (0:E d) (1/4)) by
    rw [ballVol _ (by norm_num)]; exact mul_pos (by positivity) (unitVol_pos _)).trans_le
      (measureReal_mono ins K.measure_ne_top),D.symm ▸ zero_lt_one⟩
  refine ⟨C,rfl,(convex_convexHull ℝ _).closure,⟨0,interior_maximal ins isOpen_ball
    (mem_ball_self (by norm_num))⟩,D,?_⟩
  obtain ⟨δ,hδ⟩ := closest_exists hm
  obtain ⟨q,hq⟩ := C.selected_exists true hm
  have hit : P.card ≤ C.family.n P q := by
    obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp
      (show 1 < (hits P (C.region q)).card from hq.1.1)
    obtain ⟨pa,ca⟩ := Finset.mem_filter.mp ha
    obtain ⟨pb,cb⟩ := Finset.mem_filter.mp hb
    have r := C.span_le q ca cb
    rw [sep a pa b pb diff,Shape.D,show diam C.carrier = 1 from D,mul_one] at r
    let j := asCopy (Witness.unit d)
    have full : C.family.n P j = P.card := congrArg Finset.card (Finset.filter_eq_self.mpr
      (fun z hz => show z ∈ C.region j from ⟨z,sub hz,by change (0:E d)+(1:ℝ) • z=z; simp⟩))
    have le := hq.1.2 j (hm.trans full.ge)
    change (C.family.n P j:ℝ)/1^d ≤ (C.family.n P q:ℝ)/q.r^d at le
    rw [full,one_pow,div_one,le_div_iff₀ (pow_pos q.pos _)] at le
    exact Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ r)).trans le)
  exact hit.trans (le_csSup (C.bounded true) ⟨P,δ,q,hδ,hq,rfl⟩)

def decay := Real.sqrt (7/8)
theorem decay_pos : 0 < decay := by unfold decay; positivity
theorem decay_lt : decay < 1 := by unfold decay; exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)

omit [NeZero d] in
/-- A cut from the half-unit ball lies in a smaller ball centered at -p/4.
This eliminates cap integration in the growing-dimensional estimate. -/
theorem loss (P : Finset (E d)) (norm : ∀ x ∈ P, ‖x‖^2 < 1/2)
    (C : Shape d) (eq : C.carrier = hull P) :
    unitVol d / 2^d * (1-P.card*decay^d) ≤ volume.real C.carrier := by
  let cut := fun p : E d => ball ((-(1/4):ℝ) • p) (decay/2)
  have cover : ball (0:E d) (1/2) ⊆ C.carrier ∪ ⋃ p ∈ P, cut p := by
    intro z hz
    have a : ‖z‖ < 1/2 := by simpa [mem_ball] using hz
    by_cases h : ∀ p ∈ P, dist z p ≤ 1
    · left
      rw [eq]
      exact subset_closure (subset_convexHull ℝ _ (Or.inl
        ⟨ball_subset_closedBall hz,mem_iInter₂.mpr (fun p hp => mem_closedBall.mpr (h p hp))⟩))
    push Not at h
    obtain ⟨p,hp,far⟩ := h
    right
    refine mem_iUnion₂.mpr ⟨p,hp,mem_ball.mpr ?_⟩
    apply lt_of_pow_lt_pow_left₀ 2 (half_pos decay_pos).le
    rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_neg (by norm_num : (-(1/4):ℝ) < 0),div_pow,decay,Real.sq_sqrt (by norm_num)]
    rw [dist_eq_norm] at far
    have f := pow_lt_pow_left₀ far zero_le_one (by decide : 2 ≠ 0)
    rw [norm_sub_sq_real] at f
    nlinarith [norm p hp,norm_nonneg z]
  have fin : volume (C.carrier ∪ ⋃ p ∈ P, cut p) ≠ ⊤ := by
    have k := C.compact.union (P.finite_toSet.isCompact_biUnion (fun p _ =>
      isCompact_closedBall ((-(1/4):ℝ) • p) (decay/2)))
    exact measure_ne_top_of_subset (union_subset_union_right _ (iUnion₂_mono
      (fun _ _ => ball_subset_closedBall))) k.measure_ne_top
  have b := (measureReal_mono cover fin).trans (measureReal_union_le _ _)
  have l := measureReal_biUnion_finset_le (μ := volume) P cut
  simp only [cut,ballVol _ (half_pos decay_pos),Finset.sum_const,nsmul_eq_mul] at l
  rw [ballVol _ (by norm_num),one_div,inv_pow] at b
  rw [div_pow] at l
  unfold cut at b
  simp only [div_eq_mul_inv] at l b ⊢
  linarith

theorem convex_growth (d : ℕ) [NeZero d] :
    ∃ C : Shape d, Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧
      ∀ low, unitVol d / 2^d * (1-((d:ℝ)+1)*decay^d) * ((d:ℝ)+1)/2 ≤ sSup (C.volumes low) := by
  obtain ⟨P,hp,norm,sep⟩ := simplex (d := d)
  obtain ⟨C,eq,cv,int,D,le⟩ := construction P (by have := NeZero.pos d; omega) norm sep
  have l := loss P norm C eq
  rw [hp,Nat.cast_add,Nat.cast_one] at l
  have a : C.a = volume.real C.carrier := by rw [Shape.a,D,one_pow,div_one]
  refine ⟨C,cv,int,fun low => ?_⟩
  have b : ((d:ℝ)+1) ≤ C.K := by exact_mod_cast (hp.ge.trans le)
  have c := b.trans (Nat.cast_le.mpr C.constants.2.1)
  cases low
  · rw [C.volume_suprema.2]
    rw [← a] at l
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (by positivity) |>.trans
      (mul_le_mul_of_nonneg_left c C.a_pos.le)) two_pos.le
  · rw [C.volume_suprema.1]
    rw [← a] at l
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (by positivity) |>.trans
      (mul_le_mul_of_nonneg_left b C.a_pos.le)) two_pos.le

def V (d : ℕ) (low : Bool) := sSup (⋃ C : Shape d, C.volumes low)

theorem sandwich (d : ℕ) [NeZero d] (low : Bool) :
    unitVol d / 2^d * (1-((d:ℝ)+1)*decay^d) * ((d:ℝ)+1)/2 ≤ V d low ∧
    V d low ≤ unitVol d * (uniformL d:ℝ) / 2^(d+1) := by
  obtain ⟨C,_,_,lo⟩ := convex_growth d
  have ub : unitVol d * (uniformL d:ℝ) / 2^(d+1) ∈ upperBounds (⋃ B : Shape d, B.volumes low) := by
    rintro _ hv
    obtain ⟨B,h⟩ := mem_iUnion.mp hv
    exact B.global_upper h
  have ne : (C.volumes low).Nonempty := ⟨_,(C.two_input low).2⟩
  have sub := subset_iUnion (fun B : Shape d => B.volumes low) C
  exact ⟨(lo low).trans (csSup_le ne (fun _ hv => le_csSup ⟨_,ub⟩ (sub hv))),
    csSup_le (ne.mono sub) ub⟩

open Filter
open scoped Topology
theorem volume_of_linear (hl : Tendsto (fun d : ℕ => (uniformL d:ℝ)/d) atTop (𝓝 1)) :
    PaperV.VolumeAsymptotics := by
  intro low
  have t := (tendsto_self_mul_const_pow_of_lt_one decay_pos.le decay_lt).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one decay_pos.le decay_lt)
  have b : Tendsto (fun d : ℕ => (1-((d:ℝ)+1)*decay^d)*(1+1/(d:ℝ))) atTop (𝓝 1) := by
    simpa [add_mul] using ((tendsto_const_nhds (x := (1:ℝ))).sub t).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b hl
  · filter_upwards [eventually_gt_atTop 0] with d hd
    let _ : NeZero d := ⟨hd.ne'⟩
    have p := unitVol_pos d
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ (sandwich d low).1
    rw [pow_succ]; apply le_of_eq; field_simp
  · filter_upwards [eventually_gt_atTop 0] with d hd
    let _ : NeZero d := ⟨hd.ne'⟩
    have p := unitVol_pos d
    apply (div_le_iff₀ (by positivity)).mpr
    apply (sandwich d low).2.trans
    apply le_of_eq; field_simp

end Density.Growth
