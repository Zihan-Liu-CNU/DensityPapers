module
public import Density.Isodiametric
@[expose] public section
noncomputable section
open Metric Set MeasureTheory Filter
open scoped Classical Topology
namespace Density.Equality
variable {d : ℕ} [NeZero d] {D : ℝ} {A : Set (E d)}

structure Full (D : ℝ) (A : Set (E d)) : Prop where
  pos : 0 < D
  meas : MeasurableSet A
  size : volume.real A = (D/2)^d * unitVol d
  bd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D

theorem Full.fill (h : Full D A) {B : Set (E d)} (cl : IsClosed B) (sub : A ⊆ B)
    {z : E d} {r : ℝ} (lt : r < D) (le : ∀ x ∈ A, dist z x ≤ r) : z ∈ B := by
  by_contra no
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp cl.isOpen_compl z no
  let t := min ε (min (D/2) (D-r))
  have pt : 0 < t := lt_min hε (lt_min (half_pos h.pos) (sub_pos.mpr lt))
  have a : t ≤ D/2 := (min_le_right ..).trans (min_le_left ..)
  have b : t ≤ D-r := (min_le_right ..).trans (min_le_right ..)
  have dis : Disjoint A (ball z t) := disjoint_left.mpr (fun _ hx hy =>
    hs (ball_subset_ball (min_le_left _ _) hy) (sub hx))
  have mix (x) (hx : x ∈ A) (y) (hy : y ∈ ball z t) : dist x y ≤ D := by
    linarith [dist_triangle y z x,dist_comm x y,mem_ball.mp hy,le x hx]
  have upper := Polar.isodiametric (h.meas.union measurableSet_ball) h.pos.le (by
    rintro x (hx|hx) y (hy|hy)
    · exact h.bd _ hx _ hy
    · exact mix _ hx _ hy
    · rw [dist_comm]; exact mix _ hy _ hx
    · linarith [dist_triangle x z y,dist_comm z y,mem_ball.mp hx,mem_ball.mp hy])
  have fin : volume A ≠ ⊤ := measure_ne_top_of_subset
    (show A ⊆ closedBall z r from fun x hx => mem_closedBall.mpr ((dist_comm x z).le.trans (le x hx)))
    (isCompact_closedBall _ _).measure_ne_top
  rw [measureReal_union dis measurableSet_ball fin measure_ball_lt_top.ne,h.size,ballVol z pt] at upper
  linarith [mul_pos (pow_pos pt d) (unitVol_pos d)]

theorem Full.mix (h : Full D A) {B : Set (E d)} (cl : IsClosed B) (sub : A ⊆ B)
    {x y} (hx : x ∈ A) (hy : y ∈ A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    a • x + b • y ∈ B := by
  rcases ha.eq_or_lt with h0|pa
  · rw [← h0,show b=1 by linarith,zero_smul,one_smul,zero_add]; exact sub hy
  rcases hb.eq_or_lt with h0|pb
  · rw [← h0,show a=1 by linarith,zero_smul,one_smul,add_zero]; exact sub hx
  by_cases eq : x=y
  · rw [eq,← add_smul,e,one_smul]; exact sub hy
  have pd := h.pos
  apply h.fill cl sub (r := Real.sqrt (D^2-a*b*dist x y^2))
  · exact (Real.sqrt_lt' pd).mpr (sub_lt_self _ (mul_pos (mul_pos pa pb) (sq_pos_of_pos (dist_pos.mpr eq))))
  intro z hz
  apply Real.le_sqrt_of_sq_le
  have f : a • x + b • y - z = a • (x-z) + b • (y-z) := by
    rw [smul_sub,smul_sub,show a • x - a • z + (b • y - b • z) =
      a • x + b • y - (a • z + b • z) by abel,← add_smul,e,one_smul]
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h.bd x hx z hz) 2) ha
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h.bd y hy z hz) 2) hb
  rw [dist_eq_norm] at v w
  rw [dist_eq_norm,f,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,real_inner_smul_left,real_inner_smul_right,dist_eq_norm,
    ← sub_sub_sub_cancel_right x y z,norm_sub_sq_real]
  nlinarith only [v,w,congrArg (fun t => t * (a*‖x-z‖^2+b*‖y-z‖^2+D^2)) e]

section
omit [NeZero d]
variable (u : E d) (c : ℝ)
def ht (z : E d) := inner ℝ u z
def base (z : E d) := z - ht u z • u
def refl (z : E d) := z + (2*(c-ht u z)) • u
theorem ch : Continuous (ht u) := continuous_const.inner continuous_id
theorem cb : Continuous (base u) := continuous_id.sub ((ch u).smul continuous_const)
theorem cr : Continuous (refl u c) := by unfold refl ht; fun_prop
variable {u c}
theorem rh (hu : ‖u‖ = 1) (z : E d) : ht u (refl u c z) = 2*c - ht u z := by
  rw [refl,ht,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,ht]
  ring
theorem rb (hu : ‖u‖ = 1) (z : E d) : base u (refl u c z) = base u z := by
  rw [base,rh hu,refl,base]
  module
theorem inv (hu : ‖u‖ = 1) : Function.Involutive (refl u c) := by
  intro z
  rw [refl,rh hu,refl]
  module
theorem delta (hu : ‖u‖ = 1) (x y : E d) :
    dist (refl u c x) y ^ 2 = dist x y ^ 2 + 4*(c-ht u x)*(c-ht u y) := by
  rw [refl,dist_eq_norm,dist_eq_norm,add_sub_right_comm,norm_add_sq_real,norm_smul,
    real_inner_smul_right,← real_inner_comm,inner_sub_right,Real.norm_eq_abs,mul_pow,sq_abs,hu]
  unfold ht
  ring
theorem iso (hu : ‖u‖ = 1) : Isometry (refl u c) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := delta (c := c) hu x (refl u c y)
  rw [rh hu,dist_comm x,delta hu y x,dist_comm y x] at h
  nlinarith [dist_nonneg (x := x) (y := y),dist_nonneg (x := refl u c x) (y := refl u c y)]
theorem vol (hu : ‖u‖ = 1) {S : Set (E d)} (ms : MeasurableSet S) :
    volume (refl u c '' S) = volume S := by
  let U := (ℝ ∙ u)ᗮ.reflection
  have e : refl u c = fun z => (2*c) • u + U z := by
    funext z
    unfold refl ht U
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,hu]
    norm_num
    module
  rw [image_eq_preimage_of_inverse (inv hu) (inv hu),e]
  exact (U.measurePreserving.measure_preimage
    (ms.preimage (measurable_const.add measurable_id)).nullMeasurableSet).trans (measure_preimage_add _ _ _)

end
variable {u : E d}
omit [NeZero d] in
/-- Fold unpaired points to the upper side. The new set has equal volume
and no greater diameter, so its convex combinations belong to the union. -/
theorem fold (h : Full D A) (K : IsCompact A) (hu : ‖u‖ = 1) (c : ℝ) :
    ∃ B : Set (E d), Full D B ∧ B ⊆ A ∪ (refl u c ⁻¹' A) ∧
      ∀ x ∈ A, ∃ y ∈ B, base u y = base u x ∧ ht u x ≤ ht u y ∧ 2*c-ht u x ≤ ht u y := by
  let f := refl u c
  let H := A ∩ ({x | ht u x < c} ∩ (f ⁻¹' A)ᶜ)
  let B := (A \ H) ∪ (f '' H)
  have mh : MeasurableSet H := h.meas.inter ((isOpen_lt (ch u) continuous_const).measurableSet.inter
    (h.meas.preimage (cr u c).measurable).compl)
  have mi : MeasurableSet (f '' H) := by
    rw [image_eq_preimage_of_inverse (inv hu) (inv hu)]
    exact mh.preimage (cr u c).measurable
  have m := vol (c := c) hu mh
  have fin : volume H ≠ ⊤ := measure_ne_top_of_subset inter_subset_left K.measure_ne_top
  have dis : Disjoint (A \ H) (f '' H) := disjoint_left.mpr (by
    rintro _ ha ⟨x,hx,rfl⟩; exact hx.2.2 ha.1)
  have mixed (x) (hx : x ∈ H) (y) (hy : y ∈ A \ H) : dist (f x) y ≤ D := by
    by_cases e : f y ∈ A
    · have a := (iso (c := c) hu).dist_eq x (f y)
      rw [show refl u c (f y) = y from inv hu y] at a
      exact a.le.trans (h.bd _ hx.1 _ e)
    · have le : c ≤ ht u y := le_of_not_gt (fun lt => hy.2 ⟨hy.1,lt,e⟩)
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) h.pos.le
      rw [show f = refl u c from rfl,delta hu]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2.1.le)) (sub_nonpos.mpr le))).trans
        (pow_le_pow_left₀ dist_nonneg (h.bd _ hx.1 _ hy.1) _)
  refine ⟨B,⟨h.pos,(h.meas.diff mh).union mi,?_,?_⟩,?_,?_⟩
  · unfold B
    rw [measureReal_union dis mi (measure_ne_top_of_subset sdiff_subset K.measure_ne_top)
        (show volume (f '' H) ≠ ⊤ from m.trans_ne fin),
      measureReal_sdiff inter_subset_left mh K.measure_ne_top,
      show volume.real (f '' H) = volume.real H from congrArg ENNReal.toReal m,sub_add_cancel,h.size]
  · rintro _ (hx|⟨x,hx,rfl⟩) _ (hy|⟨y,hy,rfl⟩)
    · exact h.bd _ hx.1 _ hy.1
    · rw [dist_comm]; exact mixed _ hy _ hx
    · exact mixed _ hx _ hy
    · exact ((iso hu).dist_eq x y).le.trans (h.bd _ hx.1 _ hy.1)
  · rintro _ (hx|⟨x,hx,rfl⟩)
    · exact Or.inl hx.1
    · exact Or.inr (show f (f x) ∈ A from by rw [show f (f x) = x from inv hu x]; exact hx.1)
  · intro x hx
    by_cases lt : ht u x < c
    · refine ⟨f x,?_,rb hu _,?_,(rh hu _).ge⟩
      · by_cases a : f x ∈ A
        · exact Or.inl ⟨a,fun b => by have t := b.2.1; change ht u (refl u c x) < c at t; rw [rh hu] at t; linarith⟩
        · exact Or.inr ⟨x,⟨hx,lt,a⟩,rfl⟩
      · change _ ≤ ht u (refl u c x); rw [rh hu]; linarith
    · exact ⟨x,Or.inl ⟨hx,fun b => lt b.2.1⟩,rfl,le_rfl,by linarith⟩

structure Ends (A : Set (E d)) (u x lo hi : E d) : Prop where
  left : lo ∈ A
  right : hi ∈ A
  l : base u lo = base u x
  r : base u hi = base u x
  bounds : ∀ z ∈ A, base u z = base u x → ht u lo ≤ ht u z ∧ ht u z ≤ ht u hi

omit [NeZero d] in
theorem ends (K : IsCompact A) (u : E d) :
    ∃ a b : E d → E d, ∀ x ∈ A, Ends A u x (a x) (b x) := by
  have ex (x : E d) : ∃ l r, x ∈ A → Ends A u x l r := by
    by_cases hx : x ∈ A
    · let S := A ∩ {z | base u z = base u x}
      have k : IsCompact S := K.inter_right (isClosed_eq (cb u) continuous_const)
      have ne : S.Nonempty := ⟨x,hx,rfl⟩
      obtain ⟨l,hl,ml⟩ := k.exists_isMinOn ne (ch u).continuousOn
      obtain ⟨r,hr,mr⟩ := k.exists_isMaxOn ne (ch u).continuousOn
      exact ⟨l,r,fun _ => ⟨hl.1,hr.1,hl.2,hr.2,fun _ hz e => ⟨ml ⟨hz,e⟩,mr ⟨hz,e⟩⟩⟩⟩
    · exact ⟨x,x,fun e => (hx e).elim⟩
  choose a b ha using ex
  exact ⟨a,b,ha⟩

omit [NeZero d] in
theorem base_mix (u x y : E d) (a b : ℝ) :
    base u (a • x + b • y) = a • base u x + b • base u y := by
  unfold base ht
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  module

/-- Folding at the middle height of the middle chord gives a mixed
inequality for the two neighboring chords. -/
theorem step (h : Full D A) (K : IsCompact A) (hu : ‖u‖ = 1)
    {a b : E d → E d} (ends' : ∀ x ∈ A, Ends A u x (a x) (b x))
    {x y z} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (eq : (1/2:ℝ) • x + (1/2:ℝ) • z = y) :
    ht u (b x) + ht u (a y) ≤ ht u (b y) + ht u (a z) := by
  let c := (ht u (a y)+ht u (b y))/2
  obtain ⟨B,g,sub,lift⟩ := fold h K hu c
  obtain ⟨v,hv,ev,lv,_⟩ := lift _ (ends' x hx).right
  obtain ⟨w,hw,ew,_,lw⟩ := lift _ (ends' z hz).left
  let t := (1/2:ℝ) • v + (1/2:ℝ) • w
  have mem : t ∈ A ∪ (refl u c ⁻¹' A) :=
    g.mix (K.isClosed.union (K.isClosed.preimage (cr u c))) sub hv hw
      (by norm_num) (by norm_num) (by norm_num)
  have e : base u t = base u y := by
    unfold t
    rw [base_mix,ev,ew,(ends' x hx).r,(ends' z hz).l,← base_mix,eq]
  have le : ht u t ≤ ht u (b y) := by
    rcases mem with m|m
    · exact ((ends' y hy).bounds t m e).2
    · have v := ((ends' y hy).bounds (refl u c t) m ((rb hu _).trans e)).1
      rw [rh hu] at v
      unfold c at v
      linarith
  have he : ht u t = (ht u v + ht u w)/2 := by
    unfold t ht
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    ring
  unfold c at lw
  linarith

/-- Summing over equal subdivisions, only the two end intervals survive.
Compactness suffices at the endpoints, even for tangent chords. -/
theorem aligned (h : Full D A) (K : IsCompact A) (hu : ‖u‖ = 1)
    {a b : E d → E d} (e : ∀ x ∈ A, Ends A u x (a x) (b x))
    {x y} (hx : x ∈ A) (hy : y ∈ A) :
    ht u (b x) + ht u (a x) ≤ ht u (b y) + ht u (a y) := by
  let L := (A ×ˢ A) ∩ {p | ht u (b x) + ht u p.1 ≤ ht u p.2 + ht u (a y)}
  let F : E d × E d → E d × E d := fun p => (base u p.1,base u p.2)
  have kc : IsCompact L := (K.prod K).inter_right (isClosed_le
    (continuous_const.add ((ch u).comp continuous_fst)) (((ch u).comp continuous_snd).add continuous_const))
  have closed := (kc.image (show Continuous F from
    ((cb u).comp continuous_fst).prodMk ((cb u).comp continuous_snd))).isClosed
  let v (n : ℕ) := (1/((n:ℝ)+1)) • (y-x)
  have approx (n : ℕ) : (base u (x+v n),base u (y-v n)) ∈ F '' L := by
    let p := fun i : ℕ => x + (i:ℝ) • v n
    have mem (i : ℕ) (hi : i ≤ n+1) : p i ∈ A := by
      let t := (i:ℝ)/((n:ℝ)+1)
      have l : 0 ≤ t := by unfold t; positivity
      have r : t ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
      have eq : p i = (1-t) • x + t • y := by
        unfold p v t
        simp only [div_eq_mul_inv]
        module
      rw [eq]
      exact h.mix K.isClosed Subset.rfl hx hy (by linarith) l (by ring)
    have s (k : ℕ) (hk : k ≤ n) :
        ht u (b (p 0)) + ht u (a (p 1)) ≤ ht u (b (p k)) + ht u (a (p (k+1))) := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        apply (ih (by omega)).trans
        apply step h K hu e (mem k (by omega)) (mem (k+1) (by omega)) (mem (k+2) (by omega))
        unfold p
        push_cast
        module
    have last : p (n+1) = y := by
      unfold p v
      rw [Nat.cast_add,Nat.cast_one,smul_smul,mul_one_div_cancel (by positivity : (n:ℝ)+1 ≠ 0),one_smul]
      abel
    have pen : p n = y-v n := by
      rw [← last]
      unfold p
      push_cast
      module
    have le := s n le_rfl
    rw [last,show p 0 = x by simp [p]] at le
    refine ⟨(a (p 1),b (p n)),⟨⟨(e _ (mem 1 (by omega))).left,(e _ (mem n (by omega))).right⟩,le⟩,?_⟩
    exact Prod.ext ((e _ (mem 1 (by omega))).l.trans (by simp [p]))
      ((e _ (mem n (by omega))).r.trans (congrArg _ pen))
  have tv : Tendsto v atTop (𝓝 0) := by
    simpa [v] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := y-x))
  have tx : Tendsto (fun n => x+v n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add tv
  have ty : Tendsto (fun n => y-v n) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub tv
  obtain ⟨⟨z,w⟩,⟨⟨hz,hw⟩,le⟩,eq⟩ := closed.mem_of_tendsto
    (((cb u).continuousAt.tendsto.comp tx).prodMk_nhds ((cb u).continuousAt.tendsto.comp ty))
    (Eventually.of_forall approx)
  have l := ((e x hx).bounds z hz (congrArg Prod.fst eq)).1
  have r := ((e y hy).bounds w hw (congrArg Prod.snd eq)).2
  exact (add_le_add le_rfl l).trans (le.trans (add_le_add r le_rfl))

theorem symmetry (h : Full D A) (K : IsCompact A) (ne : A.Nonempty) (hu : ‖u‖ = 1) :
    ∃ c, ∀ x ∈ A, refl u c x ∈ A := by
  obtain ⟨a,b,e⟩ := ends K u
  obtain ⟨p,hp⟩ := ne
  let c := (ht u (b p)+ht u (a p))/2
  refine ⟨c,fun x hx => ?_⟩
  have eq : 2*c = ht u (b x)+ht u (a x) := by
    unfold c
    linarith [aligned h K hu e hp hx,aligned h K hu e hx hp]
  obtain ⟨ha,hb,ea,eb,le⟩ := e x hx
  obtain ⟨l,r⟩ := le x hx rfl
  obtain ⟨s,t,hs,ht',sum,he⟩ :
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t=1 ∧ s*ht u (a x)+t*ht u (b x)=2*c-ht u x := by
    rcases (l.trans r).eq_or_lt with z|z
    · exact ⟨1,0,le_rfl.trans zero_le_one,le_rfl,by ring,by linarith⟩
    let w := ht u (b x)-ht u (a x)
    have pw : 0 < w := sub_pos.mpr z
    refine ⟨(ht u x-ht u (a x))/w,(ht u (b x)-ht u x)/w,
      div_nonneg (by linarith) pw.le,div_nonneg (by linarith) pw.le,?_,?_⟩
    · rw [← add_div,div_eq_one_iff_eq pw.ne']; unfold w; ring
    · rw [eq,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff pw.ne']
      unfold w; ring
  have same : s • a x + t • b x = refl u c x := by
    have f : base u (s • a x + t • b x) = base u (refl u c x) := by
      rw [rb hu,base_mix,ea,eb,← add_smul,sum,one_smul]
    have g : ht u (s • a x + t • b x) = ht u (refl u c x) := by
      rw [rh hu,← he]
      unfold ht
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rw [base,base,g] at f
    exact sub_left_inj.mp f
  rw [← same]
  exact h.mix K.isClosed Subset.rfl ha hb hs ht' sum

/-- A unique minimizer of the largest squared distance is fixed by
every reflection carrying the extremizer into itself. -/
theorem center (h : Full D A) (K : IsCompact A) (ne : A.Nonempty) :
    ∃ p ∈ A, ∀ u, ‖u‖ = 1 → ∀ c, (∀ x ∈ A, refl u c x ∈ A) → ht u p = c := by
  let g := fun x y : E d => dist x y ^ 2
  let R := fun x => sSup (g x '' A)
  have cont : Continuous R := K.continuous_sSup (f := g) (by unfold g; change Continuous (fun z : E d × E d => dist z.1 z.2 ^ 2); fun_prop)
  have bound (x y) (hy : y ∈ A) : dist x y ^ 2 ≤ R x := by
    have cg : Continuous (g x) := by unfold g; fun_prop
    exact le_csSup (K.image cg).bddAbove (mem_image_of_mem _ hy)
  obtain ⟨p,hp,low⟩ := K.exists_isMinOn ne cont.continuousOn
  refine ⟨p,hp,fun u hu c map => ?_⟩
  let q := refl u c p
  let z := (1/2:ℝ) • p + (1/2:ℝ) • q
  have hz : z ∈ A := h.mix K.isClosed Subset.rfl hp (map p hp) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨w,hw,maxi⟩ := K.exists_isMaxOn ne (show Continuous (g z) by unfold g; fun_prop).continuousOn
  have up : R p ≤ dist z w ^ 2 :=
    (low hz).trans (csSup_le (ne.image _) (by rintro _ ⟨y,hy,rfl⟩; exact maxi hy))
  have b : dist q w ^ 2 ≤ R p := by
    have a := (iso (c := c) hu).dist_eq q w
    rw [show refl u c q = p from inv hu p] at a
    rw [← a]; exact bound p _ (map w hw)
  have t := parallelogram_law_with_norm ℝ (p-w) (q-w)
  have l := bound p w hw
  rw [show p-w+(q-w) = (2:ℝ) • (z-w) by unfold z; module,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos two_pos] at t
  rw [dist_eq_norm] at l b up
  have eq : p=q := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  have f := rh (c := c) hu p
  change ht u q = _ at f
  rw [← eq] at f
  linarith

/-- Equality in Euclidean isodiametry for arbitrary compact sets of
positive diameter. No regularity assumption on their boundary is needed. -/
theorem ball_of_full (h : Full D A) (K : IsCompact A) (ne : A.Nonempty) :
    ∃ p, A = closedBall p (D/2) := by
  obtain ⟨p,hp,fix⟩ := center h K ne
  have pd := h.pos
  have sub : A ⊆ closedBall p (D/2) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    by_cases e : x=p
    · rw [e,sub_self,norm_zero]; linarith
    let v := x-p
    have pv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [show u = ‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pv),inv_mul_cancel₀ pv.ne']
    obtain ⟨c,map⟩ := symmetry h K ne hu
    have t : ht u x - c = ‖v‖ := by
      rw [← fix u hu c map,ht,ht,← inner_sub_right]
      change inner ℝ (‖v‖⁻¹ • v) v = ‖v‖
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    have a := h.bd _ (map x hx) _ hx
    rw [refl,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs] at a
    change ‖v‖ ≤ _
    linarith [(abs_le.mp a).1]
  refine ⟨p,Subset.antisymm sub ?_⟩
  rw [← closure_ball p (half_pos pd).ne']
  apply closure_minimal _ K.isClosed
  intro z hz
  apply h.fill K.isClosed Subset.rfl (r := dist z p + D/2) (by linarith [mem_ball.mp hz])
  intro x hx
  linarith [dist_triangle z p x,dist_comm p x,mem_closedBall.mp (sub hx)]
end Density.Equality
