module
public import Density.Generic
@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Classical Topology
namespace Density.Config
variable {m d k : ℕ}
def points (x : X m d) := Finset.univ.image x
theorem card {x : X m d} (inj : Function.Injective x) : (points x).card = m := by
  simp [points,Finset.card_image_of_injective _ inj]
theorem mem (x : X m d) (i) : x i ∈ points x := Finset.mem_image_of_mem _ (Finset.mem_univ i)

def bad (x : X m d) (f : Fin k ↪ Fin m) : Set (X k d) :=
  {y | ∃ r : Icc (0:ℝ) 1, (m:ℝ)*r.val^d ≤ k ∧
    ∀ i j, dist (x (f i)) (x (f j)) = r.val * dist (y i) (y j)}

theorem closed_bad (x : X m d) (f : Fin k ↪ Fin m) : IsClosed (bad x f) := by
  let S : Set (X k d × Icc (0:ℝ) 1) :=
    {p | (m:ℝ)*p.2.val^d ≤ k} ∩ ⋂ i, ⋂ j,
      {p | dist (x (f i)) (x (f j)) = p.2.val * dist (p.1 i) (p.1 j)}
  have e : bad x f = Prod.fst '' S := by
    ext y
    simp [bad,S]
  rw [e]
  apply isClosedMap_fst_of_compactSpace
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq continuous_const (by fun_prop))

variable [NeZero d]
theorem avoid {x : X m d} (s : Strict (threshold d m) x) (gen : Generic x)
    (f : Fin k ↪ Fin m) (lo : 2 ≤ k) (hi : k < m) (g : Fin k → Fin m) :
    x ∘ g ∉ bad x f := by
  rintro ⟨r,le,eq⟩
  have hi' : (k:ℝ) < m := by exact_mod_cast hi
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have lt : r.val < 1 := by
    by_contra! ge
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := d) ge) mp.le]
  by_cases hk : 3 ≤ k
  · exact no_contraction s.inj gen hk f g r.property.1 lt eq
  have two : (k:ℝ) = 2 := by exact_mod_cast (show k=2 by omega)
  have bp : 0 ≤ threshold d m := by unfold threshold; positivity
  have a : r.val * threshold d m ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (NeZero.ne d) zero_le_one
    rw [mul_pow,threshold,Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d),one_pow]
    linarith
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have ne : f i ≠ f j := f.injective.ne (by simp [i,j])
  have b := s (g i) (g j) _ _ ne
  have p : 0 < dist (x (f i)) (x (f j)) := dist_pos.mpr (s.inj.ne ne)
  have e : dist (x (f i)) (x (f j)) = r.val * dist (x (g i)) (x (g j)) := eq i j
  have pr : 0 < r.val := pos_of_mul_pos_left (e ▸ p) dist_nonneg
  linarith [mul_lt_mul_of_pos_left b pr,mul_le_mul_of_nonneg_right a p.le]

def body (x : X m d) (ε : ℝ) := ⋃ i, closedBall (x i) ε
def thick (x : X m d) (hm : 3 ≤ m) (ε : ℝ) (hp : 0 < ε) : Shape d :=
  let K : IsCompact (body x ε) := isCompact_iUnion (fun _ => isCompact_closedBall _ _)
  shapeOfCompact _ K (by
    let i : Fin m := ⟨0,by omega⟩
    have sub : ball (x i) ε ⊆ body x ε := ball_subset_closedBall.trans (fun _ hx => mem_iUnion.mpr ⟨i,hx⟩)
    exact (show 0 < volume.real (ball (x i) ε) by
      rw [ballVol _ hp]; exact mul_pos (pow_pos hp _) (unitVol_pos _)).trans_le
      (measureReal_mono sub K.measure_ne_top))

/-- Uniform exclusion over all partial matchings. Compactness of the
scale interval makes the forbidden preimage configurations closed. -/
theorem robust {x : X m d} (s : Strict (threshold d m) x) (gen : Generic x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k : Fin m, 2 ≤ k.val → ∀ f : Fin k.val ↪ Fin m,
      ∀ y : X k.val d, (∀ i, y i ∈ body x ε) → y ∉ bad x f := by
  have local' : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k : Fin m, 2 ≤ k.val → ∀ f : Fin k.val ↪ Fin m,
      ∀ g : Fin k.val → Fin m, ∀ y : X k.val d,
        (∀ i, dist (y i) (x (g i)) ≤ ε) → y ∉ bad x f := by
    refine eventually_all.mpr fun k => eventually_imp_distrib_left.mpr fun lo =>
      eventually_all.mpr fun f => eventually_all.mpr fun g => ?_
    obtain ⟨t,pt,sub⟩ := Metric.isOpen_iff.mp (closed_bad x f).isOpen_compl _
      (avoid s gen f lo k.isLt g)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds pt)] with ε hp lt y hy
    exact sub (mem_ball.mpr (((dist_pi_le_iff (show 0 < ε from hp).le).mpr hy).trans_lt lt))
  filter_upwards [local'] with ε h k lo f y hy
  choose g hg using fun i => mem_iUnion.mp (hy i)
  exact h k lo f g y (fun i => mem_closedBall.mp (hg i))

theorem force (hm : 3 ≤ m) {x : X m d} (s : Strict (threshold d m) x) (gen : Generic x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ hp : 0 < ε, ∀ q, (thick x hm ε hp).family.Best (points x) q →
      hits (points x) ((thick x hm ε hp).region q) = points x := by
  filter_upwards [robust s gen] with ε h hp q best
  let C := thick x hm ε hp
  let j := asCopy (Witness.unit d)
  have full : C.family.n (points x) j = m := by
    change ((points x).filter (· ∈ C.region j)).card = m
    rw [Finset.filter_eq_self.mpr,card s.inj]
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x i,mem_iUnion.mpr ⟨i,mem_closedBall_self hp.le⟩,by
      change (0:E d) + (1:ℝ) • x i = x i; simp⟩
  let S := hits (points x) (C.region q)
  have lo : 2 ≤ S.card := best.1
  have le := best.2 j (show 2 ≤ C.family.n (points x) j by rw [full]; omega)
  change (C.family.n (points x) j:ℝ)/1^d ≤ (S.card:ℝ)/q.r^d at le
  rw [full,one_pow,div_one,le_div_iff₀ (pow_pos q.pos _)] at le
  apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
  rw [card s.inj]
  by_contra! lt
  change S.card < m at lt
  have r : q.r ≤ 1 := by
    by_contra! gt
    have a : (S.card:ℝ) < m := by exact_mod_cast lt
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := d) gt.le) (Nat.cast_nonneg (α := ℝ) m)]
  let z := S.equivFin.symm
  have data (i) : ∃ a : Fin m, ∃ y ∈ body x ε, q.act y = x a ∧ x a = (z i).val := by
    obtain ⟨u,v⟩ := Finset.mem_filter.mp (z i).property
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp u
    obtain ⟨y,hy,eq⟩ := v
    exact ⟨a,y,hy,eq.trans e.symm,e⟩
  choose a y hy eq ea using data
  let f : Fin S.card ↪ Fin m := ⟨a,fun i j e => z.injective (Subtype.ext
    ((ea i).symm.trans ((congrArg x e).trans (ea j))))⟩
  apply h ⟨S.card,lt⟩ lo f y hy
  refine ⟨⟨q.r,q.pos.le,r⟩,le,fun i j => ?_⟩
  change dist (x (a i)) (x (a j)) = q.r * dist (y i) (y j)
  rw [← eq,← eq,q.scales]

/-- Paper V, Lemma 4 in distance-ratio form. The neighborhood can impose
arbitrary simultaneous perturbation tolerances on the ordered points. -/
theorem realization (hm : 3 ≤ m) {x : X m d} (s : Strict (threshold d m) x)
    {U : Set (X m d)} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, Strict (threshold d m) y ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ hp : 0 < ε, ∀ q, (thick y hm ε hp).family.Best (points y) q →
        hits (points y) ((thick y hm ε hp).region q) = points y := by
  obtain ⟨y,hy,t,g⟩ := generic_near s hu
  exact ⟨y,hy,t,force hm t g⟩

theorem realizes (hm : 3 ≤ m) {x : X m d} (s : Strict (threshold d m) x)
    {U : Set (X m d)} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, Function.Injective y ∧ ∃ C : Shape d,
      ∀ q, C.family.Best (points y) q → hits (points y) (C.region q) = points y := by
  obtain ⟨y,hy,t,h⟩ := realization hm s hu
  obtain ⟨ε,f,p⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨y,hy,t.inj,_,f p⟩
end Density.Config
