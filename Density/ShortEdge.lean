module
public import Density.CountLimits
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Real
open scoped Classical
namespace Density.PaperV
open Growth
variable {d : ℕ} [NeZero d]
set_option maxHeartbeats 1200000

omit [NeZero d] in
theorem body (P : Finset (E d)) (norm : ∀ x ∈ P, ‖x‖^2 ≤ 1/2)
    (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y ≤ 1)
    (edge : ∃ x ∈ P, ∃ y ∈ P, dist x y = 1) :
    ∃ C : Shape d, (P : Set (E d)) ⊆ C.carrier ∧ Convex ℝ C.carrier ∧
      (interior C.carrier).Nonempty ∧ diam C.carrier = 1 := by
  obtain ⟨x,hx,y,hy,eq⟩ := edge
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
      exact sep a ha b hb e
  have K : IsCompact (hull P) := (isCompact_closedBall x 1).of_isClosed_subset isClosed_closure
    (fun z hz => mem_closedBall.mpr (bd z hz x (sub hx)))
  have D : diam (hull P) = 1 := le_antisymm (diam_le_of_forall_dist_le zero_le_one bd)
    (eq.ge.trans (dist_le_diam_of_mem K.isBounded (sub hx) (sub hy)))
  have ins : ball (0:E d) (1/4) ⊆ hull P := by
    intro z hz
    refine inc (Or.inl ⟨mem_closedBall.mpr (by linarith [mem_ball.mp hz]),mem_iInter₂.mpr ?_⟩)
    intro p hp
    apply mem_closedBall.mpr
    nlinarith [norm p hp,mem_ball.mp hz,dist_triangle z 0 p,dist_zero_left p]
  let C : Shape d := ⟨hull P,K,(show 0 < volume.real (ball (0:E d) (1/4)) by
    rw [ballVol _ (by norm_num)]; exact mul_pos (by positivity) (unitVol_pos _)).trans_le
      (measureReal_mono ins K.measure_ne_top),D.symm ▸ zero_lt_one⟩
  exact ⟨C,sub,(convex_convexHull ℝ _).closure,⟨0,interior_maximal ins isOpen_ball
    (mem_ball_self (by norm_num))⟩,D⟩
/-- Shorten only the edge between the apex and the zeroth coordinate vertex. -/
theorem shortened {s : ℝ} (sp : 0 < s) (sl : s ≤ 1) :
    ∃ v : Option (Fin d) → E d, (∀ i, ‖v i‖^2 ≤ 1/2) ∧
      (∀ i j, i ≠ j → dist (v (some i)) (v (some j))=1) ∧
      ∀ i, dist (v (some i)) (v none) = if i=0 then s else 1 := by
  let b := 1-s^2
  have bp : 0 ≤ b := by unfold b; nlinarith
  have bl : b ≤ 1 := by unfold b; nlinarith
  let f := fun a : ℝ => (d:ℝ)*a^2+2*(b-1)*a+b^2-1
  have cf : Continuous f := by unfold f; fun_prop
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc' (show (-1:ℝ) ≤ 0 by norm_num) cf.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f (-1)) by unfold f; constructor <;> nlinarith)
  let y : E d := WithLp.toLp 2 (fun _ => a) + b • Witness.vertex (0,true)
  have norm : ‖y‖^2=1+2*a := by
    let z : E d := WithLp.toLp 2 (fun _ => a)
    have nz : ‖z‖^2=(d:ℝ)*a^2 := by rw [EuclideanSpace.norm_sq_eq]; simp [z,Real.norm_eq_abs]
    have g : inner ℝ z (Witness.vertex (0,true))=a := by
      rw [real_inner_comm]; simp [z,Witness.vertex,EuclideanSpace.inner_single_left]
    change ‖z+b • Witness.vertex (0,true)‖^2=_
    rw [norm_add_sq_real,nz,real_inner_smul_right,g,norm_smul,Real.norm_eq_abs,abs_of_nonneg bp,Witness.norm_vertex]
    unfold f at h; linarith
  let u : Option (Fin d) → E d := fun i => i.elim y (fun k => Witness.vertex (k,true))
  let v := fun i => (√2)⁻¹ • u i
  have scale (r : ℝ) : ((√2)⁻¹*r)^2=r^2/2 := by rw [mul_pow,inv_pow,Real.sq_sqrt (by norm_num)]; ring
  refine ⟨v,?_,?_,?_⟩
  · intro i
    rw [show v i = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),scale]
    cases i with
    | none => change ‖y‖^2/2 ≤ _; rw [norm]; linarith [ha.2]
    | some i => change ‖Witness.vertex (i,true)‖^2/2 ≤ _; rw [Witness.norm_vertex]; norm_num
  · intro i j ne
    have e := Simplex.sep (show some i ≠ some j by simp [ne])
    unfold v
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (congrArg ((√2)⁻¹ * ·) e).trans (inv_mul_cancel₀ (by positivity))
  · intro i
    have g : inner ℝ (Witness.vertex (i,true)) y = a+b*(if i=0 then 1 else 0) := by
      unfold y
      rw [inner_add_right,real_inner_smul_right,Witness.gram]
      simp [Witness.vertex,EuclideanSpace.inner_single_left]
    have e : dist (v (some i)) (v none)^2 = (if i=0 then s else 1)^2 := by
      unfold v
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by positivity),scale]
      change dist (Witness.vertex (i,true)) y ^2/2=_
      rw [dist_eq_norm,norm_sub_sq_real,Witness.norm_vertex,norm,g]
      unfold b; split <;> ring
    exact (sq_eq_sq₀ dist_nonneg (by split <;> positivity)).mp e

def convexExcess (d : ℕ) : Set ℝ :=
  {e | ∃ (C : Shape d) (P : Finset (E d)) (δ : ℝ) (q : Copy d) (x y : E d),
    Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧
    Closest P δ ∧ C.family.Best P q ∧ x ∈ hits P (C.region q) ∧
    y ∈ hits P (C.region q) ∧ x ≠ y ∧ dist x y / δ - 1 = e}
omit [NeZero d] in
theorem sub_excess : convexExcess d ⊆ excess d := by
  rintro _ ⟨C,P,δ,q,x,y,_,_,h⟩
  exact ⟨C,P,δ,q,x,y,h⟩

theorem convex_witness (hd : 2 ≤ d) :
    threshold d (d+1)-1 ∈ convexExcess d := by
  let B := threshold d (d+1)
  have dp : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have bp : 1 ≤ B := Real.one_le_rpow (by push_cast; linarith) (by positivity)
  have pos : 0 < B := by linarith
  let s := B⁻¹
  have sp : 0 < s := inv_pos.mpr pos
  have sl : s ≤ 1 := inv_le_one_of_one_le₀ bp
  have pow : ((d:ℝ)+1)*s^d = 2 := by
    unfold s B threshold
    rw [inv_pow,Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d)]
    push_cast; field_simp
  obtain ⟨v,n,unit,edge⟩ := shortened (d := d) sp sl
  have range (i j) (ne : i ≠ j) : s ≤ dist (v i) (v j) ∧ dist (v i) (v j) ≤ 1 ∧
      (dist (v i) (v j) < 1 → v i ∈ ({v none,v (some 0)} : Finset (E d))) := by
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some j => rw [dist_comm,edge]; split <;> simp_all
    | some i =>
      cases j with
      | none => rw [edge]; split <;> simp_all
      | some j =>
        rw [unit i j (by simpa using ne)]
        simp [sl]
  have inj : Function.Injective v := by
    intro i j eq; by_contra ne
    have h := (range i j ne).1
    rw [eq,dist_self] at h; linarith
  let P := Finset.univ.image v
  have mem (i) : v i ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have card : P.card=d+1 := by simp [P,Finset.card_image_of_injective _ inj]
  have pair (x) (hx : x ∈ P) (y) (hy : y ∈ P) (ne : x ≠ y) :
      s ≤ dist x y ∧ dist x y ≤ 1 ∧
      (dist x y < 1 → x ∈ ({v none,v (some 0)} : Finset (E d))) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact range i j (fun e => ne (congrArg v e))
  have h : Closest P s := ⟨sp,fun x hx y hy ne => (pair x hx y hy ne).1,
    _,mem (some 0),_,mem none,inj.ne (by simp),by simp [edge]⟩
  let j : Fin d := ⟨1,hd⟩
  have ne : (0:Fin d) ≠ j := by intro e; have := congrArg Fin.val e; simp [j] at this
  obtain ⟨C,sub,cv,int,D⟩ := body P (by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact n i)
    (fun x hx y hy e => (pair x hx y hy e).2.1)
    ⟨_,mem (some 0),_,mem (some j),unit _ _ ne⟩
  let q := asCopy (Witness.unit d)
  have full : hits P (C.region q) = P := Finset.filter_eq_self.mpr
    (fun z hz => ⟨z,sub hz,by change (0:E d)+(1:ℝ) • z=z; simp⟩)
  have count : C.family.n P q = d+1 := (congrArg Finset.card full).trans card
  refine ⟨C,P,s,q,_,_,cv,int,h,⟨by omega,?_⟩,full.symm ▸ mem (some 0),full.symm ▸ mem (some j),
    inj.ne (by simpa using ne),by rw [unit _ _ ne,one_div,show s⁻¹=B by simp [s]]⟩
  intro r hr
  change (C.family.n P r:ℝ)/r.r^d ≤ (C.family.n P q:ℝ)/1^d
  rw [count,one_pow,div_one,Nat.cast_add,Nat.cast_one,div_le_iff₀ (pow_pos r.pos _)]
  rcases le_or_gt 1 r.r with a|a
  · apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a))
    exact_mod_cast (show C.family.n P r ≤ d+1 from (Finset.card_filter_le _ _).trans_eq card)
  let S := hits P (C.region r)
  have small (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist x y ≤ r.r := by
    have e := C.span_le r (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    rwa [Shape.D,D,mul_one] at e
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (show 1 < S.card from hr)
  have l := (h.sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 diff).trans (small x hx y hy)
  have sub' : S ⊆ {v none,v (some 0)} := by
    intro z hz
    obtain ⟨w,hw,e⟩ : ∃ w ∈ S, z ≠ w := by
      by_cases e : z=x
      · exact ⟨y,hy,e.symm ▸ diff⟩
      exact ⟨x,hx,e⟩
    exact (pair z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1 e).2.2
      ((small z hz w hw).trans_lt a)
  have two : S.card ≤ 2 := (Finset.card_le_card sub').trans (by rw [Finset.card_pair (inj.ne (by simp))])
  apply le_trans (show (S.card:ℝ) ≤ 2 by exact_mod_cast two)
  exact pow.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le l d) (by positivity))
end Density.PaperV
