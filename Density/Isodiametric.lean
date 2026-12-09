module

public import Density.Polarize
public import Density.Copies

@[expose] public section

/-! Euclidean isodiametry by polarization. For R > T/2 two small antipodal
balls fit inside B(0,R) but a set of diameter at most T cannot meet both.
Near-maximal overlap with B(0,R) therefore leaves arbitrarily little mass
in each member of a fixed finite cover of the outside annulus. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Polar
variable {d : ℕ} [NeZero d] {M T v R : ℝ}

private theorem hole {A : Set (E d)} (h : Good M T v A) (ht : 0 ≤ T) (hr : T/2 < R) :
    ∃ x : E d, ‖x‖ < R ∧ ∀ z ∈ ball x ((R-T/2)/4), z ∈ ball 0 R ∧ z ∉ A := by
  obtain ⟨u,hu⟩ := exists_norm_eq (E d) (show 0 ≤ (R+T/2)/2 by linarith)
  let e := (R-T/2)/4
  have far : T+2*e < dist u (-u) := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos two_pos,hu]
    unfold e
    linarith
  have vacant : ∃ x : E d, ‖x‖ = ‖u‖ ∧ ∀ z ∈ ball x e, z ∉ A := by
    by_cases ha : ∃ z ∈ ball u e, z ∈ A
    · obtain ⟨z,hz,hza⟩ := ha
      refine ⟨-u,norm_neg _,fun w hw hwa => ?_⟩
      linarith [mem_ball.mp hz,mem_ball.mp hw,h.span z hza w hwa,
        dist_triangle u z (-u),dist_triangle z w (-u),dist_comm u z]
    · exact ⟨u,rfl,fun z hz hza => ha ⟨z,hz,hza⟩⟩
  obtain ⟨x,hx,hv⟩ := vacant
  refine ⟨x,by linarith,fun z hz => ⟨mem_ball.mpr ?_,hv z hz⟩⟩
  have a := dist_triangle z x 0
  rw [dist_zero_right x] at a
  linarith [mem_ball.mp hz]

set_option maxHeartbeats 1000000 in
private theorem outside_small {A₀ : Set (E d)} (h₀ : Good M T v A₀)
    (ht : 0 ≤ T) (hr : T/2 < R) : v ≤ volume.real (ball (0 : E d) R) := by
  let O := ball (0 : E d) R
  let K := closedBall (0 : E d) M ∩ Oᶜ
  let e := (R-T/2)/4
  have pe : 0 < e := by unfold e; linarith
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover (fun y : ↥K => ball y.val e)
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self pe⟩)
  let values : Set ℝ := {a | ∃ A : Set (E d), Good M T v A ∧ volume.real (A ∩ O) = a}
  have ne : values.Nonempty := ⟨_,A₀,h₀,rfl⟩
  have bd : BddAbove values := by
    refine ⟨volume.real O,?_⟩
    rintro _ ⟨A,_,rfl⟩
    exact measureReal_mono inter_subset_right measure_ball_lt_top.ne
  by_contra! gt
  let η := (v-volume.real O)/(s.card+1:ℝ)
  have hp : 0 < η := div_pos (sub_pos.mpr gt) (by positivity)
  obtain ⟨_,⟨A,h,rfl⟩,near⟩ := exists_lt_of_lt_csSup ne
    (show sSup values-η < sSup values by linarith)
  obtain ⟨x,hx,hole'⟩ := hole h ht hr
  let H := fun y : ↥K => (A \ O) ∩ ball y.val e
  have mh (y) : MeasurableSet (H y) := (h.meas.diff measurableSet_ball).inter measurableSet_ball
  have small (y : ↥K) : volume.real (H y) ≤ η := by
    have hy : R ≤ ‖y.val‖ := by simpa [O,mem_ball] using y.property.2
    have hn : y.val ≠ x := fun he => (not_lt_of_ge hy) (he.symm ▸ hx)
    have target (z) (hz : z ∈ H y) : flip x y.val z ∈ O ∧ flip x y.val z ∉ A := by
      apply hole'
      have eq := flip_dist x y.val z y.val
      rw [flip_center] at eq
      exact mem_ball.mpr (eq.trans_lt (mem_ball.mp hz.2))
    obtain ⟨A',h',gain⟩ := improve h hn (mh y) inter_subset_left target
    have le := le_csSup bd (show volume.real (A' ∩ O) ∈ values from ⟨A',h',rfl⟩)
    change volume.real (A ∩ O) + volume.real (H y) ≤ volume.real (A' ∩ O) at gain
    linarith
  have sub : A \ O ⊆ ⋃ y ∈ s, H y := by
    intro z hz
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (cover (show z ∈ K from ⟨h.inside hz.1,hz.2⟩))
    exact mem_iUnion₂.mpr ⟨y,hy,hz,hm⟩
  have un : (⋃ y ∈ s, H y) ⊆ A := by
    intro z hz
    obtain ⟨_,_,hz⟩ := mem_iUnion₂.mp hz
    exact hz.1.1
  have le := (measureReal_mono sub (h.finite un)).trans
    ((measureReal_biUnion_finset_le s H).trans (Finset.sum_le_sum (fun y _ => small y)))
  rw [Finset.sum_const,nsmul_eq_mul] at le
  have incl : A ⊆ O ∪ (A \ O) := by
    intro z hz
    exact or_iff_not_imp_left.mpr (fun ho => ⟨hz,ho⟩)
  have fin : volume (O ∪ (A \ O)) ≠ ⊤ :=
    (measure_union_lt_top measure_ball_lt_top (h.finite sdiff_subset).lt_top).ne
  have a := (measureReal_mono incl fin).trans (measureReal_union_le _ _)
  have eq : η * (s.card+1:ℝ) = v - volume.real O := div_mul_cancel₀ _ (by positivity)
  change volume.real O < v at gt
  linarith [h.size]

/-- Isodiametric inequality for any measurable Euclidean set, including
disconnected sets. The limit at T/2 follows by continuity from above. -/
theorem isodiametric {A : Set (E d)} (hm : MeasurableSet A) (ht : 0 ≤ T)
    (hd : ∀ z ∈ A, ∀ w ∈ A, dist z w ≤ T) :
    volume.real A ≤ (T/2)^d * unitVol d := by
  rcases A.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,measureReal_empty]
    exact mul_nonneg (pow_nonneg (by linarith) _) (unitVol_pos d).le
  have ins : A ⊆ closedBall 0 (T+‖x‖) := by
    intro z hz
    apply mem_closedBall.mpr
    linarith [hd z hz x hx,dist_triangle z x 0,dist_zero_right x]
  have h : Good (T+‖x‖) T (volume.real A) A := ⟨hm,ins,rfl,hd⟩
  have mem : T/2 ∈ closure (Ioi (T/2)) := by simp [closure_Ioi]
  apply ContinuousWithinAt.closure_le (f := fun _ => volume.real A)
    (g := fun r => r^d * unitVol d) mem continuous_const.continuousWithinAt
    (by fun_prop)
  intro R hr
  have lt : T/2 < R := hr
  simpa only [ballVol _ (show 0 < R by linarith)] using outside_small h ht lt

theorem euclidean (d : ℕ) [NeZero d] : Shape.Isodiametry d := by
  intro S δ T _ ht hd
  exact isodiametric (MeasurableSet.biUnion (Finset.countable_toSet S)
    (fun _ _ => measurableSet_ball)) ht hd
end Density.Polar
