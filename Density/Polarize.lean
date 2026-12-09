module

public import Density.Mirror

@[expose] public section

noncomputable section
open Metric Set MeasureTheory
open scoped Classical
namespace Density.Polar
variable {d : ℕ} {M T v R : ℝ}

structure Good (M T v : ℝ) (A : Set (E d)) : Prop where
  meas : MeasurableSet A
  inside : A ⊆ closedBall 0 M
  size : volume.real A = v
  span : ∀ z ∈ A, ∀ w ∈ A, dist z w ≤ T

theorem Good.finite {A : Set (E d)} (h : Good M T v A) {S} (hs : S ⊆ A) :
    volume S ≠ ⊤ := measure_ne_top_of_subset (hs.trans h.inside) (isCompact_closedBall _ _).measure_ne_top

theorem image_meas (x y : E d) {B : Set (E d)} (hb : MeasurableSet B) :
    MeasurableSet (flip x y '' B) := by
  rw [image_eq_preimage_of_inverse (invol x y) (invol x y)]
  exact hb.preimage (cont x y).measurable

/- If the reflection sends a measurable outside patch into a vacant part of
the target ball, polarization gains at least the measure of that patch. -/
set_option maxHeartbeats 800000 in
theorem improve {A : Set (E d)} (h : Good M T v A) {x y : E d} (hne : y ≠ x)
    {H : Set (E d)} (mh : MeasurableSet H) (sub : H ⊆ A \ ball 0 R)
    (target : ∀ z ∈ H, flip x y z ∈ ball 0 R ∧ flip x y z ∉ A) :
    ∃ A' : Set (E d), Good M T v A' ∧
      volume.real (A ∩ ball 0 R) + volume.real H ≤ volume.real (A' ∩ ball 0 R) := by
  let f := flip x y
  let B := A ∩ ({z | ‖f z‖ < ‖z‖} ∩ (f ⁻¹' A)ᶜ)
  have mb : MeasurableSet B := h.meas.inter
    ((isOpen_lt (cont x y).norm continuous_id.norm).measurableSet.inter
      (h.meas.preimage (cont x y).measurable).compl)
  have ba : B ⊆ A := inter_subset_left
  have hv (z) (hz : z ∈ B) : f z ∉ A := hz.2.2
  have sh : H ⊆ B := by
    intro z hz
    obtain ⟨ha,ho⟩ := sub hz
    obtain ⟨hi,hn⟩ := target z hz
    exact ⟨ha,(show ‖f z‖ < R by simpa [f,mem_ball] using hi).trans_le
      (show R ≤ ‖z‖ by simpa [mem_ball] using ho),hn⟩
  let A' := (A \ B) ∪ (f '' B)
  have dis : Disjoint A (f '' B) := Set.disjoint_left.mpr (by
    rintro _ ha ⟨z,hz,rfl⟩
    exact hv z hz ha)
  have ins : A' ⊆ closedBall 0 M := by
    rintro _ (hz|⟨z,hz,rfl⟩)
    · exact h.inside hz.1
    · have a : ‖z‖ ≤ M := by simpa [mem_closedBall] using h.inside (ba hz)
      simpa [mem_closedBall] using (show ‖f z‖ ≤ M from hz.2.1.le.trans a)
  have fin {S} (hs : S ⊆ A') : volume S ≠ ⊤ :=
    measure_ne_top_of_subset (hs.trans ins) (isCompact_closedBall _ _).measure_ne_top
  have mixed (z) (hz : z ∈ B) (w) (hw : w ∈ A \ B) : dist (f z) w ≤ T := by
    by_cases hm : f w ∈ A
    · have eq := flip_dist x y z (f w)
      change dist (f z) (f (f w)) = _ at eq
      rw [show f (f w) = w from invol x y w] at eq
      exact eq.le.trans (h.span z (ba hz) _ hm)
    · have hn : ‖w‖ ≤ ‖f w‖ := le_of_not_gt (fun lt => hw.2 ⟨hw.1,lt,hm⟩)
      exact (cross hne hz.2.1 hn).trans (h.span z (ba hz) w hw.1)
  refine ⟨A',⟨(h.meas.diff mb).union (image_meas x y mb),ins,?_,?_⟩,?_⟩
  · unfold A'
    rw [measureReal_union (dis.mono_left sdiff_subset) (image_meas x y mb)
      (h.finite sdiff_subset) (fin subset_union_right),measureReal_sdiff ba mb (h.finite Subset.rfl),
      show volume.real (f '' B) = volume.real B from congrArg ENNReal.toReal (preserve x y mb)]
    linarith [h.size]
  · rintro _ (hz|⟨z,hz,rfl⟩) _ (hw|⟨w,hw,rfl⟩)
    · exact h.span _ hz.1 _ hw.1
    · rw [dist_comm]; exact mixed w hw _ hz
    · exact mixed z hz _ hw
    · exact (flip_dist x y z w).le.trans (h.span z (ba hz) w (ba hw))
  · let I := A ∩ ball (0 : E d) R
    let J := B ∩ ball (0 : E d) R
    have mj : MeasurableSet J := mb.inter measurableSet_ball
    have ji : J ⊆ I := fun _ hz => ⟨ba hz.1,hz.2⟩
    have jb : J ∪ H ⊆ B := union_subset inter_subset_left sh
    have dj : Disjoint J H := Set.disjoint_left.mpr fun _ hz hh => (sub hh).2 hz.2
    have mu := mj.union mh
    have df : Disjoint (I \ J) (f '' (J ∪ H)) :=
      dis.mono (sdiff_subset.trans inter_subset_left) (image_mono jb)
    have cover : (I \ J) ∪ (f '' (J ∪ H)) ⊆ A' ∩ ball 0 R := by
      rintro z (hz|⟨w,hw,rfl⟩)
      · exact ⟨Or.inl ⟨hz.1.1,fun hb => hz.2 ⟨hb,hz.1.2⟩⟩,hz.1.2⟩
      · refine ⟨Or.inr ⟨w,jb hw,rfl⟩,?_⟩
        rcases hw with hj|hh
        · have a : ‖w‖ < R := by simpa [mem_ball] using hj.2
          simpa [mem_ball] using (show ‖f w‖ < R from hj.1.2.1.trans a)
        · exact (target w hh).1
    have le := measureReal_mono (μ := volume) cover (fin inter_subset_left)
    rw [measureReal_union df (image_meas x y mu) (h.finite (sdiff_subset.trans inter_subset_left))
        (fin ((subset_union_right.trans cover).trans inter_subset_left)),
      measureReal_sdiff ji mj (h.finite inter_subset_left),
      show volume.real (f '' (J ∪ H)) = volume.real (J ∪ H) from congrArg ENNReal.toReal (preserve x y mu),
      measureReal_union dj mh (h.finite (inter_subset_left.trans ba)) (h.finite (sh.trans ba))] at le
    change volume.real I + volume.real H ≤ _
    linarith
end Density.Polar
