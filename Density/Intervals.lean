module

public import Density.VolumeConsequences

@[expose] public section

noncomputable section
open Metric Set MeasureTheory
open scoped Classical
namespace Density.Plane

/-- A minimum or maximum among the tied counts. -/
def extreme (C : Shape 2) (low : Bool) (P : Finset (E 2)) (q : Copy 2) :=
  C.family.Best P q ∧ ∀ j, C.family.Best P j →
    if low then C.family.n P q ≤ C.family.n P j else C.family.n P j ≤ C.family.n P q

def attainable (low : Bool) : Set ℝ :=
  {v | ∃ C : Shape 2, ∃ P δ q, Closest P δ ∧ extreme C low P q ∧ C.W δ q = v}

private theorem restrict_best {B C : Shape 2} {P : Finset (E 2)} {q : Copy 2}
    (sub : B.carrier ⊆ C.carrier) (eq : B.family.n P q = C.family.n P q)
    {low : Bool} (h : extreme C low P q) : extreme B low P q := by
  have mono (j) : B.family.n P j ≤ C.family.n P j := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a,image_mono sub b⟩
  have le (j) : B.family.score P j ≤ C.family.score P j :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (mono j)) (pow_pos j.pos 2).le
  have same : B.family.score P q = C.family.score P q := by rw [Family.score,eq]; rfl
  have best : B.family.Best P q :=
    ⟨eq.ge.trans' h.1.1,fun j hj => (le j).trans ((h.1.2 j (hj.trans (mono j))).trans same.ge)⟩
  refine ⟨best,fun j hj => ?_⟩
  have back : C.family.Best P j :=
    ⟨hj.1.trans (mono j),fun k hk => (h.1.2 k hk).trans
      (same.ge.trans ((hj.2 q best.1).trans (le j)))⟩
  have rev := (h.1.2 j back.1).trans (same.ge.trans (hj.2 q best.1))
  have he : C.family.n P j = B.family.n P j :=
    le_antisymm (Nat.cast_le.mp ((div_le_div_iff_of_pos_right (pow_pos j.pos 2)).mp rev)) (mono j)
  rw [eq,← he]
  exact h.2 j back

/-- Retain preimages of the finitely many hits, together with a smaller
central disk. This multiplies the normalized area by any chosen factor. -/
theorem thin {P : Finset (E 2)} {δ : ℝ} {q : Copy 2} {low : Bool}
    (h : Closest P δ) (hq : extreme (disk 2) low P q) {v : ℝ}
    (hv : 0 < v) (le : v ≤ (disk 2).W δ q) : v ∈ attainable low := by
  let C := disk 2
  let s := v / C.W δ q
  have hp : 0 < C.W δ q := hv.trans_le le
  have hs : 0 < s := div_pos hv hp
  have su : s ≤ 1 := (div_le_one hp).mpr le
  let r := Real.sqrt s
  have hr := Real.sqrt_pos_of_pos hs
  let S := hits P (C.region q)
  have pre (z : ↥S) : ∃ a ∈ C.carrier, q.act a = z.val := (Finset.mem_filter.mp z.property).2
  choose f hf he using pre
  let A := closedBall (0:E 2) r ∪ range f
  have hc : IsCompact A := (isCompact_closedBall _ _).union (finite_range f).isCompact
  have sub : A ⊆ C.carrier := union_subset
    (closedBall_subset_closedBall (Real.sqrt_le_one.mpr su)) (range_subset_iff.mpr hf)
  have area : volume.real A = s * volume.real C.carrier := by
    have eq : volume A = volume (closedBall (0:E 2) r) := le_antisymm
      ((measure_union_le _ _).trans (by rw [(finite_range f).measure_zero,add_zero]))
      (measure_mono subset_union_left)
    change (volume A).toReal = s * volume.real (closedBall (0:E 2) 1)
    rw [eq,← measureReal_def,Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      Measure.addHaar_real_closedBall_eq_addHaar_real_ball,ballVol _ hr,Real.sq_sqrt hs.le]
    rfl
  let B := shapeOfCompact A hc (area.symm ▸ mul_pos hs C.positive)
  have counts : B.family.n P q = C.family.n P q := by
    apply congrArg Finset.card
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨a,image_mono sub b⟩
    · intro x hx
      let z : ↥S := ⟨x,hx⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        f z,Or.inr (mem_range_self z),he z⟩
  refine ⟨B,P,δ,q,h,restrict_best sub counts hq,?_⟩
  calc
    B.W δ q = s * C.W δ q := by
      rw [Shape.W,Shape.W,B.volume_region,C.volume_region,show volume.real B.carrier = _ from area]
      ring
    _ = v := div_mul_cancel₀ _ hp.ne'

theorem intervals (tests : Grid.Tests) :
    attainable true = Ioo 0 (3*Real.pi/8) ∧ attainable false = Ioc 0 (Real.pi/2) := by
  obtain ⟨hk,hl⟩ := disk_exact tests
  obtain ⟨lo,hi⟩ := volume_values tests
  have em : (disk 2).a * (disk 2).K / 2 = 3*Real.pi/8 := by
    rw [disk_a,unit_area,hk]; push_cast; ring
  have ep : (disk 2).a * (disk 2).L / 2 = Real.pi/2 := by
    rw [disk_a,unit_area,hl]; push_cast; ring
  constructor
  · apply Subset.antisymm
    · rintro v ⟨C,P,δ,q,h,hq,rfl⟩
      have mem : C.W δ q ∈ C.volumes true :=
        ⟨P,δ,q,h,⟨hq.1,fun _ j hj => by simpa using hq.2 j hj⟩,rfl⟩
      have a := C.volume_theorem.1.1 mem
      have b : sSup (C.volumes true) ≤ 3*Real.pi/8 := lo.2 ⟨C,rfl⟩
      rw [C.volume_suprema.1] at b
      refine ⟨C.a_pos.trans_le (C.bounds h hq.1).1,lt_of_le_of_ne (a.trans b) ?_⟩
      intro eq
      have he := le_antisymm a (b.trans eq.ge)
      have k := C.volume_theorem.2.2.1.mp (he ▸ mem)
      have g := C.a_le
      rw [unit_area] at g
      rw [k,Nat.cast_ofNat] at he
      linarith [Real.pi_pos]
    · rintro v ⟨hv,hlt⟩
      obtain ⟨_,⟨P,δ,q,h,hq,rfl⟩,gt,_⟩ := (disk 2).volume_theorem.1.exists_between
        (show v < _ from hlt.trans_eq em.symm)
      exact thin h ⟨hq.1,fun j hj => by simpa using hq.2 rfl j hj⟩ hv gt.le
  · apply Subset.antisymm
    · rintro v ⟨C,P,δ,q,h,hq,rfl⟩
      have mem : C.W δ q ∈ C.volumes false := ⟨P,δ,q,h,⟨hq.1,by simp⟩,rfl⟩
      have b : sSup (C.volumes false) ≤ Real.pi/2 := hi.2 ⟨C,rfl⟩
      rw [C.volume_suprema.2] at b
      exact ⟨C.a_pos.trans_le (C.bounds h hq.1).1,(C.volume_theorem.2.1.2 mem).trans b⟩
    · rintro v ⟨hv,hle⟩
      obtain ⟨P,δ,q,h,hq,eq⟩ := (disk 2).volume_theorem.2.1.1
      refine thin h ⟨hq.1,fun j hj => ?_⟩ hv (hle.trans (eq.trans ep).ge)
      simp only [Bool.false_eq_true,ite_false]
      apply ((disk 2).order_iff h hj hq.1).mp
      rw [eq]
      exact (disk 2).volume_theorem.2.1.2 ⟨P,δ,j,h,⟨hj,by simp⟩,rfl⟩
end Density.Plane
