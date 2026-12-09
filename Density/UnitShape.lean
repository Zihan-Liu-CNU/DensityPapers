module

public import Density.Witnesses

@[expose] public section

noncomputable section
open Metric MeasureTheory Set
open scoped Classical
namespace Density
variable {d : ℕ} [NeZero d]

def disk (d : ℕ) [NeZero d] : Shape d where
  carrier := closedBall 0 1
  compact := isCompact_closedBall _ _
  positive := by
    rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
    exact unitVol_pos d
  diam_pos := by rw [diam_closedBall_eq _ one_pos.le]; norm_num

theorem disk_a : (disk d).a = unitVol d / 2^d := by
  change volume.real (closedBall (0 : E d) 1) / diam (closedBall (0 : E d) 1)^d = _
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball,diam_closedBall_eq _ one_pos.le,mul_one]
  rfl

def asBall (q : Copy d) : Ball d := ⟨q.b,q.r,q.pos⟩
def asCopy (b : Ball d) : Copy d :=
  ⟨b.c,b.r,b.pos,⟨ContinuousLinearMap.id ℝ (E d),LinearMap.det_id,fun _ => rfl⟩⟩

theorem disk_region (q : Copy d) : (disk d).region q = closedBall q.b q.r := by
  have sur : Function.Surjective q.U.val := by
    apply LinearMap.surjective_of_injective (f := q.U.val.toLinearMap)
    intro x y he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← q.U.property.2,map_sub,show q.U.val x = q.U.val y from he,sub_self,norm_zero]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := q.scales x 0
    have le : dist x 0 ≤ 1 := hx
    rw [show q.act 0 = q.b by simp [Copy.act]] at h
    exact mem_closedBall.mpr (h.le.trans (by nlinarith [q.pos]))
  · intro hz
    obtain ⟨x,hx⟩ := sur (q.r⁻¹ • (z-q.b))
    have he : q.act x = z := by
      rw [Copy.act,hx,smul_inv_smul₀ q.pos.ne',add_sub_cancel]
    refine ⟨x,?_,he⟩
    have h := q.scales x 0
    rw [he,show q.act 0 = q.b by simp [Copy.act]] at h
    change dist x 0 ≤ 1
    nlinarith [mem_closedBall.mp hz,q.pos]

theorem disk_n (P : Finset (E d)) (q : Copy d) :
    (disk d).family.n P q = (balls d).n P (asBall q) := by
  change count P ((disk d).region q) = _
  rw [disk_region]; rfl

theorem disk_best (P : Finset (E d)) (q : Copy d) :
    (disk d).family.Best P q ↔ (balls d).Best P (asBall q) := by
  have he (j : Copy d) : (disk d).family.score P j = (balls d).score P (asBall j) := by
    rw [Family.score,disk_n]; rfl
  simp only [Family.Best,he,disk_n]
  exact ⟨fun h => ⟨h.1,fun b => h.2 (asCopy b)⟩,fun h => ⟨h.1,fun j => h.2 (asBall j)⟩⟩

theorem cross_lower (hd : d=2 ∨ d=3 ∨ d=4) : 2*d ≤ (disk d).L := by
  have hp : 2 ≤ (Witness.cross d).card := by rw [Witness.card_cross]; omega
  obtain ⟨δ,h⟩ := closest_exists hp
  apply le_csSup ((disk d).bounded false)
  exact ⟨_,δ,asCopy (Witness.unit d),h,⟨(disk_best _ _).mpr (Witness.unit_best hd),by simp⟩,
    (disk_n _ _).trans (Witness.covers d)⟩

theorem oct_lower : 6 ≤ (disk 3).K := by
  have hp : 2 ≤ (Witness.cross 3).card := by rw [Witness.card_cross]; decide
  obtain ⟨δ,h⟩ := closest_exists hp
  obtain ⟨q,hq⟩ := (disk 3).selected_exists true hp
  exact le_csSup ((disk 3).bounded true)
    ⟨_,δ,q,h,hq,(disk_n _ _).trans (Witness.octahedron ((disk_best _ _).mp hq.1))⟩

theorem cap_three : cap 3 ≤ 113 := by
  have hr : 12599/10000 < rootTwo 3 := by
    have he : rootTwo 3 ^ 3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
    by_contra! h
    have hp : 0 ≤ rootTwo 3 := by unfold rootTwo; positivity
    linarith [pow_le_pow_left₀ hp h 3]
  have hp : 0 < rootTwo 3 - 1 := by linarith
  have le : 1/(rootTwo 3-1) ≤ 10000/2599 := (div_le_iff₀ hp).mpr (by linarith)
  have a : 0 < 1/(rootTwo 3-1) := by positivity
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ 1+1/(rootTwo 3-1)) (add_le_add_right le 1) 3
  unfold cap
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (by positivity)).mpr
  norm_num only [Nat.cast_succ,Nat.cast_ofNat]
  linarith

theorem three_bounds : 6 ≤ (disk 3).K ∧ (disk 3).K ≤ (disk 3).L ∧ (disk 3).L ≤ 113 :=
  ⟨oct_lower,(disk 3).constants.2.1,
    (disk 3).constants.2.2.1.trans ((disk 3).constants.2.2.2.trans cap_three)⟩
end Density
