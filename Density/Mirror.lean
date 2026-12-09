module

public import Density.Bounds

@[expose] public section

/-! Reflection in the perpendicular bisector. The key inequality controls
cross distances when an unpaired point moves towards the origin. -/
noncomputable section
open Metric Set MeasureTheory
open scoped Classical
namespace Density.Polar
variable {d : ℕ}
def flip (x y z : E d) := x + (ℝ ∙ (y-x))ᗮ.reflection (z-y)

theorem flip_center (x y : E d) : flip x y y = x := by simp [flip]
theorem flip_dist (x y z w : E d) : dist (flip x y z) (flip x y w) = dist z w := by
  rw [flip,flip,dist_add_left,LinearIsometryEquiv.dist_map,dist_sub_right]

theorem invol (x y : E d) : Function.Involutive (flip x y) := by
  intro z
  unfold flip
  rw [show ∀ a : E d, x + a - y = a - (y-x) from fun _ => by abel,
    map_sub,Submodule.reflection_reflection,Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  abel

theorem cont (x y : E d) : Continuous (flip x y) := by unfold flip; fun_prop

theorem preserve (x y : E d) {B : Set (E d)} (hb : MeasurableSet B) :
    volume (flip x y '' B) = volume B := by
  rw [image_eq_preimage_of_inverse (invol x y) (invol x y)]
  let U := (ℝ ∙ (y-x))ᗮ.reflection
  change volume ((fun z => z + -y) ⁻¹' (U ⁻¹' ((x + ·) ⁻¹' B))) = _
  have hm : MeasurableSet ((x + ·) ⁻¹' B) := hb.preimage (measurable_const.add measurable_id)
  rw [measure_preimage_add_right,U.measurePreserving.measure_preimage hm.nullMeasurableSet,measure_preimage_add]

private def side (x y z : E d) :=
  1 + 2 * (inner ℝ (y-x) (z-y) / ‖y-x‖^2)

private theorem formula (x y z : E d) : flip x y z = z - side x y z • (y-x) := by
  rw [flip,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
      side,add_smul,one_smul,mul_smul,two_smul,two_smul]
  abel_nf
  rfl

private theorem change_sq {x y : E d} (hne : y ≠ x) (z w : E d) :
    dist (flip x y z) w ^ 2 - dist z w ^ 2 =
      side x y z * side x y w * ‖y-x‖^2 := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [formula,dist_eq_norm,dist_eq_norm,show z - side x y z • (y-x) - w =
    (z-w) - side x y z • (y-x) by abel,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm (y-x) (z-w),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold side
  simp only [inner_sub_right]
  field_simp
  ring

theorem cross {x y z w : E d} (hne : y ≠ x) (hz : ‖flip x y z‖ < ‖z‖)
    (hw : ‖w‖ ≤ ‖flip x y w‖) : dist (flip x y z) w ≤ dist z w := by
  have a := change_sq hne z 0
  have b := change_sq hne w 0
  rw [dist_zero_right,dist_zero_right] at a b
  have neg : side x y z * side x y 0 * ‖y-x‖^2 < 0 := by
    rw [← a]; nlinarith [norm_nonneg (flip x y z)]
  have pos : 0 ≤ side x y w * side x y 0 * ‖y-x‖^2 := by
    rw [← b]; nlinarith [norm_nonneg w]
  have h0 : side x y 0 ≠ 0 := by intro h; rw [h] at neg; simp at neg
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp : 0 < (side x y 0)^2 * ‖y-x‖^2 := mul_pos (sq_pos_of_ne_zero h0) (by positivity)
  have le : side x y z * side x y w * ‖y-x‖^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hp
    linarith [mul_nonpos_of_nonpos_of_nonneg neg.le pos]
  rw [← change_sq hne] at le
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) dist_nonneg (sub_nonpos.mp le)
end Density.Polar
