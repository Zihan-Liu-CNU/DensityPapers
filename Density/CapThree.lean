module
public import Density.High
@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Sector

private theorem slice3 {h r : ℝ} (ph : 0 < h) (hh : h < 1) (pr : 0 < r)
    (e : h^2+r^2=1) (t : ℝ) :
    volume.real (Prod.mk t ⁻¹' region 2 h) =
    Real.pi * ((Ioc 0 h).indicator (fun s => (r/h)^2*s^2) t +
      (Ioc h 1).indicator (fun s => 1-s^2) t) := by
  have ok (y : E 2) : (t,y) ∈ region 2 h ↔
      0 < t ∧ t^2+‖y‖^2 < 1 ∧ h^2*‖y‖^2 < r^2*t^2 := by
    have a := Real.sq_sqrt (show 0 ≤ t^2+‖y‖^2 by positivity)
    have b := mul_nonneg ph.le (Real.sqrt_nonneg (t^2+‖y‖^2))
    change (_ ∧ h * Real.sqrt (t^2+‖y‖^2) < t) ↔ _
    constructor
    · rintro ⟨u,v⟩
      exact ⟨b.trans_lt v,u,by nlinarith [pow_lt_pow_left₀ v b (by decide : 2 ≠ 0), congrArg (fun z => z*t^2) e,congrArg (fun z => h^2*z) a]⟩
    · rintro ⟨p,u,v⟩
      exact ⟨u,lt_of_pow_lt_pow_left₀ 2 p.le (by nlinarith [congrArg (fun z => z*t^2) e,congrArg (fun z => h^2*z) a])⟩
  by_cases l : t ∈ Ioc 0 h
  · obtain ⟨p,b⟩ := l
    have q : 0 < r/h*t := mul_pos (div_pos pr ph) p
    have eq : Prod.mk t ⁻¹' region 2 h = ball 0 (r/h*t) := by
      ext y
      rw [mem_preimage,ok,mem_ball,dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) q.le (by decide : 2 ≠ 0),
        mul_pow,div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
      constructor
      · intro a; linarith [a.2.2]
      · intro a
        refine ⟨p,?_,by linarith⟩
        apply lt_of_mul_lt_mul_left _ (sq_nonneg h)
        nlinarith [congrArg (fun z => z*t^2) e,pow_le_pow_left₀ p.le b 2]
    rw [eq,ballVol _ q,Plane.unit_area,indicator_of_mem (show t ∈ Ioc 0 h from ⟨p,b⟩),
      indicator_of_notMem (show t ∉ Ioc h 1 from fun a => b.not_gt a.1)]
    ring
  rw [indicator_of_notMem l,zero_add]
  by_cases u : t ∈ Ioc h 1
  · rw [indicator_of_mem u]
    by_cases lt : t < 1
    · have p := ph.trans u.1
      have sq : 0 < 1-t^2 := by nlinarith
      have eq : Prod.mk t ⁻¹' region 2 h = ball 0 (Real.sqrt (1-t^2)) := by
        ext y
        rw [mem_preimage,ok,mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
        constructor
        · intro a; linarith [a.2.1]
        · intro a
          refine ⟨p,by linarith,?_⟩
          nlinarith [congrArg (fun z => z*t^2) e,mul_lt_mul_of_pos_left a (sq_pos_of_pos ph),u.1]
      rw [eq,ballVol _ (Real.sqrt_pos_of_pos sq),Plane.unit_area,Real.sq_sqrt sq.le,mul_comm]
    · have a : t=1 := le_antisymm u.2 (le_of_not_gt lt)
      have eq : Prod.mk t ⁻¹' region 2 h = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy =>
        by nlinarith [((ok y).mp hy).2.1,sq_nonneg ‖y‖])
      rw [eq]; simp [a]
  · have eq : Prod.mk t ⁻¹' region 2 h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨p,b,_⟩ := (ok y).mp hy
      exact u ⟨lt_of_not_ge (fun a => l ⟨p,a⟩),by nlinarith [sq_nonneg ‖y‖]⟩
    rw [eq,measureReal_empty,indicator_of_notMem u,mul_zero]

theorem cone_three {v : E 3} (hv : ‖v‖ = 1) {h r : ℝ} (ph : 0 < h) (hh : h < 1)
    (pr : 0 < r) (e : h^2+r^2=1) :
    volume.real (cone v h) = 2*Real.pi/3*(1-h) := by
  have fin := (rotated (d := 2) hv h).symm.trans_ne (finite _ _)
  rw [measureReal_def,rotated (d := 2) hv,← measureReal_def,slices (mr _ _) fin]
  simp_rw [slice3 ph hh pr e]
  have a : Integrable ((Ioc 0 h).indicator (fun s => (r/h)^2*s^2)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((show Continuous (fun s : ℝ => (r/h)^2*s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have b : Integrable ((Ioc h 1).indicator (fun s => 1-s^2)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((show Continuous (fun s : ℝ => 1-s^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [integral_const_mul,integral_add a b,integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le ph.le,
    ← intervalIntegral.integral_of_le hh.le,intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x^2) intervalIntegrable_const ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow,
    div_pow,show r^2=1-h^2 by linarith]
  norm_num
  field_simp
  ring

theorem three_bound {ι : Type} [Fintype ι] (v : ι → E 3) (hv : ∀ i, ‖v i‖ = 1)
    {R : ℝ} (pr : 0 < R) (lo : 1/2 < R^2)
    (off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ 1-1/(2*R^2)) :
    (Fintype.card ι:ℝ) < 16*R^2-1 := by
  let r := 1/(2*R)
  have p : 0 < r := by unfold r; positivity
  have sq : r^2 = 1/(4*R^2) := by unfold r; field_simp; ring
  have l : r^2 < 1 := by rw [sq]; exact (div_lt_one (by positivity)).mpr (by linarith)
  let h := Real.sqrt (1-r^2)
  have ph : 0 < h := Real.sqrt_pos_of_pos (by linarith)
  have e : h^2+r^2=1 := by unfold h; rw [Real.sq_sqrt (by linarith)]; ring
  have hh : h < 1 := by nlinarith
  have cnt (z) : (Finset.univ.filter (fun i => z ∈ cone (v i) h)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨u,a⟩ := axis ph.le (Finset.mem_filter.mp hi).2
    have b := (axis ph.le (Finset.mem_filter.mp hj).2).2
    have t := real_inner_le_norm (‖z‖⁻¹ • z) (v i+v j)
    rw [inner_add_right,u,one_mul] at t
    have n := norm_add_sq_real (v i) (v j)
    rw [hv,hv] at n
    have w := off i j ne
    rw [show 1/(2*R^2)=2*r^2 by rw [sq]; field_simp; norm_num] at w
    nlinarith
  have b := average (d := 2) v h _ 1 (fun i => (cone_three (hv i) ph hh p e).ge) cnt
  have vol : unitVol 3 = 4*Real.pi/3 := by
    rw [unitVol,measureReal_def,EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal,Real.pi_pos.le]
    ring_nf
    exact ENNReal.toReal_ofReal (by positivity)
  change _ ≤ (1:ℕ)*unitVol 3 at b
  rw [vol,Nat.cast_one] at b
  have t : (Fintype.card ι:ℝ)*(1-h) ≤ 2 := by
    apply le_of_mul_le_mul_right _ Real.pi_pos
    linarith
  have y := mul_le_mul_of_nonneg_right t (show 0 ≤ 1+h by linarith)
  have k : (Fintype.card ι:ℝ)*r^2 ≤ 2*(1+h) := by
    linarith [congrArg (fun z => (Fintype.card ι:ℝ)*z) e]
  have a : (Fintype.card ι:ℝ)*r^2 < 4-r^2 := by nlinarith
  rw [sq] at a
  field_simp at a
  linarith
end Density.Sector
