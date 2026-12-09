module
public import Density.VolumeConsequences
@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Sector
variable {d : ℕ}

def vec (t : ℝ) (x : E d) : E (d+1) := WithLp.toLp 2 (Fin.cons t x.ofLp)
theorem norm_vec (t : ℝ) (x : E d) : ‖vec t x‖^2 = t^2+‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp [vec,Real.norm_eq_abs,sq_abs]

def split (x : E (d+1)) : ℝ × E d := (x 0,WithLp.toLp 2 (fun i => x i.succ))
theorem rejoin (x : E (d+1)) : vec (split x).1 (split x).2 = x := by
  ext i
  cases i using Fin.cases <;> simp [vec,split]

theorem split_vol : MeasurePreserving (@split d) volume (volume.prod volume) := by
  have a := (volume_preserving_piFinSuccAbove (n := d) (fun _ => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin (d+1)))
  have b := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin d))).comp a
  convert b using 1
  funext x
  apply Prod.ext
  · rfl
  · ext i
    change x ((0 : Fin (d+1)).succAbove i) = x i.succ
    simp

def cone (v : E (d+1)) (h : ℝ) :=
  {z : E (d+1) | ‖z‖ < 1 ∧ h*‖z‖ < inner ℝ v z}
theorem mc (v : E (d+1)) (h : ℝ) : MeasurableSet (cone v h) :=
  ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))).measurableSet
theorem finite (v : E (d+1)) (h : ℝ) : volume (cone v h) ≠ ⊤ :=
  measure_ne_top_of_subset (show cone v h ⊆ ball 0 1 from (fun _ hx => by simpa [mem_ball] using hx.1)) measure_ball_lt_top.ne

def region (d : ℕ) (h : ℝ) :=
  {p : ℝ × E d | p.1^2+‖p.2‖^2 < 1 ∧ h*Real.sqrt (p.1^2+‖p.2‖^2) < p.1}
theorem mr (d : ℕ) (h : ℝ) : MeasurableSet (region d h) :=
  by
  have a : Continuous (fun p : ℝ × E d => p.1^2+‖p.2‖^2) := by fun_prop
  exact ((isOpen_lt a continuous_const).inter (isOpen_lt (continuous_const.mul a.sqrt) continuous_fst)).measurableSet

theorem rotated {v : E (d+1)} (hv : ‖v‖ = 1) (h : ℝ) :
    volume (cone v h) = (volume.prod volume) (region d h) := by
  let e : E (d+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let U := (ℝ ∙ (v-e))ᗮ.reflection
  have u : U v = e := Submodule.reflection_sub (hv.trans he.symm)
  have eq : cone v h = (split ∘ U) ⁻¹' region d h := by
    ext x
    have b := norm_vec (split (U x)).1 (split (U x)).2
    rw [rejoin,U.norm_map] at b
    have l := U.inner_map_map v x
    rw [u] at l
    have t : (split (U x)).1 = inner ℝ v x := by
      simpa [e,split,EuclideanSpace.inner_single_left] using l
    change (_ ∧ _) ↔ ((split (U x)).1^2+‖(split (U x)).2‖^2 < 1 ∧
      h*Real.sqrt ((split (U x)).1^2+‖(split (U x)).2‖^2) < (split (U x)).1)
    rw [← b,Real.sqrt_sq (norm_nonneg _),t]
    exact and_congr (by constructor <;> intro a <;> nlinarith [norm_nonneg x]) Iff.rfl
  rw [eq]
  exact (split_vol.comp U.measurePreserving).measure_preimage (mr d h).nullMeasurableSet

def tent (d : ℕ) (r : ℝ) := {p : ℝ × E d | p.1 ∈ Ioc (0:ℝ) 1 ∧ ‖p.2‖ < r*p.1}
theorem mt (d : ℕ) (r : ℝ) : MeasurableSet (tent d r) :=
  (measurableSet_Ioc.preimage measurable_fst).inter
    (isOpen_lt continuous_snd.norm (continuous_const.mul continuous_fst)).measurableSet

theorem slices {S : Set (ℝ × E d)} (ms : MeasurableSet S) (fin : (volume.prod volume) S ≠ ⊤) :
    (volume.prod volume).real S = ∫ t : ℝ, volume.real (Prod.mk t ⁻¹' S) := by
  rw [← integral_indicator_one ms,integral_prod (S.indicator 1) ((integrable_indicator_iff ms).mpr (integrableOn_const fin))]
  apply integral_congr_ae
  filter_upwards with t
  have mt : MeasurableSet (Prod.mk t ⁻¹' S) := ms.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator_one mt]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    by_cases e : (t,x) ∈ S <;> simp [Set.indicator,e]))

theorem tent_vol {r : ℝ} (pr : 0 < r) :
    (volume.prod volume).real (tent d r) = r^d * unitVol d / (d+1:ℝ) := by
  have sub : tent d r ⊆ Ioc (0:ℝ) 1 ×ˢ ball 0 r := by
    intro p hp
    exact ⟨hp.1,by simpa [mem_ball] using hp.2.trans_le (mul_le_of_le_one_right pr.le hp.1.2)⟩
  have fin : (volume.prod volume) (tent d r) ≠ ⊤ :=
    measure_ne_top_of_subset sub (by rw [Measure.prod_prod,Real.volume_Ioc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  have eq (t : ℝ) : volume.real (Prod.mk t ⁻¹' tent d r) =
      (Ioc (0:ℝ) 1).indicator (fun s => r^d*unitVol d*s^d) t := by
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem ht,show Prod.mk t ⁻¹' tent d r = ball 0 (r*t) by
        ext z; change (t ∈ Ioc (0:ℝ) 1 ∧ ‖z‖ < r*t) ↔ _; simp only [ht,true_and,mem_ball,dist_zero_right],ballVol _ (mul_pos pr ht.1),mul_pow]
      ring
    · rw [indicator_of_notMem ht,show Prod.mk t ⁻¹' tent d r = ∅ by ext z; exact iff_of_false (fun a => ht a.1) (notMem_empty _),measureReal_empty]
  rw [slices (mt d r) fin]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioc,integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp [div_eq_mul_inv]

theorem sector_lower {v : E (d+1)} (hv : ‖v‖ = 1) {h r : ℝ} (ph : 0 ≤ h)
    (pr : 0 < r) (unit : h^2+r^2 = 1) :
    r^d * unitVol d / (d+1:ℝ) ≤ volume.real (cone v h) := by
  have le : (volume.prod volume) (tent d r) ≤ (volume.prod volume) (region d h) := by
    rw [Measure.prod_apply_symm (mt d r),Measure.prod_apply_symm (mr d h)]
    apply lintegral_mono
    intro y
    let b := ‖y‖/r
    have bp : 0 ≤ b := div_nonneg (norm_nonneg _) pr.le
    have by' : b*r = ‖y‖ := div_mul_cancel₀ _ pr.ne'
    have h1 : h ≤ 1 := by nlinarith
    have sub : (fun t => (t,y)) ⁻¹' tent d r ⊆ Ioc b 1 :=
      fun _ a => ⟨(div_lt_iff₀ pr).mpr (by linarith [a.2]),a.1.2⟩
    have sub' : Ioo (h*b) (1-b+h*b) ⊆ (fun t => (t,y)) ⁻¹' region d h := by
      intro t ht
      obtain ⟨l,u⟩ := ht
      have pt := (mul_nonneg ph bp).trans_lt l
      have bl : b < 1 := by linarith
      have e : (h*b)^2+‖y‖^2=b^2 := by
        rw [← by']; nlinarith [congrArg (fun a => a*b^2) unit]
      have hi : t^2+‖y‖^2 < 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg bp (sub_nonneg.mpr bl.le))]
      refine ⟨hi,lt_of_pow_lt_pow_left₀ 2 pt.le ?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith [mul_pos (sq_pos_of_pos pr) (sub_pos.mpr (pow_lt_pow_left₀ l (mul_nonneg ph bp)
        (by decide : 2 ≠ 0))),congrArg (fun a => a*t^2) unit,congrArg (fun a => a*(h*b)^2) unit,
        congrArg (fun a => a^2) by']
    apply (measure_mono sub).trans
    apply le_trans _ (measure_mono sub')
    rw [Real.volume_Ioc,Real.volume_Ioo,show 1-b+h*b-h*b = 1-b by ring]
  rw [← tent_vol pr,measureReal_def,measureReal_def,rotated hv h]
  exact ENNReal.toReal_mono ((rotated hv h).symm.trans_ne (finite _ _)) le

/-- Integrate the number of memberships. The ambient measure is ordinary
Lebesgue volume, so no surface-measure normalization is implicit. -/
theorem average {ι : Type} [Fintype ι] (v : ι → E (d+1)) (h a : ℝ) (N : ℕ)
    (low : ∀ i, a ≤ volume.real (cone (v i) h))
    (high : ∀ z, (Finset.univ.filter (fun i => z ∈ cone (v i) h)).card ≤ N) :
    (Fintype.card ι:ℝ)*a ≤ N*unitVol (d+1) := by
  let f := fun i => (cone (v i) h).indicator (1 : E (d+1) → ℝ)
  have fi (i) : Integrable (f i) volume :=
    (integrable_indicator_iff (mc _ _)).mpr (integrableOn_const (finite _ _))
  let B := ball (0:E (d+1)) 1
  have bi : Integrable (B.indicator (1 : E (d+1) → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have le (z) : ∑ i, f i z ≤ (N:ℝ)*B.indicator 1 z := by
    by_cases e : z ∈ B
    · rw [indicator_of_mem e]
      simpa [f,Set.indicator,← Finset.sum_filter] using (Nat.cast_le (α := ℝ)).mpr (high z)
    · have no (i) : z ∉ cone (v i) h := fun hz => e (by simpa [B,mem_ball] using hz.1)
      simp [f,indicator_of_notMem,no,e]
  have t := integral_mono (integrable_finsetSum _ (fun i _ => fi i)) (bi.const_mul (N:ℝ)) le
  rw [integral_finsetSum _ (fun i _ => fi i),integral_const_mul,integral_indicator_one measurableSet_ball] at t
  apply le_trans _ t
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (low i).trans_eq (integral_indicator_one (mc _ _)).symm)
end Density.Sector
