module

public import Density.Simplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Filter Real Set
open scoped Topology
namespace Density.SecondOrder

def ell (d : ℕ) := log ((d:ℝ)/2)
def lower (d : ℕ) := (d:ℝ) + ell d ^ 2 - 42/25 * ell d ^ (3/2:ℝ) * log (ell d)
def upper (d : ℕ) := (d:ℝ) + ell d ^ 2 - 1 + 4 / ell d

/-- The two quantitative estimates in Paper V, Theorem 1.
PrimeInput proves this from (12). SharpLimit proves the upper bound independently. -/
def Quantitative : Prop :=
  ∀ᶠ d : ℕ in atTop, lower d ≤ (uniformK d:ℝ) ∧ (uniformL d:ℝ) ≤ upper d

theorem ordered (d : ℕ) [NeZero d] : uniformK d ≤ uniformL d := by
  have lo : (uniformCounts d true).Nonempty :=
    ⟨2,mem_iUnion.mpr ⟨disk d,((disk d).two_input true).1⟩⟩
  apply csSup_le lo
  intro n hn
  obtain ⟨C,P,δ,q,h,hq,eq⟩ := mem_iUnion.mp hn
  exact le_csSup (Shape.uniform_bound (NeZero.pos d) (Polar.euclidean d))
    (mem_iUnion.mpr ⟨C,P,δ,q,h,⟨hq.1,by simp⟩,eq⟩)

theorem ell_top : Tendsto ell atTop atTop :=
  tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const two_pos)

theorem log_top : Tendsto (fun d : ℕ => log (d:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem ell_ratio : Tendsto (fun d : ℕ => ell d / log d) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub
    (log_top.const_div_atTop (log 2))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1,log_top.eventually (eventually_gt_atTop 0)] with d hd hp
  have hn : (d:ℝ) ≠ 0 := by positivity
  change 0 < log (d:ℝ) at hp
  unfold ell
  rw [log_div hn two_ne_zero,sub_div,div_self hp.ne']

theorem remainder : Tendsto (fun d => log (ell d) / ell d ^ (1/2:ℝ)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp ell_top

theorem relative_limit (f : ℕ → ℝ)
    (h : ∀ᶠ d in atTop, lower d ≤ f d ∧ f d ≤ upper d) :
    Tendsto (fun d => (f d - d) / ell d ^ 2) atTop (𝓝 1) := by
  have hl : Tendsto (fun d => 1-42/25*(log (ell d)/ell d^(1/2:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (remainder.const_mul (42/25))
  have h0 := ell_top.const_div_atTop 4
  have hu : Tendsto (fun d => 1 + ((4/ell d-1)/ell d)/ell d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (((h0.sub_const 1).div_atTop ell_top).div_atTop ell_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [h,ell_top.eventually (eventually_gt_atTop 0)] with d hd hp
    have eq : ell d ^ (3/2:ℝ) * ell d ^ (1/2:ℝ) = ell d ^ 2 := by
      rw [← Real.rpow_add hp,show (3/2:ℝ)+1/2 = 2 by norm_num,Real.rpow_two]
    apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub_right hd.1 (d:ℝ)) (sq_nonneg _))
    unfold lower
    have p := Real.rpow_pos_of_pos hp (1/2:ℝ)
    apply le_of_eq
    field_simp
    nlinarith [congrArg (fun a : ℝ => a * log (ell d)) eq]
  · filter_upwards [h,ell_top.eventually (eventually_gt_atTop 0)] with d hd hp
    apply le_trans (div_le_div_of_nonneg_right (sub_le_sub_right hd.2 (d:ℝ)) (sq_nonneg _))
    unfold upper
    apply le_of_eq
    field_simp
    ring

theorem normalized_limit (f : ℕ → ℝ)
    (h : ∀ᶠ d in atTop, lower d ≤ f d ∧ f d ≤ upper d) :
    Tendsto (fun d => (f d - d) / log d ^ 2) atTop (𝓝 1) := by
  have t := (relative_limit f h).mul (ell_ratio.pow 2)
  rw [one_pow,one_mul] at t
  apply t.congr'
  filter_upwards [ell_top.eventually (eventually_gt_atTop 0),
    log_top.eventually (eventually_gt_atTop 0)] with d he hl
  change 0 < log (d:ℝ) at hl
  field_simp

/-- Both limits follow from the quantitative inequalities. -/
theorem limits_of_quantitative (hq : Quantitative) :
    Tendsto (fun d : ℕ => ((uniformK d:ℝ)-d)/log d^2) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => ((uniformL d:ℝ)-d)/log d^2) atTop (𝓝 1) := by
  have ho : ∀ᶠ d : ℕ in atTop, (uniformK d:ℝ) ≤ uniformL d := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    let : NeZero d := ⟨hd.ne'⟩
    exact Nat.cast_le.mpr (ordered d)
  exact ⟨normalized_limit _ ((hq.and ho).mono fun _ h => ⟨h.1.1,h.2.trans h.1.2⟩),
    normalized_limit _ ((hq.and ho).mono fun _ h => ⟨h.1.1.trans h.2,h.1.2⟩)⟩

-- Paper V §6.4, the exact numerical comparison in the 975-dimensional example.
set_option exponentiation.threshold 1000 in
theorem example_975 : (161:ℕ)^975 < 500^2*159^975 := by norm_num
end Density.SecondOrder
