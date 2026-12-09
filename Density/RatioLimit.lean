module
public import Density.Ratio
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Classical Topology
namespace Density.Design
set_option maxHeartbeats 1500000
variable (k : ℕ → ℕ) (grow : Tendsto k atTop atTop)
  (slow : Tendsto (fun d => (k d:ℝ)/d) atTop (𝓝 0))
include grow slow

theorem ratio_upper {t : ℕ} (ht : 2 ≤ t) {a : ℝ} (ha : (t:ℝ)/(t-1) < a) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)*(rho d (d+k d)-1)/√(k d:ℝ) < a := by
  let Q := fun d => side t (k d)
  let s := fun d => √(k d:ℝ)
  let c := (t:ℝ)/(t-1)
  let M := fun d => (rows d (Q d) t:ℝ)
  have tp : 0 < (t:ℝ)-1 := sub_pos.mpr (by exact_mod_cast ht)
  have cp : 0 < c := by unfold c; positivity
  have st : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have ev : ∀ᶠ d : ℕ in atTop, 0 < (d:ℝ) ∧ 2 ≤ k d ∧ 2 ≤ Q d ∧ 0 < s d ∧ k d ≤ Q d ^2 := by
    filter_upwards [eventually_gt_atTop 0,grow.eventually (eventually_ge_atTop 2),
      st.eventually (eventually_gt_atTop 2)] with d hd hk hs
    have h : s d ≤ Q d := (side_spec t _).2.1
    have p : 2 ≤ Q d := by exact_mod_cast (show (2:ℝ) ≤ Q d by linarith)
    refine ⟨by positivity,hk,p,by linarith,?_⟩
    have l := pow_le_pow_left₀ (show 0 ≤ s d by linarith) h 2
    unfold s at l
    rw [Real.sq_sqrt (by positivity)] at l
    exact_mod_cast l
  have qs : Tendsto (fun d => (Q d:ℝ)/s d) atTop (𝓝 1) := by
    have u := (tendsto_const_nhds (x := (1:ℝ))).add (st.const_div_atTop ((t.factorial:ℝ)+1))
    rw [add_zero] at u
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    · filter_upwards [ev] with d h
      exact (one_le_div h.2.2.2.1).mpr (side_spec t _).2.1
    · filter_upwards [ev] with d h
      have sp := h.2.2.2.1
      have w : (Q d:ℝ) ≤ s d+t.factorial+1 := (side_spec t _).2.2
      field_simp; linarith
  have q2 : Tendsto (fun d => (Q d:ℝ)^2/d) atTop (𝓝 0) := by
    have e := (qs.pow 2).mul slow
    rw [mul_zero] at e
    apply e.congr'
    filter_upwards [ev] with d h
    have p : 0 < (k d:ℝ) := by exact_mod_cast (show 0 < k d by have := h.2.1; omega)
    rw [div_pow,show s d^2=(k d:ℝ) from Real.sq_sqrt p.le]
    field_simp
  have q1 : Tendsto (fun d => (Q d:ℝ)/d) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q2
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards [ev] with d h
    have l : (2:ℝ) ≤ Q d := by exact_mod_cast h.2.2.1
    exact div_le_div_of_nonneg_right (by nlinarith) h.1.le
  have mr : Tendsto (fun d => M d/d) atTop (𝓝 1) := by
    have lo := (tendsto_const_nhds (x := (1:ℝ))).sub (q2.const_mul (2*t:ℝ))
    have hi := (tendsto_const_nhds (x := (1:ℝ))).add q2
    simp only [mul_zero,sub_zero,add_zero] at lo hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    all_goals
      filter_upwards [ev] with d h
      have p := h.1
      obtain ⟨u,v⟩ := row_error (d := d) h.2.2.1 ht
      unfold M
      field_simp
      linarith
  have den := mr.sub (q1.const_mul c)
  rw [mul_zero,sub_zero] at den
  have u := (qs.const_mul c).div den one_ne_zero
  rw [mul_one,div_one] at u
  filter_upwards [ev,den.eventually (lt_mem_nhds zero_lt_one),u.eventually (gt_mem_nhds ha)] with d h pos lt
  obtain ⟨dp,hk,hq,sp,le⟩ := h
  let _ : NeZero d := ⟨by exact_mod_cast dp.ne'⟩
  change 0 < M d/d-c*((Q d:ℝ)/d) at pos
  change c*((Q d:ℝ)/s d)/(M d/d-c*((Q d:ℝ)/d)) < a at lt
  have qp : 0 < (Q d:ℝ) := by positivity
  have g : c*Q d < M d := by field_simp at pos; linarith
  have mp := (mul_pos cp qp).trans g
  have hp : 0 < repeats d (Q d) t := by
    by_contra! e
    have z : M d=0 := by simp [M,rows,Nat.eq_zero_of_le_zero e]
    linarith
  have eq : alpha d (Q d) t = c*Q d/M d := by
    rw [alpha_eq hq ht]; unfold c M; ring
  have sm : alpha d (Q d) t < 1 := eq.symm ▸ (div_lt_one mp).mpr g
  have b := upper_width ht hq (side_spec t _).1 le hk hp sm
  rw [eq] at b
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b dp.le) sp.le)
  apply lt_of_eq_of_lt _ lt
  have p := sub_pos.mpr g
  field_simp

/-- Paper V, Proposition 11. The bound applies to every sequence with k → ∞ and k/d → 0. -/
theorem proposition_11 :
    Tendsto (fun d : ℕ => (d:ℝ)*(rho d (d+k d)-1)/√(k d:ℝ)) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have st := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp grow)
    have u := ((tendsto_const_nhds (x := (1:ℝ))).sub (st.const_div_atTop 2)).div
      ((tendsto_const_nhds (x := (1:ℝ))).add slow) (by norm_num)
    norm_num [Function.comp_def] at u
    filter_upwards [u.eventually (lt_mem_nhds ha),grow.eventually (eventually_ge_atTop 3),
      eventually_gt_atTop 0] with d h hk hd
    let _ : NeZero d := ⟨hd.ne'⟩
    have p : 0 < (k d:ℝ) := by positivity
    apply lt_of_lt_of_le h
    have e := lower_width (d := d) hk
    change (1-2/√(k d:ℝ))/(1+(k d:ℝ)/d) ≤ _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d)]
  · intro a ha
    obtain ⟨t,h⟩ := exists_nat_gt (2+1/(a-1))
    have p := sub_pos.mpr ha
    have b : 2 < (t:ℝ) := by linarith [show 0 < 1/(a-1) by positivity]
    apply ratio_upper k grow slow (t := t) (by exact_mod_cast b.le)
    rw [div_lt_iff₀ (by linarith)]
    linarith [(div_lt_iff₀ p).mp (show 1/(a-1)<t-2 by linarith)]
end Density.Design
