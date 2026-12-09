module
public import Density.AllDimensions
@[expose] public section
noncomputable section
open Real Set Metric MeasureTheory
open scoped Classical
namespace Density.Packing
set_option maxHeartbeats 1400000
variable {d : ℕ}
def r := (√2)⁻¹
theorem rp : 0 < r := by unfold r; positivity
theorem rs : r^2=1/2 := by rw [r,inv_pow,Real.sq_sqrt (by norm_num),one_div]
def support (x : E d) := {p : ℝ × E d | dist p.2 x < p.1 ∧ p.1 ≤ r}
def layer (x : E d) := (support x).indicator (fun p => 4*p.1)
theorem integrable (x : E d) : Integrable (layer x) (volume.prod volume) := by
  have ms : MeasurableSet (support x) :=
    (isOpen_lt (continuous_snd.dist continuous_const) continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst continuous_const).measurableSet
  apply (integrable_indicator_iff ms).mpr
  apply (ContinuousOn.integrableOn_compact (μ := volume.prod volume)
    (isCompact_Icc.prod (isCompact_closedBall x r)) (by fun_prop)).mono_set
  exact fun _ h => ⟨⟨dist_nonneg.trans h.1.le,h.2⟩,mem_closedBall.mpr (h.1.le.trans h.2)⟩
def weight (x y : E d) := max 0 (1-2*dist y x^2)
theorem vertical (x y : E d) : (∫ t, layer x (t,y))=weight x y := by
  have e : (fun t => layer x (t,y))=(Ioc (dist y x) r).indicator (fun t => 4*t) := by
    funext t
    by_cases h : dist y x < t ∧ t ≤ r
    · exact (indicator_of_mem (show (t,y) ∈ support x from h) _).trans
        (indicator_of_mem (show t ∈ Ioc (dist y x) r from h) _).symm
    · exact (indicator_of_notMem (show (t,y) ∉ support x from h) _).trans
        (indicator_of_notMem (show t ∉ Ioc (dist y x) r from h) _).symm
  rw [e,integral_indicator measurableSet_Ioc,weight]
  rcases le_or_gt (dist y x) r with a|a
  · rw [integral_const_mul,← intervalIntegral.integral_of_le a,
      show (fun t : ℝ => t) = (fun t => t^1) by simp,integral_pow]
    norm_num
    rw [max_eq_right (by nlinarith [rs,pow_le_pow_left₀ dist_nonneg a 2])]
    linarith [rs]
  · rw [Ioc_eq_empty_of_le a.le,setIntegral_empty,max_eq_left (by nlinarith [rs,rp])]
theorem horizontal (x : E d) (t : ℝ) :
    (∫ y, layer x (t,y))=(Ioc 0 r).indicator (fun u => 4*unitVol d*u^(d+1)) t := by
  by_cases h : t ∈ Ioc 0 r
  · have e : (fun y => layer x (t,y))=(fun y => 4*t*(ball x t).indicator 1 y) := by
      funext y
      by_cases l : dist y x < t <;> simp [layer,support,indicator,h.2,mem_ball,l]
    rw [e,integral_const_mul,integral_indicator_one measurableSet_ball,ballVol _ h.1,
      indicator_of_mem h,pow_succ]
    ring
  have e : (fun y => layer x (t,y))=fun _ => 0 := by
    funext y
    exact indicator_of_notMem (show (t,y) ∉ support x from fun a => h ⟨dist_nonneg.trans_lt a.1,a.2⟩) _
  rw [e,integral_zero,indicator_of_notMem h]

theorem integral_weight (x : E d) : Integrable (weight x) volume ∧
    (∫ y, weight x y) = 2*unitVol d*r^d/(d+2) := by
  constructor
  · simpa only [vertical] using (integrable x).integral_prod_right
  have e := (integral_prod_symm _ (integrable x)).symm.trans (integral_prod _ (integrable x))
  simp_rw [vertical,horizontal] at e
  rw [e,integral_indicator measurableSet_Ioc,integral_const_mul,← intervalIntegral.integral_of_le rp.le,
    integral_pow,zero_pow (by omega),pow_succ,pow_succ]
  push_cast
  rw [show r^d*r*r=r^d*(1/2) by rw [mul_assoc,← sq,rs]]
  ring

def B (d : ℕ) (x : ℝ) := ((d:ℝ)+2)/2*(1+√2*x)^d
def V (d : ℕ) (x : ℝ) := (1+2*x)^d
def U (d : ℕ) (x : ℝ) := 2*(2*x)^d

theorem blichfeldt {ι : Type} [Fintype ι] (x : ι → E d) {R : ℝ} (p : 0 < R)
    (inside : ∀ i, ‖x i‖ ≤ R) (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) :
    (Fintype.card ι:ℝ) ≤ B d R := by
  have pos := rp
  have e (y) : ∑ i, weight (x i) y ≤ (ball 0 (R+r)).indicator 1 y := by
    by_cases a : y ∈ ball 0 (R+r)
    · rw [indicator_of_mem a,Pi.one_apply]; exact Exact.weight_bound x sep y
    rw [indicator_of_notMem a]
    apply Finset.sum_nonpos
    intro i _
    have l := not_lt.mp (mt mem_ball.mpr a)
    have b := dist_triangle y (x i) 0
    simp only [dist_zero_right] at b l
    have h : r ≤ dist y (x i) := by linarith [inside i]
    exact max_le le_rfl (by nlinarith [pow_le_pow_left₀ pos.le h 2,rs])
  have wi := fun i => (integral_weight (x i)).1
  have h := integral_mono (integrable_finsetSum Finset.univ (fun i _ => wi i))
    ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)) e
  change (∫ y, ∑ i, weight (x i) y) ≤ ∫ y, (ball 0 (R+r)).indicator 1 y at h
  rw [integral_finsetSum _ (fun i _ => wi i),integral_indicator_one measurableSet_ball,
    ballVol _ (by positivity)] at h
  simp only [fun i => (integral_weight (x i)).2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [show R+r=(1+√2*R)*r by unfold r; field_simp; ring,mul_pow] at h
  have v := unitVol_pos d
  unfold B
  field_simp at h
  linarith

theorem all_bounds [NeZero d] (hd : 4 ≤ d) {P : Finset (E d)} {δ R : ℝ} (h : Closest P δ)
    (c : E d) (p : 0 < R) (hn : 2 ≤ count P (closedBall c R)) :
    count P (closedBall c R) ≤ ⌊min (V d (R/δ)) (min (B d (R/δ)) (U d (R/δ)))⌋₊ := by
  let S := hits P (closedBall c R)
  have dp := h.pos
  apply Nat.le_floor
  rw [le_min_iff,le_min_iff]
  refine ⟨by simpa [V,mul_div_assoc] using packing h c p,?_,?_⟩
  · let x := fun i : S => δ⁻¹ • (i.val-c)
    have inside (i) : ‖x i‖ ≤ R/δ := by
      unfold x
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),inv_mul_eq_div,← dist_eq_norm]
      exact div_le_div_of_nonneg_right (mem_closedBall.mp (Finset.mem_filter.mp i.property).2) dp.le
    have sep (i j) (ne : i ≠ j) : 1 ≤ dist (x i) (x j) := by
      unfold x
      rw [dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),inv_mul_eq_div,one_le_div dp]
      exact h.sep _ (Finset.mem_filter.mp i.property).1 _ (Finset.mem_filter.mp j.property).1
        (fun e => ne (Subtype.ext e))
    simpa [S,count] using blichfeldt x (div_pos p dp) inside sep
  · have n : 2 ≤ S.card := hn
    obtain ⟨q,b⟩ := Balls.exists_best (n.trans (Finset.card_filter_le _ _))
    have l := b.2 ⟨c,R,p⟩ n
    rw [Sharp.scaled_score hd (PaperII.large _ hd) h b] at l
    change (S.card:ℝ)/R^d ≤ 2/(δ/2)^d at l
    rw [div_le_iff₀ (by positivity)] at l
    apply l.trans_eq
    rw [U,show 2*(R/δ)=R/(δ/2) by ring,div_pow R (δ/2)]
    ring
end Density.Packing
