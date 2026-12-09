module
public import Density.Checks
@[expose] public section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Exact
variable {d : ℕ} {ι : Type} [Fintype ι]

/-- Blichfeldt's pointwise inequality, including the case of zero active terms. -/
theorem weight_bound (x : ι → E d) (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) (y : E d) :
    ∑ i, max 0 (1-2*dist y (x i)^2) ≤ 1 := by
  let z := fun i => x i - y
  let S := Finset.univ.filter (fun i => 0 < 1-2*dist y (x i)^2)
  have eq : ∑ i, max 0 (1-2*dist y (x i)^2) = ∑ i ∈ S, (1-2*‖z i‖^2) := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [← show dist y (x i) = ‖z i‖ by rw [dist_comm,dist_eq_norm]]
    split
    · exact max_eq_right (by assumption : 0 < 1-2*dist y (x i)^2).le
    · exact max_eq_left (le_of_not_gt (by assumption))
  rw [eq]
  rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]
  have p : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  have row (i) (hi : i ∈ S) : (S.card:ℝ)-1 ≤ ∑ j ∈ S, dist (z i) (z j)^2 := by
    calc
      _ = ∑ j ∈ S, ((1:ℝ)-if i=j then 1 else 0) := by simp [Finset.sum_sub_distrib,hi]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases e : i=j
        · simp [e]
        · rw [ite_eq_right e,sub_zero,show dist (z i) (z j)=dist (x i) (x j) from dist_sub_right ..]
          nlinarith [sep i j e]
  have a := Finset.sum_le_sum row
  simp only [dist_eq_norm,norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← inner_sum,← sum_inner,Finset.sum_const,nsmul_eq_mul] at a
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  apply le_of_mul_le_mul_left _ p
  linarith [real_inner_self_nonneg (x := ∑ i ∈ S, z i)]

noncomputable def W (x : E d) (n : ℕ) (y : E d) :=
  ∑ i ∈ Finset.range n, (wt i:ℝ)*(ball x (rad i:ℝ)).indicator 1 y
theorem wpos (i) : 0 < (rad i:ℝ) := by unfold rad; push_cast; positivity
theorem wstep (i) : (wt i:ℝ) = 2*((rad (i+1):ℝ)^2-(rad i:ℝ)^2) := by simp [wt]
theorem rmono {i j} (h : i ≤ j) : (rad i:ℝ) ≤ (rad j:ℝ) := by
  unfold rad; push_cast; gcongr

theorem major (x y : E d) (n : ℕ) :
    W x n y ≤ max 0 (2*((rad n:ℝ)^2-dist y x^2)) := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    unfold W at *
    rw [Finset.sum_range_succ,wstep]
    have le := pow_le_pow_left₀ (wpos n).le (rmono (Nat.le_succ n)) 2
    by_cases e : y ∈ ball x (rad n:ℝ)
    · have a := pow_le_pow_left₀ dist_nonneg (mem_ball.mp e).le 2
      rw [max_eq_right (by linarith)] at ih
      rw [indicator_of_mem e,Pi.one_apply]
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [indicator_of_notMem e,mul_zero,add_zero]
      exact ih.trans (max_le_max le_rfl (by linarith))

theorem mass_eq (d : ℕ) : (mass d:ℝ) = ∑ i ∈ Finset.range 140, (wt i:ℝ)*(rad i:ℝ)^d := by
  have e (n : ℕ) : ((((List.range n).foldr (fun i a => wt i*rad i^d+a) (0:ℚ)) : ℚ) : ℝ) =
      ∑ i ∈ Finset.range n, (wt i:ℝ)*(rad i:ℝ)^d := by
    induction n with
    | zero => simp
    | succ n ih =>
      have f (l : List ℕ) (b : ℚ) :
          l.foldr (fun i a => wt i*rad i^d+a) b = l.foldr (fun i a => wt i*rad i^d+a) 0 + b := by
        induction l <;> simp_all [add_assoc]
      rw [List.range_succ,List.foldr_append,f,Finset.sum_range_succ]
      simp [ih]
  exact e _

theorem wi (x : E d) (n : ℕ) : Integrable (W x n) volume :=
  integrable_finsetSum _ (fun i _ => Integrable.const_mul
    ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)) _)

theorem integral_w (x : E d) : ∫ y, W x 140 y = (mass d:ℝ)*unitVol d := by
  unfold W
  rw [integral_finsetSum _ (fun i _ => Integrable.const_mul
    ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)) _),mass_eq,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_indicator_one measurableSet_ball,ballVol _ (wpos i),mul_assoc]

/-- A finite lower approximation to the radial integral suffices in the
eight intermediate dimensions. -/
theorem radius {R : ℝ} (p : 0 < R) (x : ι → E d) (inside : ∀ i, ‖x i‖ ≤ R)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    (need : 2*(2*R)^d ≤ (Fintype.card ι:ℝ)) (ok : radiusCheck d = true) : R < 3 := by
  let B := ball (0:E d) (R+71/100)
  have le (y) : ∑ i, W (x i) 140 y ≤ B.indicator 1 y := by
    by_cases e : y ∈ B
    · rw [indicator_of_mem e,Pi.one_apply]
      apply le_trans _ (weight_bound x sep y)
      apply Finset.sum_le_sum
      intro i _
      exact (major _ _ _).trans (max_le_max le_rfl (by norm_num [rad]; linarith))
    · rw [indicator_of_notMem e]
      exact Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j hj => by
        have no : y ∉ ball (x i) (rad j:ℝ) := by
          intro h
          apply e
          apply mem_ball.mpr
          have a := (mem_ball.mp h).trans_le (rmono (Finset.mem_range.mp hj).le)
          norm_num [rad] at a
          linarith [inside i,dist_triangle y (x i) 0,dist_zero_right (x i)]
        rw [indicator_of_notMem no,mul_zero]))
  have a := integral_mono (integrable_finsetSum _ (fun i _ => wi (x i) 140))
    (show Integrable (B.indicator 1) volume from
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)) le
  rw [integral_finsetSum _ (fun i _ => wi (x i) 140),integral_indicator_one measurableSet_ball,
    ballVol _ (by positivity : 0 < R+71/100)] at a
  simp_rw [integral_w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at a
  have b := le_of_mul_le_mul_right a (unitVol_pos d)
  have c : (3+71/100:ℝ)^d < 2*6^d*(mass d:ℝ) := by
    have z := of_decide_eq_true ok
    have t := (Rat.cast_lt (K := ℝ)).mpr z
    push_cast at t
    exact t
  have mp : 0 < (mass d:ℝ) := pos_of_mul_pos_right ((by positivity : 0 < (3+71/100:ℝ)^d).trans c) (by positivity)
  by_contra! big
  have t := pow_le_pow_left₀ (by positivity) (show (R+71/100)*3 ≤ (3+71/100)*R by linarith) d
  rw [mul_pow,mul_pow] at t
  have q := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right need mp.le).trans b)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) d)
  rw [mul_pow] at q
  have g : (6:ℝ)^d = 2^d*3^d := by rw [← mul_pow]; norm_num
  rw [g] at c
  linarith [mul_lt_mul_of_pos_right c (pow_pos p d)]
end Density.Exact
