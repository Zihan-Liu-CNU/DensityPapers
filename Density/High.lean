module
public import Density.Sectors
public import Density.Rigidity
@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Sector
variable {d : ℕ}

theorem vol_step (d : ℕ) [NeZero d] :
    unitVol (d+2) = (2*Real.pi/(d+2:ℝ))*unitVol d := by
  have form (n : ℕ) [NeZero n] : unitVol n =
      Real.sqrt Real.pi ^ n / Real.Gamma ((n:ℝ)/2+1) := by
    have p := Real.Gamma_pos_of_pos (show (0:ℝ) < n/2+1 by positivity)
    rw [unitVol,measureReal_def,EuclideanSpace.volume_ball,Fintype.card_fin,
      ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [form,form,Nat.cast_add,Nat.cast_ofNat,show ((d:ℝ)+2)/2=(d:ℝ)/2+1 by ring,
    Real.Gamma_add_one (by positivity),pow_add,Real.sq_sqrt Real.pi_pos.le]
  have p := Real.Gamma_pos_of_pos (show (0:ℝ) < d/2+1 by positivity)
  field_simp

private theorem base :
    13*14*unitVol 13 < 2*Real.sqrt 2 ^ 12*unitVol 12 ∧
    14*15*unitVol 14 < 2*Real.sqrt 2 ^ 13*unitVol 13 := by
  have a : unitVol 12 = Real.pi^6 / 720 := by
    rw [unitVol,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 6)
      (by simp [finrank_euclideanSpace]),ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  have b : unitVol 13 = Real.pi^6 * 128 / 135135 := by
    rw [unitVol,measureReal_def,InnerProductSpace.volume_ball_of_dim_odd (k := 6)
      (by simp [finrank_euclideanSpace]),ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace,Fintype.card_fin,show Nat.doubleFactorial 13 = 135135 by decide]
    norm_num
  have t : Real.sqrt 2 ^ 12 = 64 := by
    rw [show 12=2*6 by decide,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num
  rw [vol_step 12,b,a,show Real.sqrt 2 ^ 13 = Real.sqrt 2 ^ 12 * Real.sqrt 2 from pow_succ _ _,t]
  have r : 7/5 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  push_cast
  constructor
  · linarith [pow_pos Real.pi_pos 6]
  · linarith [mul_le_mul_of_nonneg_right Real.pi_le_four (pow_pos Real.pi_pos 6).le,
      mul_lt_mul_of_pos_right r (pow_pos Real.pi_pos 6),pow_pos Real.pi_pos 6]

theorem ratio (d : ℕ) (hd : 12 ≤ d) :
    ((d:ℝ)+1)*(d+2)*unitVol (d+1) < 2*Real.sqrt 2 ^ d*unitVol d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases small : d < 14
    · interval_cases d
      · convert base.1 using 1; norm_num
      · convert base.2 using 1; norm_num
    obtain ⟨n,rfl⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
    let _ : NeZero n := ⟨by omega⟩
    have a := ih n (by omega) (by omega)
    have p : (12:ℝ) ≤ n := by exact_mod_cast (show 12 ≤ n by omega)
    have b : ((n:ℝ)+2)*(n+4)*unitVol (n+1) < 4*Real.sqrt 2^n*unitVol n := by
      linarith [mul_nonneg (show 0 ≤ ((n:ℝ)+2)*(n-2) by nlinarith) (unitVol_pos (n+1)).le]
    rw [show n+2+1=n+1+2 by omega,vol_step (n+1),vol_step n,pow_add,Real.sq_sqrt (by norm_num)]
    push_cast
    rw [show (n:ℝ)+2+1=n+1+2 by ring]
    field_simp
    linarith

def lift (x : E d) (R : ℝ) : E (d+1) := R⁻¹ • vec (Real.sqrt (R^2-‖x‖^2)) x
theorem lift_unit {R : ℝ} (p : 0 < R) {x : E d} (h : ‖x‖ ≤ R) : ‖lift x R‖ = 1 := by
  have a := norm_vec (Real.sqrt (R^2-‖x‖^2)) x
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg x])] at a
  rw [lift,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    show ‖vec (Real.sqrt (R^2-‖x‖^2)) x‖ = R by
      nlinarith [norm_nonneg (vec (Real.sqrt (R^2-‖x‖^2)) x)],inv_mul_cancel₀ p.ne']

theorem lift_dist {R : ℝ} (p : 0 < R) (x y : E d) :
    dist x y ^ 2 / R^2 ≤ dist (lift x R) (lift y R)^2 := by
  let a := Real.sqrt (R^2-‖x‖^2)
  let b := Real.sqrt (R^2-‖y‖^2)
  have e : vec a x - vec b y = vec (a-b) (x-y) := by
    ext i
    cases i using Fin.cases <;> simp [vec]
  change _ ≤ dist (R⁻¹ • vec a x) (R⁻¹ • vec b y)^2
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),mul_pow,inv_pow,
    dist_eq_norm,dist_eq_norm,e,norm_vec,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem axis {v z : E (d+1)} {h : ℝ} (_ph : 0 ≤ h) (hz : z ∈ cone v h) :
    ‖‖z‖⁻¹ • z‖ = 1 ∧ h < inner ℝ (‖z‖⁻¹ • z) v := by
  have nz : z ≠ 0 := by
    intro e
    have a := hz.2
    simp [e] at a
  have p := norm_pos_iff.mpr nz
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne',
    real_inner_smul_left,real_inner_comm v,← div_eq_inv_mul,lt_div_iff₀ p]
  exact ⟨rfl,hz.2⟩

theorem cap_count {ι : Type} [Fintype ι] (v : ι → E (d+1)) {h : ℝ} (ph : 0 ≤ h)
    (off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ h^2) (z : E (d+1)) :
    (Finset.univ.filter (fun i => z ∈ cone (v i) h)).card ≤ d+2 := by
  let S := Finset.univ.filter (fun i => z ∈ cone (v i) h)
  let u := ‖z‖⁻¹ • z
  let w := fun i : ↥S => v i - inner ℝ u (v i) • u
  have g (i : ↥S) : ‖u‖ = 1 ∧ h < inner ℝ u (v i) := axis ph (Finset.mem_filter.mp i.property).2
  have a := Sharp.obtuse w (by
    intro i j ne
    have t := off i j (fun e => ne (Subtype.ext e))
    have b := mul_lt_mul' (g i).2.le (g j).2 ph (ph.trans_lt (g i).2)
    unfold w
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,(g i).1]
    rw [real_inner_comm u (v i)]
    linarith)
  rw [Fintype.card_coe] at a; exact a

/-- The high-dimensional cap estimate holds for every separated family. -/
theorem high_count {ι : Type} [Fintype ι] (hd : 12 ≤ d) {R : ℝ} (p : 0 < R) (hr : 1/2 ≤ R^2)
    (x : ι → E d) (inside : ∀ i, ‖x i‖ ≤ R)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) :
    (Fintype.card ι:ℝ) < 2*(2*R)^d := by
  let r := 1/(Real.sqrt 2*R)
  have pr : 0 < r := by unfold r; positivity
  have sq : r^2 = 1/(2*R^2) := by
    unfold r; rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),one_pow]
  have le : r^2 ≤ 1 := by rw [sq]; exact (div_le_one (by positivity)).mpr (by linarith)
  let h := Real.sqrt (1-r^2)
  have ph : 0 ≤ h := Real.sqrt_nonneg _
  have unit : h^2+r^2=1 := by unfold h; rw [Real.sq_sqrt (by linarith)]; ring
  let v := fun i => lift (x i) R
  have norm (i) : ‖v i‖ = 1 := lift_unit p (inside i)
  have off (i j) (ne : i ≠ j) : inner ℝ (v i) (v j) ≤ h^2 := by
    have a : 1^2/R^2 ≤ dist (v i) (v j)^2 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le_one (sep i j ne) 2)
        (sq_nonneg R)).trans (lift_dist p _ _)
    rw [dist_eq_norm,norm_sub_sq_real,norm,norm,show (1:ℝ)^2/R^2 = 2*r^2 by rw [sq]; field_simp] at a
    linarith
  have a := average v h _ (d+2) (fun i => sector_lower (norm i) ph pr unit) (cap_count v ph off)
  push_cast at a
  have b := ratio d hd
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at a
  have e : (2*R)^d*r^d = Real.sqrt 2 ^ d := by
    rw [← mul_pow,show 2*R*r = Real.sqrt 2 by
      unfold r; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
  apply lt_of_mul_lt_mul_right _ (mul_pos (pow_pos pr d) (unitVol_pos d)).le
  linarith [congrArg (fun z => z*unitVol d) e]
end Density.Sector

namespace Density.PaperII
theorem large_high (d : ℕ) (hd : 12 ≤ d) : Sharp.LargeCase d := by
  intro P δ h b hb hr _
  let S := hits P (closedBall b.c b.r)
  let x := fun i : ↥S => δ⁻¹ • (i.val-b.c)
  have inside (i) : ‖x i‖ ≤ b.r/δ := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),← dist_eq_norm,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mem_closedBall.mp (Finset.mem_filter.mp i.property).2) h.pos.le
  have sep (i j) (ne : i ≠ j) : 1 ≤ dist (x i) (x j) := by
    unfold x
    rw [dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),inv_mul_eq_div,one_le_div h.pos]
    exact h.sep _ (Finset.mem_filter.mp i.property).1 _ (Finset.mem_filter.mp j.property).1
      (fun e => ne (Subtype.ext e))
  have a := Sector.high_count hd (div_pos b.pos h.pos) hr x inside sep
  rw [Fintype.card_coe,← mul_div_assoc] at a
  exact ((Balls.lower h hb).not_gt a).elim

theorem counts_high (d : ℕ) [NeZero d] (hd : 12 ≤ d) :
    (disk d).K = 2 ∧ (disk d).L = 2 := by
  simpa [show d ≠ 4 by omega] using Sharp.constants (d := d) (by omega) (large_high d hd)

theorem classification_high {d : ℕ} (hd : 12 ≤ d) {P : Finset (E d)} {δ : ℝ}
    (h : Closest P δ) (b : Ball d) : (balls d).Best P b ↔ Sharp.PairBall P δ b :=
  Sharp.classification (by omega) (large_high d hd) h b
end Density.PaperII
