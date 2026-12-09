module

public import Density.Balls

@[expose] public section

noncomputable section
open Metric Set
open scoped Classical
namespace Density.Sharp
variable {d : ℕ}

private theorem radial {R u v : ℝ} (hr : 0 < R) (hu : u ≤ R)
    (hv : 0 ≤ v) (hl : R-1/R ≤ v) (h : v ≤ u) :
    R^2*(u-v)^2 + u*v ≤ R^2 := by
  have a : R*(u-v) ≤ 1 := by
    have := (le_div_iff₀ hr).mp (show u-v ≤ 1/R by linarith)
    linarith
  have b := mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr h)) (sub_nonneg.mpr a)
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hr.le hv)]

/-- Paper II, Lemma 2. The shell directions obey the asserted inner product bound. -/
theorem shell {R : ℝ} (hr : 0 < R) {x y : E d}
    (hx : max 0 (R-1/R) < ‖x‖) (hy : max 0 (R-1/R) < ‖y‖)
    (ux : ‖x‖ ≤ R) (uy : ‖y‖ ≤ R) (sep : 1 ≤ dist x y) :
    inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) ≤ 1 - 1/(2*R^2) := by
  obtain ⟨px,lx⟩ := max_lt_iff.mp hx
  obtain ⟨py,ly⟩ := max_lt_iff.mp hy
  have a : R^2*(‖x‖-‖y‖)^2 + ‖x‖*‖y‖ ≤ R^2 := by
    rcases le_total ‖y‖ ‖x‖ with h|h
    · exact radial hr ux py.le ly.le h
    · nlinarith [radial hr uy px.le lx.le h]
  rw [dist_eq_norm] at sep
  have b := pow_le_pow_left₀ zero_le_one sep 2
  rw [norm_sub_sq_real,one_pow] at b
  rw [real_inner_smul_left,real_inner_smul_right]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg R)]

/-- The finite summation part of the spherical LP bound. The supplied moments
are the nonnegativity conclusions of the spherical addition formula. -/
theorem spherical_lp {n k : ℕ} (hn : 0 < n) (g : Fin n → Fin n → ℝ)
    (p : Fin k → ℝ → ℝ) (c : Fin k → ℝ) (a s : ℝ)
    (ha : 0 < a) (hc : ∀ t, 0 ≤ c t)
    (diag : ∀ i, g i i = 1) (off : ∀ i j, i ≠ j → -1 ≤ g i j ∧ g i j ≤ s)
    (moment : ∀ t, 0 ≤ ∑ i, ∑ j, p t (g i j))
    (sign : ∀ x, -1 ≤ x → x ≤ s → a + ∑ t, c t * p t x ≤ 0) :
    (n:ℝ) ≤ (a + ∑ t, c t * p t 1) / a := by
  let f := fun x => a + ∑ t, c t * p t x
  have lo : (n:ℝ)*((n:ℝ)*a) ≤ ∑ i, ∑ j, f (g i j) := by
    unfold f
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_add_of_nonneg_right
    simp_rw [show ∀ i, (∑ j, ∑ t, c t * p t (g i j)) =
      ∑ t, ∑ j, c t * p t (g i j) from fun _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun t _ => by
      simp_rw [← Finset.mul_sum]
      exact mul_nonneg (hc t) (moment t)
  have row (i) : ∑ j, f (g i j) ≤ f 1 := by
    calc
      _ ≤ ∑ j, if i=j then f 1 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i=j
        · simp [h,diag]
        · rw [ite_eq_right h]
          exact sign _ (off i j h).1 (off i j h).2
      _ = _ := by simp
  have hi := lo.trans (Finset.sum_le_sum (fun i _ => row i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  exact (le_div_iff₀ ha).mpr (le_of_mul_le_mul_left hi (by exact_mod_cast hn : (0:ℝ) < n))

theorem kernel_sign {x s q : ℝ} (lo : -1 ≤ x) (hi : x ≤ s) (e : ℕ) :
    (x-s)*(1+x)^e*q^2 ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (pow_nonneg (by linarith) _))
    (sq_nonneg _)

/-- All eight integer tests in the three-dimensional argument. -/
theorem three_tests (m : ℕ) (lo : 7 ≤ m) (hi : m ≤ 14) :
    (if m ≤ 8 then 19^3*m^5 < 32*(43*m-147)^3
     else 18^3*m^5 < 32*(55*m-270)^3) := by
  interval_cases m <;> decide

/-- Squared centroid inequality, in the form used in (8). -/
theorem centroid (S : Finset (E d)) :
    ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2 =
    2 * (S.card:ℝ) * (∑ x ∈ S, ‖x‖^2) - 2 * ‖∑ x ∈ S, x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner,inner_sum]
  simp only [dist_eq_norm,norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  ring

theorem separated_radius (S : Finset (E d)) {R : ℝ} (hr : ∀ x ∈ S, ‖x‖ ≤ R)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) :
    (S.card:ℝ)*(S.card-1:ℝ) ≤ 2*(S.card:ℝ)^2*R^2 := by
  have row (x) (hx : x ∈ S) : (S.card:ℝ)-1 ≤ ∑ y ∈ S, dist x y ^ 2 := by
    calc
      _ = ∑ y ∈ S, ((1:ℝ) - if x=y then 1 else 0) := by simp [Finset.sum_sub_distrib,hx]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases he : x=y
        · simp [he]
        · rw [ite_eq_right he]
          nlinarith [sep x hx y hy he]
  have h := Finset.sum_le_sum row
  have b := Finset.sum_le_sum (fun x hx => pow_le_pow_left₀ (norm_nonneg x) (hr x hx) 2)
  rw [centroid,Finset.sum_const,nsmul_eq_mul] at h
  rw [Finset.sum_const,nsmul_eq_mul] at b
  nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) S.card),
    sq_nonneg ‖∑ x ∈ S, x‖]

/-- A maximizing two-point ball has the closest possible diameter. -/
theorem two_radius {P : Finset (E d)} {δ : ℝ} (hd : 0 < d) (h : Closest P δ)
    {b : Ball d} (hb : (balls d).Best P b) (hn : (balls d).n P b = 2) :
    2*b.r = δ := by
  have a := Balls.lower h hb
  rw [hn,Nat.cast_ofNat] at a
  have le : 2*b.r/δ ≤ 1 := le_of_pow_le_pow_left₀ hd.ne' zero_le_one (by rw [one_pow]; linarith)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp
    (show 1 < (hits P (closedBall b.c b.r)).card from hb.1)
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  linarith [(div_le_iff₀ h.pos).mp le,h.sep x hx y hy hne,mem_closedBall.mp hx',
    mem_closedBall.mp hy',dist_triangle x b.c y,dist_comm b.c y]
end Density.Sharp
