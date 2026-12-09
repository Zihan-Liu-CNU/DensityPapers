module

public import Density.Core

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density
variable {d : ℕ}
def rootTwo (d : ℕ) := (2 : ℝ) ^ (d : ℝ)⁻¹
def cap (d : ℕ) := ⌊(1 + 1 / (rootTwo d - 1)) ^ d⌋₊

theorem sandwich (hd : 0 < d) {x : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (lo : 2*x^d ≤ (m : ℝ)) (hi : (m : ℝ) ≤ (1+x)^d) :
    x ≤ 1/(rootTwo d - 1) ∧ m ≤ cap d := by
  have hr : 1 < rootTwo d := Real.one_lt_rpow (by norm_num) (by positivity)
  have he : rootTwo d ^ d = 2 := Real.rpow_inv_natCast_pow (by norm_num) hd.ne'
  have h : rootTwo d * x ≤ 1+x := le_of_pow_le_pow_left₀ hd.ne' (by linarith)
    (by rw [mul_pow,he]; exact lo.trans hi)
  have h' : x ≤ 1/(rootTwo d - 1) := (le_div_iff₀ (by linarith : 0 < rootTwo d - 1)).mpr (by linarith)
  exact ⟨h', Nat.le_floor (hi.trans (pow_le_pow_left₀ (by linarith) (by linarith) _))⟩

theorem two_hits {P : Finset (E d)} {S : Set (E d)} {x y : E d}
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (hs : x ∈ S) (ht : y ∈ S) :
    2 ≤ count P S :=
  Finset.one_lt_card.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hs⟩,y,Finset.mem_filter.mpr ⟨hy,ht⟩,hne⟩

theorem benchmark {ι : Type} {F : Family d ι} {P : Finset (E d)} {i j : ι}
    (h : F.Best P i) (hj : 2 ≤ F.n P j) :
    2 * (F.cost i / F.cost j) ≤ (F.n P i : ℝ) := by
  rw [← mul_div_assoc, div_le_iff₀ (F.pos j)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (2:ℝ) ≤ F.n P j)
    (F.pos i).le).trans ((div_le_div_iff₀ (F.pos j) (F.pos i)).mp (h.2 j hj))

theorem benchmark_tie {ι : Type} {F : Family d ι} {P : Finset (E d)} {i j : ι}
    (h : F.Best P i) (hj : 2 ≤ F.n P j)
    (he : (F.n P i : ℝ) ≤ 2 * (F.cost i / F.cost j)) :
    F.Best P j ∧ F.n P j = 2 := by
  rw [← mul_div_assoc, le_div_iff₀ (F.pos j)] at he
  have h1 := (div_le_div_iff₀ (F.pos j) (F.pos i)).mp (h.2 j hj)
  have h2 := le_of_mul_le_mul_right (h1.trans he) (F.pos i)
  have hn : F.n P j = 2 := le_antisymm (by exact_mod_cast h2) hj
  refine ⟨⟨hj,fun k hk => (h.2 k hk).trans ?_⟩,hn⟩
  apply (div_le_div_iff₀ (F.pos i) (F.pos j)).mpr
  simpa [hn] using he

def unitVol (d : ℕ) := volume.real (ball (0 : E d) 1)
theorem unitVol_pos (d : ℕ) : 0 < unitVol d :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem ballVol (c : E d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball c r) = r^d * unitVol d := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume c hr,finrank_euclideanSpace,
    Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

def thick (S : Finset (E d)) (δ : ℝ) := ⋃ x ∈ S, ball x (δ/2)

theorem thick_vol {P S : Finset (E d)} {δ : ℝ} (h : Closest P δ) (sub : S ⊆ P) :
    volume.real (thick S δ) = S.card * ((δ/2)^d * unitVol d) := by
  have dis : (↑S : Set (E d)).PairwiseDisjoint (fun x => ball x (δ/2)) := by
    intro x hx y hy hn
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have a := mem_ball.mp hz
    have b := mem_ball.mp hz'
    linarith [h.sep x (sub hx) y (sub hy) hn,dist_triangle x z y,dist_comm x z]
  unfold thick
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)]
  simp [ballVol _ (half_pos h.pos)]

theorem packing {P : Finset (E d)} {δ R : ℝ} (h : Closest P δ)
    (c : E d) (hr : 0 < R) :
    (count P (closedBall c R) : ℝ) ≤ (1 + 2*R/δ)^d := by
  let S := hits P (closedBall c R)
  have sub : thick S δ ⊆ ball c (R+δ/2) := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp hz
    have a := mem_closedBall.mp (Finset.mem_filter.mp hx).2
    exact mem_ball.mpr (by linarith [mem_ball.mp hz,dist_triangle z x c])
  have hp := h.pos
  have hv := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  rw [thick_vol h (show S ⊆ P from Finset.filter_subset _ _),ballVol _ (by positivity),
      ← mul_assoc] at hv
  have hu := le_of_mul_le_mul_right hv (unitVol_pos d)
  rw [show 1+2*R/δ = (R+δ/2)/(δ/2) by field_simp; ring,div_pow]
  exact (le_div_iff₀ (by positivity : 0 < (δ/2)^d)).mpr hu
end Density
