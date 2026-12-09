module

public import Density.UnitShape

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Simplex
variable {d : ℕ} [NeZero d]

-- The d coordinate vectors and one point on the diagonal form a regular simplex.
def t (d : ℕ) := (1 - Real.sqrt (1+d)) / d
def apex (d : ℕ) : E d := WithLp.toLp 2 (fun _ => t d)
def point : Option (Fin d) → E d
  | none => apex d
  | some i => Witness.vertex (i,true)

theorem t_eq : (d:ℝ)*t d^2 = 1 + 2*t d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  unfold t
  field_simp
  linarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+d)]

theorem apex_norm : ‖apex d‖^2 = 1 + 2*t d := by
  rw [EuclideanSpace.norm_sq_eq,← t_eq]
  simp [apex,Real.norm_eq_abs,sq_abs]

theorem norm_le (i : Option (Fin d)) : ‖point i‖ ≤ 1 := by
  cases i with
  | some i => exact (Witness.norm_vertex _).le
  | none =>
    have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+d)
    have hn : t d ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith [Real.sqrt_nonneg (1+(d:ℝ))])) (Nat.cast_nonneg _)
    change ‖apex d‖ ≤ 1
    nlinarith [apex_norm (d := d)]

theorem apex_dist (i : Fin d) : dist (Witness.vertex (i,true)) (apex d)^2 = 2 := by
  rw [dist_eq_norm,norm_sub_sq_real,Witness.norm_vertex,apex_norm]
  have h : inner ℝ (Witness.vertex (i,true)) (apex d) = t d := by
    simp [Witness.vertex,apex,EuclideanSpace.inner_single_left]
  rw [h]
  ring

theorem sep {i j : Option (Fin d)} (hne : i ≠ j) : dist (point i) (point j) = Real.sqrt 2 := by
  have he : dist (point i) (point j)^2 = 2 := by
    cases i <;> cases j
    · contradiction
    · rw [dist_comm]; exact apex_dist _
    · exact apex_dist _
    · rename_i i j
      have h : i ≠ j := fun e => hne (congrArg some e)
      simpa [h,point] using Witness.distance (i,true) (j,true) (by simp [h])
  rw [← he,Real.sqrt_sq dist_nonneg]

def vertices (d : ℕ) := Finset.univ.image (@point d)
theorem card : (vertices d).card = d+1 := by
  have hi : Function.Injective (@point d) := by
    intro i j eq
    by_contra ne
    have h := sep ne
    rw [eq,dist_self] at h
    exact (by positivity : 0 < Real.sqrt 2).ne h
  simp [vertices,Finset.card_image_of_injective _ hi]

-- Adding a small central ball supplies positive volume without increasing
-- the diameter. This avoids any general-position or simplex-volume lemma.
def carrier (d : ℕ) : Set (E d) := (vertices d : Set (E d)) ∪ closedBall 0 (1/4)
omit [NeZero d] in
theorem compact : IsCompact (carrier d) :=
  (vertices d).finite_toSet.isCompact.union (isCompact_closedBall _ _)

def shape (d : ℕ) [NeZero d] : Shape d := shapeOfCompact (carrier d) compact (by
  have sub : ball (0:E d) (1/4) ⊆ carrier d := ball_subset_closedBall.trans subset_union_right
  exact (show 0 < volume.real (ball (0:E d) (1/4)) by
    rw [ballVol _ (by norm_num)]
    exact mul_pos (by positivity) (unitVol_pos d)).trans_le
    (measureReal_mono sub compact.measure_ne_top))

theorem diam_le : diam (carrier d) ≤ Real.sqrt 2 := by
  have hs : (5:ℝ)/4 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have bd (x : E d) (hx : x ∈ vertices d) : dist x 0 ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [dist_zero_right]
    exact norm_le i
  apply diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
  rintro x (hx|hx) y (hy|hy)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    by_cases h : i=j
    · subst j; rw [dist_self]; positivity
    · exact (sep h).le
  · linarith [bd x hx,mem_closedBall.mp hy,dist_triangle x 0 y,dist_comm 0 y]
  · linarith [bd y hy,mem_closedBall.mp hx,dist_triangle x 0 y,dist_comm 0 y]
  · linarith [mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle x 0 y,dist_comm 0 y]

theorem full {q : Copy d} (hq : (shape d).family.Best (vertices d) q) :
    (shape d).family.n (vertices d) q = d+1 := by
  let C := shape d
  let P := vertices d
  let j := asCopy (Witness.unit d)
  have hj : C.family.n P j = d+1 := by
    change (hits P (C.region j)).card = _
    rw [hits,Finset.filter_eq_self.mpr]
    · exact card
    · intro x hx
      exact ⟨x,Or.inl hx,by change (0:E d) + (1:ℝ) • x = x; simp⟩
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < (hits P (C.region q)).card from hq.1)
  obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hb⟩ := Finset.mem_filter.mp hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
  have h := C.span_le q ha hb
  rw [sep (fun e => ne (congrArg point e))] at h
  have hr : 1 ≤ q.r := by
    have le := h.trans (mul_le_mul_of_nonneg_left (diam_le (d := d)) q.pos.le)
    exact le_of_mul_le_mul_right (by simpa using le : 1 * Real.sqrt 2 ≤ q.r * Real.sqrt 2)
      (by positivity)
  have a := hq.2 j (hj.ge.trans' (by have := NeZero.pos d; omega))
  change (C.family.n P j:ℝ)/1^d ≤ (C.family.n P q:ℝ)/q.r^d at a
  rw [hj,one_pow,div_one,le_div_iff₀ (pow_pos q.pos _)] at a
  have lo := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (d+1)) (one_le_pow₀ hr)).trans a
  exact le_antisymm ((Finset.card_filter_le P (· ∈ C.region q)).trans card.le) (Nat.cast_le.mp lo)

theorem uniform_lower : d+1 ≤ uniformK d ∧ d+1 ≤ uniformL d := by
  have hp : 2 ≤ (vertices d).card := by rw [card]; have := NeZero.pos d; omega
  obtain ⟨δ,h⟩ := closest_exists hp
  obtain ⟨q,hq⟩ := (shape d).selected_exists true hp
  have bound (low : Bool) : BddAbove (uniformCounts d low) := by
    refine ⟨cap d,?_⟩
    intro n hn
    obtain ⟨B,_,_,_,hb,ht,rfl⟩ := mem_iUnion.mp hn
    exact (B.universal (Polar.euclidean d) (NeZero.pos d) hb ht.1).2
  exact ⟨le_csSup (bound true) (mem_iUnion.mpr ⟨shape d,_,δ,q,h,hq,full hq.1⟩),
    le_csSup (bound false) (mem_iUnion.mpr ⟨shape d,_,δ,q,h,⟨hq.1,by simp⟩,full hq.1⟩)⟩
end Density.Simplex
