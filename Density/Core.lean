module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def hits (P : Finset (E d)) (S : Set (E d)) := P.filter (· ∈ S)
def count (P : Finset (E d)) (S : Set (E d)) := (hits P S).card
structure Closest (P : Finset (E d)) (δ : ℝ) : Prop where
  pos : 0 < δ
  sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y
  attained : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = δ

theorem closest_exists {P : Finset (E d)} (h : 2 ≤ P.card) : ∃ δ, Closest P δ := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp h
  let T := (P ×ˢ P).filter (fun p => p.1 ≠ p.2)
  have ht : T.Nonempty := ⟨(x,y),by simp [T,hx,hy,hne]⟩
  obtain ⟨⟨u,v⟩,hu,hmin⟩ := T.exists_min_image (fun p => dist p.1 p.2) ht
  simp only [T,Finset.mem_filter,Finset.mem_product] at hu
  exact ⟨dist u v,dist_pos.mpr hu.2,fun a ha b hb hab =>
    hmin (a,b) (by simp [T,ha,hb,hab]),u,hu.1.1,v,hu.1.2,hu.2,rfl⟩

/-- Cost can be volume or any fixed positive multiple of it. -/
structure Family (d : ℕ) (ι : Type) where
  region : ι → Set (E d)
  cost : ι → ℝ
  pos : ∀ i, 0 < cost i

namespace Family
variable {ι : Type} (F : Family d ι) (P : Finset (E d))
def n (i : ι) := count P (F.region i)
def score (i : ι) := (F.n P i : ℝ) / F.cost i
def Best (i : ι) := 2 ≤ F.n P i ∧ ∀ j, 2 ≤ F.n P j → F.score P j ≤ F.score P i

theorem min_cost {i j : ι} (hi : F.Best P i)
    (h : hits P (F.region i) ⊆ hits P (F.region j)) : F.cost i ≤ F.cost j := by
  have hn : F.n P i ≤ F.n P j := Finset.card_le_card h
  have hs := (div_le_div_iff₀ (F.pos j) (F.pos i)).mp (hi.2 j (hi.1.trans hn))
  have hp : 0 < (F.n P i : ℝ) := by exact_mod_cast (show 0 < F.n P i from lt_of_lt_of_le (by decide) hi.1)
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hn) (F.pos i).le).trans hs) hp

/-- Finite reduction, valid even for an infinite family of candidate sets. -/
theorem exists_best (feas : ∃ i, 2 ≤ F.n P i)
    (compact_step : ∀ S : Finset (E d), 2 ≤ S.card → (∃ i, ↑S ⊆ F.region i) →
      ∃ i, ↑S ⊆ F.region i ∧ ∀ j, ↑S ⊆ F.region j → F.cost i ≤ F.cost j) :
    ∃ i, F.Best P i := by
  let T := P.powerset.filter fun S => 2 ≤ S.card ∧ ∃ i, ↑S ⊆ F.region i
  have mem (i) (hi : 2 ≤ F.n P i) : hits P (F.region i) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      hi,i,fun _ hx => (Finset.mem_filter.mp hx).2⟩
  obtain ⟨i,hi⟩ := feas
  have step (S) (hS : S ∈ T) := compact_step S (Finset.mem_filter.mp hS).2.1
    (Finset.mem_filter.mp hS).2.2
  choose f hf hg using step
  have hc (S) (hS : S ∈ T) : S.card ≤ F.n P (f S hS) := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hx,hf S hS hx⟩
  obtain ⟨s,_,hm⟩ := T.attach.exists_max_image (fun t => F.score P (f t.1 t.2))
    ⟨⟨_,mem i hi⟩,Finset.mem_attach _ _⟩
  refine ⟨f s.1 s.2,(Finset.mem_filter.mp s.2).2.1.trans (hc _ _),fun j hj => ?_⟩
  let t : {S // S ∈ T} := ⟨_,mem j hj⟩
  apply le_trans _ (hm t (Finset.mem_attach _ _))
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hc t.1 t.2)) (F.pos _) (hg t.1 t.2 j
    (fun _ hx => (Finset.mem_filter.mp hx).2))
end Family
end Density
