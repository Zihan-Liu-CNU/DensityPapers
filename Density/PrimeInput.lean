module
public import Density.Expansion
@[expose] public section
noncomputable section
open Filter Real Set
open scoped Classical
namespace Density.SecondOrder
/-- The eventual bound needed from the strict limsup inequality (12).
The quantifier over intermediate primes expresses consecutiveness. -/
def Gap12 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ γ < 21/25 ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ q : ℕ, q.Prime → p < q → (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
      (q:ℝ)-p ≤ γ*√(p:ℝ)*log p

theorem prime_window_of_gap (h : Gap12) : PrimeWindow := by
  obtain ⟨g,gp,gl,a⟩ := h
  obtain ⟨N,hn⟩ := eventually_atTop.1 a
  obtain ⟨b,nb,bp⟩ := Nat.exists_infinite_primes N
  refine ⟨g,gp,gl,?_⟩
  filter_upwards [eventually_ge_atTop (b:ℝ)] with z hz
  let p := Nat.findGreatest Nat.Prime ⌊z⌋₊
  have pr : p.Prime := Nat.findGreatest_spec (Nat.le_floor hz) bp
  have lo : b ≤ p := Nat.le_findGreatest (Nat.le_floor hz) bp
  have hi : (p:ℝ) ≤ z := (Nat.cast_le.mpr (Nat.findGreatest_le _)).trans
    (Nat.floor_le ((Nat.cast_nonneg b).trans hz))
  have ex : ∃ q : ℕ, q.Prime ∧ p < q := by
    obtain ⟨q,l,r⟩ := Nat.exists_infinite_primes (p+1); exact ⟨q,r,l⟩
  let q := Nat.find ex
  have e : q.Prime ∧ p < q := Nat.find_spec ex
  have lt : z < q := lt_of_not_ge fun l => e.2.not_ge (Nat.le_findGreatest (Nat.le_floor l) e.1)
  have bound := hn p (nb.trans lo) pr q e.1 e.2 (fun r hr l => Nat.find_min' ex ⟨hr,l⟩)
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast pr.one_lt.le
  have lp := log_nonneg pp
  refine ⟨p,pr,hi,(sub_le_sub_right lt.le _).trans (bound.trans ?_)⟩
  gcongr

theorem quantitative_of_gap (h : Gap12) : Quantitative :=
  quantitative_of_prime_window (prime_window_of_gap h)
end Density.SecondOrder
