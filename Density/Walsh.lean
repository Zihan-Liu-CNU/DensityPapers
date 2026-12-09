module
public import Density.Block
@[expose] public section
noncomputable section
open Module Real Set
open scoped Classical
namespace Density.Design

theorem signs (n : ℕ) : ∃ (J : Type) (_ : Fintype J) (H : J → J → ℝ),
    Fintype.card J = 2^n ∧ (∀ i j, |H i j|=1) ∧
    ∀ k l, ∑ i, H i k*H i l = if k=l then (2:ℝ)^n else 0 := by
  induction n with
  | zero => exact ⟨Unit,inferInstance,fun _ _ => 1,by simp⟩
  | succ n ih =>
    obtain ⟨J,_,H,card,sg,ort⟩ := ih
    let F := fun i j : Bool × J => if i.1 && j.1 then -H i.2 j.2 else H i.2 j.2
    refine ⟨Bool × J,inferInstance,F,by simp [card,pow_succ,mul_comm],?_,?_⟩
    · intro i j; unfold F; split <;> simp [sg]
    rintro ⟨a,k⟩ ⟨b,l⟩
    cases a <;> cases b <;> by_cases e : k=l <;>
      simp [F,Fintype.sum_prod_type,Finset.sum_neg_distrib,ort,e,pow_succ] <;> ring

def exponent (q : ℕ) := Nat.find (show ∃ n : ℕ, q ≤ 2^n from ⟨q,Nat.lt_two_pow_self.le⟩)
def order (q : ℕ) := 2^exponent q
theorem order_range {q : ℕ} (h : 2 ≤ q) : q ≤ order q ∧ order q < 2*q := by
  let e : ∃ n : ℕ, q ≤ 2^n := ⟨q,Nat.lt_two_pow_self.le⟩
  change q ≤ 2^Nat.find e ∧ 2^Nat.find e < 2*q
  refine ⟨Nat.find_spec e,?_⟩
  cases a : Nat.find e with
  | zero => simp; omega
  | succ n =>
    have t := Nat.find_min e (show n < Nat.find e by omega)
    rw [pow_succ]; omega

variable {q t : ℕ}
def cop (q t : ℕ) := ∀ a : ℕ, 0 < a → a < t → a.Coprime q
def intercept (a : Fin t) (k : ZMod q × ZMod q) := k.2 - (a.val:ZMod q)*k.1
theorem unique_cross (co : cop q t) {a b : Fin t} (ne : a ≠ b)
    {k l : ZMod q × ZMod q} (u : intercept a k=intercept a l)
    (v : intercept b k=intercept b l) : k=l := by
  have unit (i j : Fin t) (h : j.val < i.val) : IsUnit ((i.val:ZMod q)-j.val) := by
    rw [← Nat.cast_sub h.le]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (co _ (by omega) (by omega))
  have e : IsUnit ((a.val:ZMod q)-b.val) := by
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => ne (Fin.ext h)) with h|h
    · simpa using (unit b a h).neg
    · exact unit a b h
  unfold intercept at u v
  have f : k.1=l.1 := e.mul_right_inj.mp (by linear_combination -u + v)
  rw [f] at u
  exact Prod.ext f (sub_left_inj.mp u)

theorem thin_sum {I : Type} [Fintype I] (g : I → ℝ) (B : ℝ) (bp : 0 ≤ B)
    (le : ∀ i, |g i| ≤ B) (one : ∀ i j, g i ≠ 0 → g j ≠ 0 → i=j) : |∑ i, g i| ≤ B := by
  by_cases e : ∀ i, g i = 0
  · simpa [e]
  push Not at e
  obtain ⟨i,hi⟩ := e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne =>
    by_contra fun h => ne (one j i h hi))]
  exact le i
end Density.Design
