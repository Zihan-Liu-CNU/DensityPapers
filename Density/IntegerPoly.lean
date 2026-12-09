module
public import Density.ExactPoly

@[expose] public section
namespace Density.IntPoly
abbrev Poly := List ℤ

noncomputable def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * ev p x

def add : Poly → Poly → Poly
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q
def scale (a : ℤ) (p : Poly) := p.map (a * ·)
def mul : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => add (scale a q) (0::mul p q)
def diff : Poly → Poly
  | [] => []
  | _::p => add p (0::diff p)

-- Drop high zero coefficients after differentiation and multiplication.
def trim : Poly → Poly
  | [] => []
  | a::p =>
    let q := trim p
    if a == 0 && q.isEmpty then [] else a::q

theorem plus (p q : Poly) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [ev,add]
  | cons a p ih =>
    cases q <;> simp [ev,add,ih]; ring

theorem scaled (a : ℤ) (p : Poly) (x : ℝ) : ev (scale a p) x = a * ev p x := by
  induction p <;> simp_all [ev,scale]; ring

theorem times (p q : Poly) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p <;> simp_all [mul,ev,plus,scaled]; ring

@[simp] theorem trimmed (p : Poly) (x : ℝ) : ev (trim p) x = ev p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    split
    · rename_i h
      simp at h
      rw [ev,ev,← ih,h.1,h.2]
      simp [ev]
    · simp [ev,ih]

theorem at_one (p : Poly) : ev p 1 = (p.sum:ℝ) := by induction p <;> simp_all [ev]

theorem deriv (p : Poly) (x : ℝ) : HasDerivAt (ev p) (ev (diff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have h := ((hasDerivAt_id' x).fun_mul ih).const_add (a:ℝ)
    rw [diff,plus,ev]
    rw [show ev (a::p) = (fun y => (a:ℝ)+y*ev p y) by funext y; rw [ev]]
    simpa only [Int.cast_zero,zero_add,one_mul] using h

def next (d k : ℕ) (p : Poly) :=
  let a : ℤ := d+k-2
  trim (add (mul [0,a^2] p)
    (add (mul [d-2-2*a,0,1+2*a] (diff p)) (mul [0,-1,0,1] (diff (diff p)))))

def zonal (d : ℕ) : ℕ → Poly
  | 0 => [1]
  | k+1 => next d k (zonal d k)

theorem positive (d k : ℕ) : Zonal.Kernel d (ev (zonal d k)) := by
  induction k with
  | zero =>
    rw [show ev (zonal d 0) = fun _ => 1 by funext x; simp [zonal,ev]]
    exact Zonal.constant _
  | succ k ih =>
    let p := zonal d k
    have e : ev (next d k p) = Zonal.raise d ((d:ℝ)+k-2) (ev p) (ev (diff p)) (ev (diff (diff p))) := by
      funext x
      simp only [next,trimmed,plus,times,Zonal.raise,ev]
      push_cast
      ring
    rw [zonal,e]
    exact Zonal.raising ih (deriv _) (deriv _) _

-- Natural weights ensure that every term has a nonnegative double sum.
def mix (d : ℕ) : ℕ → List ℕ → Poly
  | _,[] => []
  | j,c::cs => add (scale c (zonal d j)) (mix d (j+1) cs)

variable {ι : Type} [Fintype ι] {d : ℕ}
theorem mix_nonneg (v : ι → E d) (u : ∀ i, ‖v i‖=1) (cs : List ℕ) (j : ℕ) :
    0 ≤ ∑ i, ∑ k, ev (mix d j cs) (inner ℝ (v i) (v k)) := by
  induction cs generalizing j with
  | nil => simp [mix,ev]
  | cons c cs ih =>
    simp only [mix,plus,scaled,Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (by positivity) ((positive d j).nonneg v u)) (ih _)

structure Witness where
  q : Poly
  multiplier : ℕ
  constant : ℕ
  weights : List ℕ

def polynomial (s : ℚ) (e : ℕ) (w : Witness) :=
  scale w.multiplier (mul (mul [-s.num,s.den] (if e=0 then [1] else [1,1])) (mul w.q w.q))

def valid (d k e : ℕ) (s N : ℚ) (w : Witness) : Bool :=
  let p := polynomial s e w
  w.q.length == k+1 && decide (0 < w.constant) &&
    (trim p == trim (add [w.constant] (mix d 1 w.weights))) &&
    decide ((p.sum : ℚ) < N*w.constant)

theorem sign (s : ℚ) (e : ℕ) (w : Witness) {x : ℝ}
    (lo : -1 ≤ x) (hi : x ≤ (s:ℝ)) : ev (polynomial s e w) x ≤ 0 := by
  have den : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
  have t : -(s.num:ℝ) + x*s.den ≤ 0 := by
    rw [Rat.cast_def] at hi
    linarith [(le_div_iff₀ den).mp hi]
  unfold polynomial
  rw [scaled,times,times,times]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply mul_nonpos_of_nonpos_of_nonneg _ (mul_self_nonneg _)
  apply mul_nonpos_of_nonpos_of_nonneg
  · simpa [ev] using t
  · split <;> simp [ev]; linarith

/-- Only the integer identity, the sign of the factored polynomial, and the
strict bound at 1 enter the proof. The witness generator is outside the proof. -/
theorem impossible {k e : ℕ} {s N : ℚ} {w : Witness} (h : valid d k e s N w = true)
    (v : ι → E d) (u : ∀ i, ‖v i‖=1)
    (off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ (s:ℝ))
    (need : (N:ℝ) ≤ Fintype.card ι) (pos : 0 < Fintype.card ι) : False := by
  classical
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,pc⟩,eq⟩,bound⟩ := h
  let p := polynomial s e w
  have identity (x : ℝ) : ev p x = w.constant + ev (mix d 1 w.weights) x := by
    have t := congrArg (fun a => ev a x) eq
    simpa [plus,ev,p] using t
  have lower : (Fintype.card ι:ℝ)^2*w.constant ≤ ∑ i, ∑ j, ev p (inner ℝ (v i) (v j)) := by
    simp_rw [identity,Finset.sum_add_distrib]
    have z := mix_nonneg v u w.weights 1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith
  have upper : ev p 1 < (N:ℝ)*w.constant := by rw [at_one]; unfold p; exact_mod_cast bound
  have row (i : ι) : ∑ j, ev p (inner ℝ (v i) (v j)) ≤ ev p 1 := by
    calc
      _ ≤ ∑ j, if i=j then ev p 1 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases ne : i=j
        · simp [ne,u]
        · rw [ite_eq_right ne]
          apply sign s e w _ (off i j ne)
          simpa [u] using (abs_le.mp (abs_real_inner_le_norm (v i) (v j))).1
      _ = _ := by simp
  have a := lower.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  have cp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast pos
  linarith [mul_lt_mul_of_pos_left (upper.trans_le
    (mul_le_mul_of_nonneg_right need (Nat.cast_nonneg _))) cp]
end Density.IntPoly
