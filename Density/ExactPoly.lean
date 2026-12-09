module
public import Density.Raising
public import Density.Certificate
@[expose] public section
open scoped Classical
namespace Density.Exact
abbrev P := List ℚ
noncomputable def ev : P → ℝ → ℝ
  | [], _ => 0
  | a::p, t => a+t*ev p t
def add : P → P → P
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q
def mul : P → P → P
  | [],_ => []
  | a::p,q => add (q.map (a * ·)) (0::mul p q)
def diff : P → P
  | [] => []
  | _::p => add p (0::diff p)
def atOne (p : P) := p.sum
theorem plus (p q : P) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [ev,add]
  | cons a p ih =>
    cases q <;> simp [ev,add,ih]; ring
theorem scale (c : ℚ) (p : P) (x : ℝ) : ev (p.map (c * ·)) x = c*ev p x := by
  induction p <;> simp_all [ev]; ring
theorem times (p q : P) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p <;> simp_all [mul,ev,plus,scale]; ring
theorem value (p : P) : ev p 1 = (p.sum:ℝ) := by induction p <;> simp_all [ev]
theorem deriv (p : P) (x : ℝ) : HasDerivAt (ev p) (ev (diff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have h := ((hasDerivAt_id' x).fun_mul ih).const_add (a:ℝ)
    rw [diff,plus,ev]
    rw [show ev (a::p) = (fun y => (a:ℝ)+y*ev p y) by funext y; rw [ev]]
    simpa only [Rat.cast_zero,zero_add,one_mul] using h

def next (d k : ℕ) (p : P) : P :=
  let a : ℚ := d+k-2
  add (mul [0,a^2] p)
    (add (mul [d-2-2*a,0,1+2*a] (diff p)) (mul [0,-1,0,1] (diff (diff p))))
def zonal (d : ℕ) : ℕ → P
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
      simp only [next,plus,times,Zonal.raise,ev]
      push_cast
      ring
    rw [zonal,e]
    exact Zonal.raising ih (deriv _) (deriv _) _

/-- Eliminate one positive kernel at a time. No assumption on degrees,
leading coefficients, or the procedure used to propose the witness. -/
def strip (d : ℕ) : ℕ → P → Option ℚ
  | 0,p =>
    let c := p.headD 0
    if p.tail.all (· == 0) && decide (0 < c) then some c else none
  | k+1,p =>
    let q := zonal d (k+1)
    let c := p[k+1]?.getD 0 / q[k+1]?.getD 0
    if c < 0 then none else strip d k (add p (q.map (-c * ·)))

theorem zero_tail {p : P} (h : p.all (· == 0) = true) (x : ℝ) : ev p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [ev,h.1,ih h.2]

theorem sound {d k : ℕ} {p : P} {c : ℚ} (ok : strip d k p = some c)
    {ι : Type} [Fintype ι] (v : ι → E d) (u : ∀ i, ‖v i‖=1) :
    0 < (c:ℝ) ∧ (Fintype.card ι:ℝ)^2*c ≤ ∑ i, ∑ j, ev p (inner ℝ (v i) (v j)) := by
  induction k generalizing p with
  | zero =>
    simp only [strip,Bool.and_eq_true,decide_eq_true_eq] at ok
    split at ok
    · rename_i h
      obtain rfl := Option.some.inj ok
      have eq (x) : ev p x = (p.headD 0:ℝ) := by
        cases p with
        | nil => simp [ev]
        | cons a q => simp [ev,zero_tail (p := q) h.1]
      refine ⟨by exact_mod_cast h.2,?_⟩
      simp_rw [eq]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact le_of_eq (by ring)
    · contradiction
  | succ k ih =>
    simp only [strip] at ok
    split at ok
    · contradiction
    rename_i nn
    obtain ⟨pc,le⟩ := ih ok
    have b := (positive d (k+1)).nonneg v u
    have a := mul_nonneg (show 0 ≤ ((p[k+1]?.getD 0 / (zonal d (k+1))[k+1]?.getD 0 : ℚ):ℝ) by
      exact_mod_cast le_of_not_gt nn) b
    simp only [plus,scale,Rat.cast_neg,Finset.sum_add_distrib,← Finset.mul_sum] at le
    exact ⟨pc,by linarith⟩

def kernel (s : ℚ) (e : ℕ) (q : P) :=
  mul (mul [-s,1] (if e=0 then [1] else [1,1])) (mul q q)

theorem sign {s : ℚ} (e : ℕ) (q : P) {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ (s:ℝ)) :
    ev (kernel s e q) x ≤ 0 := by
  unfold kernel
  split <;> simp only [times,ev,Rat.cast_neg,Rat.cast_one,mul_zero,add_zero,mul_one]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sq_nonneg (ev q x))]
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      (mul_self_nonneg _)

/-- The Christoffel polynomial is just a candidate. Its derivation plays
no role in soundness. All its required properties are checked below. -/
def candidate (d k e : ℕ) (s : ℚ) : P := Id.run do
  let n := 2*k+1+e
  let m := Cert.moments d (2*n+4)
  let nu : Cert.Poly := Array.ofFn fun i : Fin (2*k+2) => m[i.val]! - m[i.val+1+e]!
  let some js := Cert.basis nu k | return []
  let mut q : Cert.Poly := #[]
  for (j,h) in js do q := Cert.add q (Cert.scale (Cert.val j s / h) j)
  return q.toList

def test (d k e : ℕ) (s N : ℚ) : Bool :=
  let f := kernel s e (candidate d k e s)
  match strip d (2*k+1+e) f with
  | none => false
  | some c => decide (f.sum < N*c)

theorem impossible {d k e : ℕ} {s N : ℚ} (ok : test d k e s N = true)
    {ι : Type} [Fintype ι] (v : ι → E d) (u : ∀ i, ‖v i‖=1)
    (off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ (s:ℝ))
    (need : (N:ℝ) ≤ Fintype.card ι) (pos : 0 < Fintype.card ι) : False := by
  let q := candidate d k e s
  let f := kernel s e q
  unfold test at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i c eq
  obtain ⟨pc,lower⟩ := sound eq v u
  have upper : ev f 1 < (N:ℝ)*c := by rw [value]; exact_mod_cast of_decide_eq_true ok
  have row (i) : ∑ j, ev f (inner ℝ (v i) (v j)) ≤ ev f 1 := by
    calc
      _ ≤ ∑ j, if i=j then ev f 1 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i=j
        · simp [h,u]
        · rw [ite_eq_right h]
          apply sign e q _ (off i j h)
          simpa [u] using (abs_le.mp (abs_real_inner_le_norm (v i) (v j))).1
      _ = _ := by simp
  have a := lower.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  have p : (0:ℝ) < Fintype.card ι := by exact_mod_cast pos
  linarith [mul_lt_mul_of_pos_left (upper.trans_le (mul_le_mul_of_nonneg_right need pc.le)) p]
end Density.Exact
