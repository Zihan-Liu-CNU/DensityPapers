module

public import Density.Table

@[expose] public section

/-! Paper II, Appendix A. Coefficients are in ascending order.
This executable checks the arithmetic in the printed table. Its result concerns
the checker. ExactPoly, Checks and Bridge link a second evaluator to geometry. -/
namespace Density.Cert
abbrev Poly := Array Rat
def add (p q : Poly) : Poly :=
  Array.ofFn fun i : Fin (max p.size q.size) => p[i.val]?.getD 0 + q[i.val]?.getD 0
def scale (a : Rat) (p : Poly) : Poly := p.map (a * ·)
def mul (p q : Poly) : Poly := Id.run do
  let mut r := Array.replicate (p.size + q.size - 1) (0 : Rat)
  for i in [:p.size] do
    for j in [:q.size] do
      r := r.set! (i+j) (r[i+j]! + p[i]! * q[j]!)
  return r
def val (p : Poly) (s : Rat) := p.foldr (fun a r => a + s*r) 0

def moments (d n : Nat) : Poly := Id.run do
  let mut m : Poly := #[1,0]
  for i in [2:n+1] do
    m := m.push (if i%2 == 1 then 0 else m[i-2]! * (↑(i-1) : Rat) / ↑(d+i-2))
  return m

def integral (m p : Poly) (shift : Nat := 0) : Rat := Id.run do
  let mut v := 0
  for i in [:p.size] do v := v + p[i]! * m[i+shift]!
  return v

-- Monic three-term recurrence (16). Reject a nonpositive squared norm.
def basis (m : Poly) (n : Nat) : Option (Array (Poly × Rat)) := do
  let mut out := #[]
  let mut prev : Poly := #[]
  let mut hp : Rat := 1
  let mut p : Poly := #[1]
  for _ in [:n+1] do
    let pp := mul p p
    let h := integral m pp
    if h ≤ 0 then return ← none
    out := out.push (p,h)
    let next := add (mul #[-(integral m pp 1)/h,1] p) (scale (-h/hp) prev)
    prev := p
    hp := h
    p := next
  return out

def polynomialTest (d k e : Nat) (s N : Rat) : Bool := Id.run do
  if e > 1 then return false
  let n := 2*k+1+e
  let m := moments d (2*n+4)
  let nu : Poly := Array.ofFn fun i : Fin (2*k+2) => m[i.val]! - m[i.val+1+e]!
  let some js := basis nu k | return false
  let some ps := basis m n | return false
  let mut q : Poly := #[]
  for (j,h) in js do q := add q (scale (val j s / h) j)
  let f := mul (mul #[-s,1] (if e == 0 then #[1] else #[1,1])) (mul q q)
  let mut rem := f
  for i in [:n] do
    let c := rem[n-i]!
    if c < 0 then return false
    rem := add rem (scale (-c) ps[n-i]!.1)
  let c0 := rem[0]!
  return rem == (#[c0] ++ Array.replicate n 0) && decide (0 < c0 ∧ val f 1 < N*c0)

def cell (d : Nat) (a b : Rat) (spec : Option (Nat × Nat)) : Bool :=
  let M : Rat := max (if d == 4 then 9 else 3) (↑(2*(2*a)^d : Rat).ceil)
  let I := if b < 1 then 0 else max 1 (2*(2*(b-1/b))^d)
  decide (a < b) && match spec with
    | none => decide (2*(2*b)^d < M ∨ (2*a+1)^d < 2*(2*a)^d)
    | some (k,e) => polynomialTest d k e (1-1/(2*b^2)) (M-I)

def column (d : Nat) (xs : List (Rat × Option (Nat × Nat))) : Bool := Id.run do
  let mut a : Rat := 1/2
  for (b,spec) in xs do
    if !(cell d a b spec) then return false
    a := b
  return a == 3

def checkAll : Bool :=
  table.map Prod.fst == List.range' 4 8 &&
  table.all (fun (d,xs) => column d xs) &&
  table.map (fun x => x.2.length) == [39,46,32,28,25,22,21,21]

end Density.Cert
