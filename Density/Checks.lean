module
public import Density.CertifiedTest
@[expose] public section
namespace Density.Exact

def floorCount (d : ℕ) : ℕ := if d=4 then 9 else 3
def M (d : ℕ) (a : ℚ) : ℕ := max (floorCount d) ⌈2*(2*a)^d⌉₊
def I (d : ℕ) (b : ℚ) := if b < 1 then 0 else max 1 (2*(2*(b-1/b))^d)
def cell (d : ℕ) (a b : ℚ) (spec : Option (ℕ × ℕ)) : Bool :=
  decide (0 < a ∧ a < b) && match spec with
    | none => decide (2*(2*b)^d < M d a ∨ (2*a+1)^d < 2*(2*a)^d)
    | some (k,e) => decide (0 < (M d a:ℚ) - I d b) && IntPoly.test d k e (1-1/(2*b^2)) (M d a - I d b)
abbrev Row := ℚ × Option (ℕ × ℕ)
def column (d : ℕ) : ℚ → List Row → Bool
  | a,[] => decide (3 ≤ a)
  | a,(b,w)::xs => cell d a b w && column d b xs
def checked (d : ℕ) := Cert.table.any (fun t => decide (t.1=d) && column d (1/2) t.2)
def rad (i : ℕ) : ℚ := (i+1:ℕ)/200
def wt (i : ℕ) := 2*((rad (i+1))^2-(rad i)^2)
def mass (d : ℕ) := (List.range 140).foldr (fun i a => wt i * rad i ^ d + a) (0:ℚ)
def radiusCheck (d : ℕ) := decide ((3+71/100:ℚ)^d < 2*6^d*mass d)
end Density.Exact
