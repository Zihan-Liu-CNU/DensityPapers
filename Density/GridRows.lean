module
public import Density.Grid

@[expose] public section
namespace Density.Grid.Bits

/-- Distances between two cells only depend on the absolute coordinate
differences. Natural subtraction truncates at zero, as required by low. -/
def compatible (m n x y : ℕ) : Bool :=
  decide ((x-2)^2 + (y-2)^2 ≤ (2*n)^2 ∧
    2*(2*n)^2 ≤ m*((x+2)^2 + (y+2)^2))

def edge (m n : ℕ) (a b : Cell) :=
  compatible m n (a.1-b.1).natAbs (a.2-b.2).natAbs

theorem edge_eq (m n : ℕ) : edge m n = ok m n 2 := by
  funext a b
  have lo (x : ℤ) : ((x.natAbs - 2 : ℕ) : ℤ) = max 0 (|x|-2) := by
    rw [← Int.natCast_natAbs]
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [edge,compatible,ok,decide_eq_true_eq,low,high]
  have eq (x y : ℕ) : x ≤ y ↔ (x:ℤ) ≤ y := by omega
  rw [eq,eq]
  push_cast
  simp only [lo]
  exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩

/-- Check one block of rows at a time while using the same column order. -/
def block (m n : ℕ) (cols part : List Cell) :=
  part.map fun a => encode (cols.map (edge m n a))

theorem block_append (m n : ℕ) (cols a b : List Cell) :
    block m n cols (a ++ b) = block m n cols a ++ block m n cols b :=
  List.map_append

theorem rows_eq (m n : ℕ) (l : List Cell) :
    rows (ok m n 2) l = block m n l l := by
  rw [← edge_eq]; rfl

end Density.Grid.Bits
