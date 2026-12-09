module
public import Density.WitnessData
@[expose] public section
namespace Density.IntPoly

/-- The lookup supplies data only. The full identity is checked at the actual
threshold and count used by the geometric proof. -/
def lookup (d : ℕ) (s : ℚ) : Option Witness :=
  ((data d).find? fun z => z.1 == s.num && z.2.1 == s.den).map (·.2.2)

def test (d k e : ℕ) (s N : ℚ) : Bool :=
  match lookup d s with
  | none => false
  | some w => valid d k e s N w

theorem test_sound {d k e : ℕ} {s N : ℚ} (h : test d k e s N = true)
    {ι : Type} [Fintype ι] (v : ι → E d) (u : ∀ i, ‖v i‖=1)
    (off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ (s:ℝ))
    (need : (N:ℝ) ≤ Fintype.card ι) (pos : 0 < Fintype.card ι) : False := by
  unfold test at h
  split at h
  · contradiction
  · exact impossible h v u off need pos

end Density.IntPoly
