module
public import Density.Equivalences
public import Density.Square
public import Density.Comparison
public import Density.PaperIII

@[expose] public section
noncomputable section
open Set Filter Real Asymptotics
open scoped Topology

namespace Density.PaperIV
theorem theorem_1_5 :
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes true))) (3*Real.pi/8) ∧
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes false))) (Real.pi/2) ∧
    Plane.attainable true = Ioo 0 (3*Real.pi/8) ∧ Plane.attainable false = Ioc 0 (Real.pi/2) ∧
    OnlyDisks ∧ ∀ (C : Shape 2) (low : Bool),
      sSup (C.volumes low) = (if low then 3*Real.pi/8 else Real.pi/2) ↔
        ∃ c r, 0 < r ∧ C.carrier=Metric.closedBall c r := by
  obtain ⟨a,b,c,d⟩ := theorem_1_5_values
  exact ⟨a,b,c,d,only_disks,disk_iff⟩
end Density.PaperIV

namespace Density.PaperV
open SecondOrder
/-- Only the quantitative lower bound uses the external prime-gap estimate.
See sharp_upper and both_limits for the independent proofs. -/
theorem theorem_1 (gap : Gap12) :
    (∀ᶠ d : ℕ in atTop, lower d ≤ uniformK d ∧ uniformK d ≤ uniformL d ∧
      (uniformL d:ℝ) ≤ upper d) ∧
    Tendsto (fun d : ℕ => ((uniformK d:ℝ)-d)/log d^2) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => ((uniformL d:ℝ)-d)/log d^2) atTop (𝓝 1) := by
  refine ⟨?_,both_limits⟩
  filter_upwards [quantitative_of_gap gap,eventually_gt_atTop 0] with d h hd
  let _ : NeZero d := ⟨hd.ne'⟩
  exact ⟨h.1,ordered d,h.2⟩

/-- The sharp identity and both first-order limits are independent of (12).
The final Big-O estimate below uses (12). See second_coefficient for the
unconditional second-order limit. -/
theorem theorem_3 (gap : Gap12) :
    ExactExcess ∧
    Tendsto (fun d : ℕ => Emax d/(log d/d)) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => Econv d/(log d/d)) atTop (𝓝 1) ∧
    (fun d : ℕ => Emax d-ell d/d-3*ell d^2/(2*d^2)) =O[atTop]
      (fun d => ell d^(3/2:ℝ)*log (ell d)/d^2) :=
  ⟨exact_excess,first_order,convex_first_order,expansion_of_prime_window (prime_window_of_gap gap)⟩
end Density.PaperV
