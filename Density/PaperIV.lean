module
public import Density.PaperI
public import Density.Diameters
public import Density.PaperII

@[expose] public section
noncomputable section
open Set
namespace Density.PaperIV

theorem theorem_1_4 {d : ℕ} [NeZero d] (C : Shape d) :
    sSup (C.volumes true) = C.a*C.K/2 ∧
    sSup (C.volumes false) = C.a*C.L/2 ∧
    sSup (C.volumes false) ∈ C.volumes false ∧
    (sSup (C.volumes true) ∈ C.volumes true ↔ C.K = 2) ∧
    IsLeast (C.volumes false) C.a := by
  rw [C.volume_suprema.1,C.volume_suprema.2]
  exact ⟨rfl,rfl,C.volume_theorem.2.1.1,C.volume_theorem.2.2⟩

theorem theorem_1_5_values :
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes true))) (3*Real.pi/8) ∧
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes false))) (Real.pi/2) ∧
    Plane.attainable true = Ioo 0 (3*Real.pi/8) ∧ Plane.attainable false = Ioc 0 (Real.pi/2) :=
  ⟨Plane.area_constants.1,Plane.area_constants.2,Plane.area_intervals⟩

/-- Uniqueness direction, proved by PaperIV.only_disks in Unique. -/
def OnlyDisks : Prop :=
  ∀ C : Shape 2, sSup (C.volumes true) = 3*Real.pi/8 ∨ sSup (C.volumes false) = Real.pi/2 →
    ∃ c r, 0 < r ∧ C.carrier = Metric.closedBall c r

def multipliers (d : ℕ) : ℝ × ℝ :=
  if d = 2 then (3/2,2) else if d = 3 then (3,3) else if d = 4 then (1,4) else (1,1)

theorem theorem_1_6_of_counts (three : PaperII.ThreeUpper) (large : ∀ d, 4 ≤ d → Sharp.LargeCase d)
    (d : ℕ) [NeZero d] :
    sSup ((disk d).volumes true) = unitVol d / 2^d * (multipliers d).1 ∧
    sSup ((disk d).volumes false) = unitVol d / 2^d * (multipliers d).2 ∧
    (sSup ((disk d).volumes true) ∈ (disk d).volumes true ↔ d ≠ 2 ∧ d ≠ 3) := by
  obtain ⟨t,f,g⟩ := PaperII.counts_of_estimates three large
  have o := Shape.line (disk 1)
  have p := Plane.ball_constants
  have att := (theorem_1_4 (disk d)).2.2.2.1
  rw [att,(disk d).volume_suprema.1,(disk d).volume_suprema.2,disk_a]
  by_cases hd : 5 ≤ d
  · obtain ⟨a,b⟩ := g d hd
    simp [multipliers,a,b,show d ≠ 2 by omega,show d ≠ 3 by omega,show d ≠ 4 by omega]
  · have hp := NeZero.pos d
    interval_cases d <;> norm_num [multipliers,o.1,o.2,p.1,p.2,t.1,t.2,f.1,f.2] <;>
      (try constructor) <;> ring
end Density.PaperIV
