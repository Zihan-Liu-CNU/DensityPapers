module
public import Density.PlanarFinal

@[expose] public section
noncomputable section
namespace Density.PaperI

/-- The disk shape in dimension d is the closed unit ball. The equivalences
disk_region, disk_best, disk_n identify its K and L with the ball constants. -/
theorem theorem_1_4 (d : ℕ) [NeZero d] :
    2 ≤ (disk d).K ∧ (disk d).K ≤ (disk d).L ∧ (disk d).L ≤ cap d := by
  obtain ⟨a,b,c,e⟩ := (disk d).constants
  exact ⟨a,b,c.trans e⟩

theorem theorem_1_5 :
    ((disk 1).K = 2 ∧ (disk 1).L = 2) ∧
    ((disk 2).K = 3 ∧ (disk 2).L = 4) ∧
    (6 ≤ (disk 3).K ∧ (disk 3).K ≤ (disk 3).L ∧ (disk 3).L ≤ 113) :=
  ⟨Shape.line _,Plane.ball_constants,three_bounds⟩

theorem attainment_and_radius {d : ℕ} [NeZero d] (P : Finset (E d)) (hp : 2 ≤ P.card) :
    (∃ b, (balls d).VolumeBest P b) ∧
      ∀ δ, Closest P δ → ∀ b, (balls d).VolumeBest P b →
        b.r ≤ δ/(2*(rootTwo d-1)) ∧ (balls d).n P b ≤ cap d := by
  obtain ⟨b,hb⟩ := Balls.exists_best hp
  exact ⟨⟨b,(balls_volume_iff _ _).mpr hb⟩,fun _ h _ ht =>
    Balls.universal (NeZero.pos d) h ((balls_volume_iff _ _).mp ht)⟩
end Density.PaperI
