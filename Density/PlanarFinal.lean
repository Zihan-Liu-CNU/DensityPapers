module

public import Density.Intervals
public import Density.PlanarTests

@[expose] public section

/-! Planar results using the seven kernel-checked grid certificates. -/
namespace Density.Plane
open Set
noncomputable section

theorem ball_constants : (disk 2).K = 3 ∧ (disk 2).L = 4 := disk_exact Grid.verified
theorem shape_constants : uniformK 2 = 3 ∧ uniformL 2 = 4 := uniform_exact Grid.verified

theorem planar_copies (C : Shape 2) (P : Finset (E 2)) (hp : 2 ≤ P.card) :
    (∀ q, C.family.VolumeBest P q → C.family.n P q ≤ 4) ∧
    (∃ q, C.family.VolumeBest P q ∧ C.family.n P q ≤ 3) := by
  obtain ⟨δ,h⟩ := closest_exists hp
  obtain ⟨q,hq⟩ := C.selected_exists true hp
  exact ⟨fun j hj => at_most_four C Grid.verified h ((C.volume_iff _ _).mp hj),
    q,(C.volume_iff _ _).mpr hq.1,at_most_three C Grid.verified h hq⟩

theorem area_constants :
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes true))) (3*Real.pi/8) ∧
    IsGreatest (range (fun C : Shape 2 => sSup (C.volumes false))) (Real.pi/2) :=
  volume_values Grid.verified

theorem area_intervals :
    attainable true = Ioo 0 (3*Real.pi/8) ∧ attainable false = Ioc 0 (Real.pi/2) :=
  intervals Grid.verified
end
end Density.Plane
