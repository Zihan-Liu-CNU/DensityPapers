module
public import Density.Asymptotics
public import Density.Diameters
public import Density.Moments
public import Density.VolumeConsequences

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Density.PaperV

def excess (d : ℕ) : Set ℝ :=
  {e | ∃ (C : Shape d) (P : Finset (E d)) (δ : ℝ) (q : Copy d) (x y : E d),
    Closest P δ ∧ C.family.Best P q ∧ x ∈ hits P (C.region q) ∧
    y ∈ hits P (C.region q) ∧ x ≠ y ∧ dist x y / δ - 1 = e}

theorem excess_upper (d : ℕ) [NeZero d] :
    threshold d (uniformL d) - 1 ∈ upperBounds (excess d) := by
  rintro _ ⟨C,P,δ,q,x,y,h,hq,hx,hy,ne,rfl⟩
  obtain ⟨_,a,b⟩ := C.near_theorem h ((C.volume_iff P q).mpr hq) hx hy ne
  exact sub_le_sub_right (a.trans b) 1

-- These propositions are proved in Excess and LinearLimit.
def ExactExcess : Prop := ∀ d [NeZero d], IsLUB (excess d) (threshold d (uniformL d)-1)
def StrictRealization : Prop :=
  ∀ d [NeZero d], 2 ≤ d → ∀ m, 3 ≤ m → ∀ x : Fin m → E d,
    (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) < threshold d m) →
    m ≤ uniformK d

def VolumeAsymptotics : Prop :=
  ∀ low : Bool, Tendsto (fun d : ℕ =>
    sSup (⋃ C : Shape d, C.volumes low) / ((d:ℝ)*unitVol d / 2^(d+1))) atTop (𝓝 1)

theorem maximum_count (d : ℕ) [NeZero d] (low : Bool) :
    IsGreatest (uniformCounts d low) (sSup (uniformCounts d low)) := by
  have ne : (uniformCounts d low).Nonempty :=
    ⟨2,mem_iUnion.mpr ⟨disk d,((disk d).two_input low).1⟩⟩
  have hb : BddAbove (uniformCounts d low) := by
    refine ⟨cap d,?_⟩
    intro n hn
    obtain ⟨C,_,_,_,h,hq,rfl⟩ := mem_iUnion.mp hn
    exact (C.universal (Polar.euclidean d) (NeZero.pos d) h hq.1).2
  exact ⟨Nat.sSup_mem ne hb,fun _ h => le_csSup hb h⟩

/-- Sharpness for the diameter of a copy. The excess of distances of actual
enclosed pairs is proved separately in PaperV.exact_excess. -/
theorem diameter_maximum (d : ℕ) [NeZero d] :
    IsGreatest (⋃ C : Shape d, C.diameters false) (threshold d (uniformL d)) := by
  obtain ⟨C,hm⟩ := mem_iUnion.mp (maximum_count d false).1
  have eq : C.L = uniformL d :=
    le_antisymm C.constants.2.2.1 (le_csSup (C.bounded false) hm)
  constructor
  · rw [← eq]
    exact mem_iUnion.mpr ⟨C,C.diameter_attainment.1⟩
  · intro v hv
    obtain ⟨B,_,_,_,h,hq,rfl⟩ := mem_iUnion.mp hv
    exact B.uniform_near (NeZero.pos d) (Shape.uniform_bound (NeZero.pos d) (Polar.euclidean d)) h hq.1

def strictCounts (d : ℕ) : Set ℕ :=
  {m | 3 ≤ m ∧ ∃ x : Fin m → E d, ∀ i j, i ≠ j →
    1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) < threshold d m}

theorem strict_necessary (d : ℕ) [NeZero d] (hd : 2 ≤ d) : uniformK d ∈ strictCounts d := by
  have hm : 3 ≤ uniformK d := le_trans (by omega) (Simplex.uniform_lower (d := d)).1
  obtain ⟨C,P,δ,q,h,hq,eq⟩ := mem_iUnion.mp (maximum_count d true).1
  change C.family.n P q = uniformK d at eq
  refine ⟨hm,?_⟩
  rw [← eq]
  have ht := C.strict_threshold (NeZero.pos d) h hq (by omega)
  let S := hits P (C.region q)
  let e : Fin (C.family.n P q) ≃ ↥S := S.equivFin.symm
  refine ⟨fun i => δ⁻¹ • (e i).val,fun i j hij => ?_⟩
  have ne : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he))
  obtain ⟨a,b,_⟩ := C.near (NeZero.pos d) h hq.1 (e i).property (e j).property ne
  rw [C.diam_region] at b
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),inv_mul_eq_div]
  exact ⟨a,b.trans_lt ht⟩

theorem proposition_5_of_realization (realize : StrictRealization) (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    IsGreatest (strictCounts d) (uniformK d) := by
  refine ⟨strict_necessary d hd,?_⟩
  rintro m ⟨hm,x,hx⟩
  exact realize d hd m hm x hx
end Density.PaperV
