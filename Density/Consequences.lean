module
public import Density.PrismOptimal
public import Density.RatioLimit
public import Density.PrimeInput
@[expose] public section
noncomputable section
open Real Metric MeasureTheory Filter Set
open scoped Classical Topology
namespace Density
set_option maxHeartbeats 1200000
open Sector Growth

theorem Sector.volume_ratio (d : ℕ) (hd : 2 ≤ d) :
    ((d:ℝ)+1)*unitVol (d+1) ≤ 2*d*unitVol d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases small : d ≤ 3
    · interval_cases d
      · rw [show 2+1=3 from rfl,Prism.volume_three,Plane.unit_area]
        push_cast; linarith
      · rw [show 3+1=2+2 from rfl,vol_step 2,Plane.unit_area,Prism.volume_three]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four Real.pi_pos.le]
    obtain ⟨n,rfl⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
    let _ : NeZero n := ⟨by omega⟩
    have h := ih n (by omega) (by omega)
    have b : unitVol (n+1) ≤ 2*unitVol n := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
      linarith [unitVol_pos n]
    rw [show n+2+1=n+1+2 from rfl,vol_step (n+1),vol_step n]
    push_cast
    rw [show (n:ℝ)+2+1=n+1+2 by ring]
    field_simp
    linarith

theorem PaperV.lemma_7 {d : ℕ} (hd : 2 ≤ d) {ι : Type} [Fintype ι] (v : ι → E (d+1))
    (u : ∀ i, ‖v i‖=1) {h : ℝ} (ph : 0 ≤ h) (hh : h < 1) :
    ∃ z : E (d+1), ‖z‖=1 ∧
      (Fintype.card ι:ℝ)/(2*d)*(√(1-h^2))^d ≤
        ((Finset.univ.filter (fun i => h ≤ inner ℝ z (v i))).card:ℝ) := by
  let r := √(1-h^2)
  have p : 0 < 1-h^2 := by nlinarith
  have rp : 0 < r := sqrt_pos.mpr p
  let count := fun z => (Finset.univ.filter (fun i => h ≤ inner ℝ z (v i))).card
  let T := {n | ∃ z, ‖z‖=1 ∧ count z=n}
  let e : E (d+1) := EuclideanSpace.single 0 (1:ℝ)
  have ne : T.Nonempty := ⟨_,e,by simp [e],rfl⟩
  have bd : BddAbove T := ⟨Fintype.card ι,by
    rintro _ ⟨z,_,rfl⟩; exact Finset.card_le_univ _⟩
  obtain ⟨z,uz,cz⟩ := Nat.sSup_mem ne bd
  have high (w) : (Finset.univ.filter (fun i => w ∈ cone (v i) h)).card ≤ sSup T := by
    by_cases eq : w=0
    · simp [eq,cone]
    have nw := norm_pos_iff.mpr eq
    have nz : ‖‖w‖⁻¹ • w‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nw),inv_mul_cancel₀ nw.ne']
    apply le_trans _ (le_csSup bd (show count (‖w‖⁻¹ • w) ∈ T from ⟨_,nz,rfl⟩))
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(axis ph (Finset.mem_filter.mp hi).2).2.le⟩
  have a := average v h (r^d*unitVol d/(d+1:ℝ)) (sSup T)
    (fun i => sector_lower (u i) ph rp (by unfold r; rw [sq_sqrt p.le]; ring)) high
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at a
  refine ⟨z,uz,?_⟩
  change (Fintype.card ι:ℝ)/(2*d)*r^d ≤ (count z:ℝ)
  rw [cz,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (unitVol_pos d)
  linarith [mul_le_mul_of_nonneg_left (volume_ratio d hd) (Nat.cast_nonneg (α := ℝ) (sSup T))]

variable {d : ℕ} [NeZero d]
theorem Growth.volume_order : V d true ≤ V d false := by
  have bd : BddAbove (⋃ C : Shape d, C.volumes false) := by
    refine ⟨unitVol d * (uniformL d:ℝ) / 2^(d+1),?_⟩
    rintro v hv
    obtain ⟨C,h⟩ := mem_iUnion.mp hv
    exact C.global_upper h
  apply csSup_le_csSup bd ⟨_,mem_iUnion.mpr ⟨disk d,((disk d).two_input true).2⟩⟩
  intro v hv
  obtain ⟨C,P,δ,q,h,u,e⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨C,P,δ,q,h,⟨u.1,by simp⟩,e⟩

theorem PaperIV.lemma_5_2 (P : Finset (E d)) (hm : 2 ≤ P.card)
    (norm : ∀ x ∈ P, ‖x‖^2 < 1/2) (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = 1) :
    ∃ C : Shape d, C.carrier=hull P ∧ Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧
      diam C.carrier=1 ∧ P.card ≤ C.K ∧ (P.card:ℝ)/2*volume.real (core P) ≤ sSup (C.volumes true) := by
  obtain ⟨C,e,cv,i,D,k⟩ := construction P hm norm sep
  refine ⟨C,e,cv,i,D,k,?_⟩
  have sub : core P ⊆ C.carrier := by
    rw [e]; exact subset_union_left.trans ((subset_convexHull ℝ _).trans subset_closure)
  rw [C.volume_suprema.1,Shape.a,D,one_pow,div_one]
  have l := mul_le_mul (Nat.cast_le.mpr k) (measureReal_mono (μ := volume) sub C.compact.measure_ne_top)
    measureReal_nonneg (Nat.cast_nonneg (α := ℝ) C.K)
  linarith

theorem PaperV.corollary_2 : ∀ᶠ d : ℕ in atTop,
    ((d:ℝ)+1)*(1-((d:ℝ)+1)*decay^d) ≤ 2^(d+1)*V d true/unitVol d ∧
    2^(d+1)*V d true/unitVol d ≤ 2^(d+1)*V d false/unitVol d ∧
    2^(d+1)*V d false/unitVol d ≤ SecondOrder.upper d := by
  filter_upwards [SecondOrder.corollary_bound true,SecondOrder.corollary_bound false,
    eventually_gt_atTop 0] with d a b p
  let _ : NeZero d := ⟨p.ne'⟩
  exact ⟨a.1,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left volume_order (by positivity))
    (unitVol_pos _).le,b.2⟩

theorem PaperV.tie_threshold (hd : 2 ≤ d) (gap : uniformK d < uniformL d) :
    Design.rho d (uniformL d) = threshold d (uniformL d) := by
  have lo := (Simplex.uniform_lower (d := d)).2
  have n : 3 ≤ uniformL d := by omega
  have m := Design.minimum (d := d) (m := uniformL d) (by omega)
  have two : (2:ℝ) ≤ uniformL d := by exact_mod_cast (show 2 ≤ uniformL d by omega)
  have p : 1 ≤ threshold d (uniformL d) := one_le_rpow (by linarith) (by positivity)
  apply le_antisymm (m.2 ⟨p,SecondOrder.witness d⟩)
  by_contra! lt
  obtain ⟨_,x,h⟩ := m.1
  exact gap.not_ge (strict_realization d hd _ n x (fun i j e =>
    ⟨(h i j e).1,(h i j e).2.trans_lt lt⟩))
end Density
