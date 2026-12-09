module

public import Density.Triangle
public import Density.GridGeometry

@[expose] public section

noncomputable section
open Metric Set
open scoped Classical
namespace Density.Plane
open MatrixBound

theorem cap_two : cap 2 ≤ 11 := by
  have hr : 141/100 < rootTwo 2 := by
    have he : rootTwo 2 ^ 2 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
    have hp : 0 ≤ rootTwo 2 := by unfold rootTwo; positivity
    nlinarith
  have hp : 0 < rootTwo 2-1 := by linarith
  have le : 1/(rootTwo 2-1) ≤ 100/41 := (div_le_iff₀ hp).mpr (by linarith)
  have a : 0 < 1/(rootTwo 2-1) := by positivity
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ 1+1/(rootTwo 2-1)) (add_le_add_right le 1) 2
  unfold cap
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (by positivity)).mpr
  norm_num only [Nat.cast_succ,Nat.cast_ofNat]
  linarith

variable (C : Shape 2) {P : Finset (E 2)} {δ : ℝ} {q : Copy 2}

theorem at_most_four (tests : Grid.Tests) (h : Closest P δ) (hq : C.family.Best P q) :
    C.family.n P q ≤ 4 := by
  by_contra! bad
  have hi := (C.universal (Polar.euclidean 2) (by decide) h hq).2.trans cap_two
  apply Grid.exclude tests (hits P (C.region q)) bad hi
  intro a ha b hb x hx y hy ne
  have le := C.span_le q (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have ge := h.sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ne
  have lower := C.lower h hq
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos h.pos _)] at lower
  change _ ≤ (C.family.n P q:ℝ) * _
  linarith [pow_le_pow_left₀ dist_nonneg le 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.pos.le ge 2) (Nat.cast_nonneg (α := ℝ) (C.family.n P q))]

-- Lemma 9 of Paper V supplies the four-point planar diameter obstruction.
theorem four_tie (h : Closest P δ) (hq : C.family.Best P q) (hn : C.family.n P q = 4) :
    ∃ j, C.family.Best P j ∧ C.family.n P j = 2 := by
  let D := C.D q / δ
  have hd : 1 ≤ D := (one_le_div h.pos).mpr (C.feasible_span h hq.1)
  apply C.tie h hq
  rw [hn,Nat.cast_ofNat]
  change (4:ℝ) ≤ 2*D^2
  by_contra! bad
  have e : 0 ≤ eps D := div_nonneg (by nlinarith) (by positivity)
  have e' : eps D < 1/3 := (div_lt_iff₀ (by positivity : 0 < D^2+1)).mpr (by linarith)
  have sq : eps D ^ 2 < 1/9 := by nlinarith
  let S := hits P (C.region q)
  let f := (Finset.equivFinOfCardEq (show S.card = 4 from hn)).symm
  let x := fun i => δ⁻¹ • (f i).val
  have sep (i j) (ne : i ≠ j) : 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ D := by
    have he : (f i).val ≠ (f j).val := fun eq => ne (f.injective (Subtype.ext eq))
    obtain ⟨a,b,_⟩ := C.near (by decide) h hq (f i).property (f j).property he
    rw [C.diam_region] at b
    unfold x
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),inv_mul_eq_div]
    exact ⟨a,b⟩
  have g := distance_matrix x sep (by norm_num; linarith)
  norm_num at g
  have t : 1 ≤ 6*eps D^2/(1-3*eps D^2) := by linarith
  rw [le_div_iff₀ (by linarith : 0 < 1-3*eps D^2)] at t
  linarith

theorem at_most_three (tests : Grid.Tests) (h : Closest P δ) (hq : C.Selected true P q) :
    C.family.n P q ≤ 3 := by
  have hi := at_most_four C tests h hq.1
  by_contra! bad
  obtain ⟨j,hj,hn⟩ := four_tie C h hq.1 (by omega)
  have := hq.2 rfl j hj
  omega

theorem fixed (tests : Grid.Tests) : C.K ≤ 3 ∧ C.L ≤ 4 := by
  obtain ⟨_,_,_,h,hq,he⟩ := Nat.sSup_mem ⟨2,(C.two_input true).1⟩ (C.bounded true)
  obtain ⟨_,_,_,h',hq',he'⟩ := Nat.sSup_mem ⟨2,(C.two_input false).1⟩ (C.bounded false)
  exact ⟨he.ge.trans (at_most_three C tests h hq),he'.ge.trans (at_most_four C tests h' hq'.1)⟩

theorem disk_exact (tests : Grid.Tests) : (disk 2).K = 3 ∧ (disk 2).L = 4 :=
  ⟨le_antisymm (fixed _ tests).1 Witness.triangle_lower,
    le_antisymm (fixed _ tests).2 (cross_lower (Or.inl rfl))⟩

theorem uniform_exact (tests : Grid.Tests) : uniformK 2 = 3 ∧ uniformL 2 = 4 := by
  obtain ⟨hk,hl⟩ := disk_exact tests
  have k : 3 ∈ uniformCounts 2 true := mem_iUnion.mpr ⟨disk 2,hk ▸
    (show (disk 2).K ∈ (disk 2).counts true from
      Nat.sSup_mem ⟨2,((disk 2).two_input true).1⟩ ((disk 2).bounded true))⟩
  have l : 4 ∈ uniformCounts 2 false := mem_iUnion.mpr ⟨disk 2,hl ▸
    (show (disk 2).L ∈ (disk 2).counts false from
      Nat.sSup_mem ⟨2,((disk 2).two_input false).1⟩ ((disk 2).bounded false))⟩
  have uk : ∀ n ∈ uniformCounts 2 true, n ≤ 3 := by
    intro n hn
    obtain ⟨B,_,_,_,h,hq,rfl⟩ := mem_iUnion.mp hn
    exact at_most_three B tests h hq
  have ul : ∀ n ∈ uniformCounts 2 false, n ≤ 4 := by
    intro n hn
    obtain ⟨B,_,_,_,h,hq,rfl⟩ := mem_iUnion.mp hn
    exact at_most_four B tests h hq.1
  exact ⟨le_antisymm (csSup_le ⟨3,k⟩ uk) (le_csSup ⟨3,fun _ => uk _⟩ k),
    le_antisymm (csSup_le ⟨4,l⟩ ul) (le_csSup ⟨4,fun _ => ul _⟩ l)⟩
end Density.Plane
