module

public import Density.UnitShape
public import Density.SmallRadius

@[expose] public section

noncomputable section
open Metric MeasureTheory Set
open scoped Classical
namespace Density.Sharp
variable {d : ℕ} {P : Finset (E d)} {δ : ℝ}

/-- Large-radius estimate, proved in PaperII.large. -/
def LargeCase (d : ℕ) : Prop :=
  ∀ (P : Finset (E d)) (δ : ℝ), Closest P δ → ∀ b, (balls d).Best P b →
    1/2 ≤ (b.r/δ)^2 → 2 < (balls d).n P b → d = 4 ∧ (balls d).n P b ≤ 8

def PairBall (P : Finset (E d)) (δ : ℝ) (b : Ball d) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = δ ∧ b.r = δ/2 ∧ b.c = midpoint ℝ x y

theorem pair_of_radius (h : Closest P δ) {b : Ball d} (hf : 2 ≤ (balls d).n P b)
    (hr : 2*b.r = δ) : PairBall P δ b := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (hits P (closedBall b.c b.r)).card from hf)
  obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hb⟩ := Finset.mem_filter.mp hy
  have a := mem_closedBall.mp ha
  have t := mem_closedBall.mp hb
  have eq : dist x y = δ := by
    linarith [h.sep x hx y hy ne,dist_triangle x b.c y,dist_comm b.c y]
  refine ⟨x,hx,y,hy,ne,eq,by linarith,?_⟩
  rw [dist_eq_norm] at a t eq
  have g := parallelogram_law_with_norm ℝ (x-b.c) (y-b.c)
  rw [sub_sub_sub_cancel_right,eq,← hr] at g
  have z : (x-b.c)+(y-b.c) = 0 := norm_eq_zero.mp (by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) a 2,pow_le_pow_left₀ (norm_nonneg _) t 2])
  have sum : x+y = (2:ℝ) • b.c := by
    rw [two_smul]
    exact sub_eq_zero.mp (by rw [show x+y-(b.c+b.c) = (x-b.c)+(y-b.c) by abel,z])
  rw [midpoint_eq_smul_add,sum,invOf_smul_smul]

theorem alternatives (hd : 4 ≤ d) (large : LargeCase d) (h : Closest P δ)
    {b} (hb : (balls d).Best P b) :
    ((balls d).n P b = 2 ∧ PairBall P δ b) ∨
    (d = 4 ∧ (balls d).n P b = 8 ∧ (b.r/δ)^2 = 1/2) := by
  by_cases hn : (balls d).n P b = 2
  · exact Or.inl ⟨hn,pair_of_radius h hb.1 (two_radius (by omega) h hb hn)⟩
  have hr := le_of_not_gt (fun lt => hn (small_best hd h hb lt))
  obtain ⟨rfl,hi⟩ := large P δ h b hb hr (lt_of_le_of_ne hb.1 (Ne.symm hn))
  have lo := Balls.lower h hb
  rw [mul_div_assoc] at lo
  have up : ((balls 4).n P b : ℝ) ≤ 8 := by exact_mod_cast hi
  have le : (8:ℝ) ≤ (balls 4).n P b := by nlinarith [pow_le_pow_left₀ (by norm_num) hr 2]
  exact Or.inr ⟨rfl,le_antisymm hi (by exact_mod_cast le),by nlinarith⟩

theorem scaled_score (hd : 4 ≤ d) (large : LargeCase d) (h : Closest P δ)
    {b} (hb : (balls d).Best P b) :
    (balls d).score P b = 2/(δ/2)^d := by
  change ((balls d).n P b:ℝ)/b.r^d = _
  rcases alternatives hd large h hb with ⟨hn,_,_,_,_,_,_,hr,_⟩|⟨rfl,hn,hr⟩
  · rw [hn,hr,Nat.cast_ofNat]
  · rw [hn,Nat.cast_ofNat]
    have hp := h.pos
    have bp := b.pos
    field_simp at hr ⊢
    nlinarith [congrArg (fun x : ℝ => x^2) hr]

theorem density [NeZero d] (hd : 4 ≤ d) (large : LargeCase d) (h : Closest P δ)
    {b} (hb : (balls d).Best P b) :
    ((balls d).n P b:ℝ)/volume.real (closedBall b.c b.r) = 2^(d+1)/(unitVol d*δ^d) := by
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball,ballVol _ b.pos,div_mul_eq_div_div]
  change (balls d).score P b / unitVol d = _
  rw [scaled_score hd large h hb,div_pow,pow_succ]
  have := h.pos
  have := unitVol_pos d
  field_simp

theorem pair_optimal (hd : 4 ≤ d) (large : LargeCase d) (h : Closest P δ)
    {b : Ball d} (hr : b.r = δ/2) (hf : 2 ≤ (balls d).n P b) :
    (balls d).Best P b ∧ (balls d).n P b = 2 := by
  have hp : 2 ≤ P.card := hf.trans (Finset.card_filter_le P (· ∈ closedBall b.c b.r))
  obtain ⟨j,hj⟩ := Balls.exists_best hp
  have he := scaled_score hd large h hj
  apply benchmark_tie hj hf
  change ((balls d).n P j:ℝ) / j.r^d = _ at he
  change _ ≤ 2*(j.r^d/b.r^d)
  rw [hr,← mul_div_assoc,le_div_iff₀ (pow_pos (half_pos h.pos) _)]
  exact ((div_eq_div_iff (pow_pos j.pos _).ne' (pow_pos (half_pos h.pos) _).ne').mp he).le

theorem classification (hd : 5 ≤ d) (large : LargeCase d) (h : Closest P δ) (b : Ball d) :
    (balls d).Best P b ↔ PairBall P δ b := by
  constructor
  · intro hb
    rcases alternatives (by omega) large h hb with a|a
    · exact a.2
    · omega
  · rintro ⟨x,hx,y,hy,ne,he,hr,hc⟩
    apply (pair_optimal (by omega) large h hr ?_).1
    apply two_hits hx hy ne
    · change dist x b.c ≤ b.r
      rw [hc,hr,dist_left_midpoint,he]
      norm_num
      linarith
    · change dist y b.c ≤ b.r
      rw [hc,hr,dist_right_midpoint,he]
      norm_num
      linarith

theorem constants [NeZero d] (hd : 4 ≤ d) (large : LargeCase d) :
    (disk d).K = 2 ∧ (disk d).L = if d = 4 then 8 else 2 := by
  let C := disk d
  obtain ⟨P,δ,q,h,hq,he⟩ := Nat.sSup_mem ⟨2,(C.two_input true).1⟩ (C.bounded true)
  obtain ⟨b,hr,hf⟩ := Balls.pair h
  obtain ⟨hb,hn⟩ := pair_optimal hd large h hr hf
  have hk : C.K = 2 := le_antisymm (he.ge.trans ((hq.2 rfl (asCopy b)
    ((disk_best _ _).mpr hb)).trans ((disk_n _ _).le.trans hn.le))) C.constants.1
  refine ⟨hk,?_⟩
  obtain ⟨A,t,j,ha,hj,eq⟩ := Nat.sSup_mem ⟨2,(C.two_input false).1⟩ (C.bounded false)
  have e : (balls d).n A (asBall j) = C.L := (disk_n A j).symm.trans eq
  have cases' := alternatives hd large ha ((disk_best _ _).mp hj.1)
  by_cases h4 : d=4
  · rw [ite_eq_left h4]
    have low := cross_lower (d := d) (Or.inr (Or.inr h4))
    change 2*d ≤ C.L at low
    change C.L = 8
    rcases cases' with a|a <;> omega
  · rw [ite_eq_right h4]
    exact e.symm.trans (cases'.resolve_right (fun a => h4 a.1)).1
end Density.Sharp
