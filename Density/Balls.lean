module

public import Density.Bounds
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

noncomputable section
open Set Metric
open scoped Classical
namespace Density
structure Ball (d : ℕ) where
  c : E d
  r : ℝ
  pos : 0 < r

def balls (d : ℕ) : Family d (Ball d) where
  region b := closedBall b.c b.r
  cost b := b.r ^ d
  pos b := pow_pos b.pos _

namespace Balls
variable {d : ℕ} {P : Finset (E d)} {δ : ℝ}

theorem pair (h : Closest P δ) :
    ∃ b : Ball d, b.r = δ/2 ∧ 2 ≤ (balls d).n P b := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := h.attained
  refine ⟨⟨midpoint ℝ x y,δ/2,half_pos h.pos⟩,rfl,
    two_hits hx hy hne (mem_closedBall.mpr ?_) (mem_closedBall.mpr ?_)⟩
  · change dist x (midpoint ℝ x y) ≤ δ/2
    rw [dist_left_midpoint,he]
    norm_num
    linarith
  · change dist y (midpoint ℝ x y) ≤ δ/2
    rw [dist_right_midpoint,he]
    norm_num
    linarith

theorem min_enclosing (S : Finset (E d)) (hs : 2 ≤ S.card)
    (hf : ∃ b : Ball d, ↑S ⊆ closedBall b.c b.r) :
    ∃ b : Ball d, ↑S ⊆ closedBall b.c b.r ∧
      ∀ t : Ball d, ↑S ⊆ closedBall t.c t.r → b.r ≤ t.r := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hs
  let A := closedBall x b.r ×ˢ Icc 0 b.r
  let B := ⋂ z ∈ (S : Set (E d)), {p : E d × ℝ | dist z p.1 ≤ p.2}
  have hc : IsCompact (A ∩ B) := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_biInter fun _ _ => isClosed_le (continuous_const.dist continuous_fst) continuous_snd)
  have mem (t : Ball d) (ht : ↑S ⊆ closedBall t.c t.r) (hr : t.r ≤ b.r) : (t.c,t.r) ∈ A ∩ B :=
    ⟨⟨mem_closedBall.mpr (by rw [dist_comm]; exact (mem_closedBall.mp (ht hx)).trans hr),
      t.pos.le,hr⟩,mem_iInter₂.mpr fun _ hz => mem_closedBall.mp (ht hz)⟩
  obtain ⟨⟨c,r⟩,hp,hm⟩ := hc.exists_isMinOn ⟨_,mem b hb le_rfl⟩ continuous_snd.continuousOn
  have hcov : ↑S ⊆ closedBall c r := fun z hz => mem_closedBall.mpr (mem_iInter₂.mp hp.2 z hz)
  have hr : 0 < r := by
    linarith [dist_pos.mpr hne,mem_closedBall.mp (hcov hx),mem_closedBall.mp (hcov hy),
      dist_triangle x c y,dist_comm c y]
  refine ⟨⟨c,r,hr⟩,hcov,fun t ht => ?_⟩
  rcases le_total t.r b.r with h|h
  · exact hm (mem t ht h)
  · exact hp.1.2.2.trans h

theorem exists_best (hp : 2 ≤ P.card) : ∃ b, (balls d).Best P b := by
  obtain ⟨_,h⟩ := closest_exists hp
  obtain ⟨b,_,hb⟩ := pair h
  apply Family.exists_best _ _ ⟨b,hb⟩
  intro S hs hf
  obtain ⟨t,ht,hm⟩ := min_enclosing S hs hf
  exact ⟨t,ht,fun j hj => pow_le_pow_left₀ t.pos.le (hm j hj) d⟩

theorem minimal (hd : 0 < d) {b t : Ball d} (hb : (balls d).Best P b)
    (ht : hits P (closedBall b.c b.r) ⊆ hits P (closedBall t.c t.r)) : b.r ≤ t.r :=
  le_of_pow_le_pow_left₀ hd.ne' t.pos.le (Family.min_cost _ _ hb ht)

theorem lower {b : Ball d} (h : Closest P δ) (hb : (balls d).Best P b) :
    2*(2*b.r/δ)^d ≤ ((balls d).n P b : ℝ) := by
  obtain ⟨j,hj,hf⟩ := pair h
  have a := benchmark hb hf
  change 2 * (b.r^d / j.r^d) ≤ _ at a
  rw [hj,← div_pow, show b.r/(δ/2) = 2*b.r/δ by ring] at a
  exact a

/-- Paper I, Theorem 1.4, simultaneously for every maximizing ball. -/
theorem universal (hd : 0 < d) {b : Ball d} (h : Closest P δ)
    (hb : (balls d).Best P b) :
    b.r ≤ δ / (2*(rootTwo d - 1)) ∧ (balls d).n P b ≤ cap d := by
  have hp := h.pos
  have hr := b.pos
  obtain ⟨a,m⟩ := sandwich hd (by positivity) (lower h hb) (packing h b.c hr)
  refine ⟨?_,m⟩
  have ht : 1 < rootTwo d := Real.one_lt_rpow (by norm_num) (by positivity)
  have ht' : 0 < rootTwo d - 1 := by linarith
  rw [div_le_div_iff₀ hp ht'] at a
  apply (le_div_iff₀ (by positivity : 0 < 2*(rootTwo d-1))).mpr
  linarith

theorem line {P : Finset (E 1)} {b : Ball 1} (hb : (balls 1).Best P b) :
    (balls 1).n P b = 2 := by
  have hp : 2 ≤ P.card := hb.1.trans (Finset.card_filter_le _ _)
  obtain ⟨_,h⟩ := closest_exists hp
  have hm := (universal one_pos h hb).2
  norm_num [cap,rootTwo] at hm
  exact le_antisymm hm hb.1
end Balls
end Density
