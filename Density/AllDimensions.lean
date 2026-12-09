module
public import Density.Three
public import Density.Bridge
public import Density.Checked
public import Density.Unique
@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density
namespace Exact

/-- Scale by the actual optimal score so that the count is exactly
2 (2R)^d. The closest-pair comparison preserves unit separation. -/
theorem normalize {d : ℕ} [NeZero d] {P : Finset (E d)} {δ : ℝ} (h : Closest P δ)
    {b : Ball d} (hb : (balls d).Best P b) (many : floorCount d ≤ (balls d).n P b) :
    ∃ (R : ℝ) (x : ↥(hits P (closedBall b.c b.r)) → E d), Model R x := by
  let S := hits P (closedBall b.c b.r)
  have hp := h.pos
  have bp := b.pos
  have pos : 0 < S.card := lt_of_lt_of_le (by decide : 0 < 2) hb.1
  let R := threshold d S.card / 2
  have rp : 0 < R := by unfold R threshold; positivity
  have size : (S.card:ℝ) = 2*(2*R)^d := by
    rw [show 2*R = threshold d S.card by unfold R; ring,threshold,
      Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne d)]
    ring
  have scale : b.r ≤ R*δ := by
    have t := Balls.lower h hb
    change _ ≤ (S.card:ℝ) at t
    rw [size] at t
    have a : 2*b.r/δ ≤ 2*R := le_of_pow_le_pow_left₀ (NeZero.ne d) (by positivity) (by linarith)
    linarith [(div_le_iff₀ hp).mp a]
  let x := fun i : ↥S => (R/b.r) • (i.val-b.c)
  have norm (i) : ‖x i‖ = R/b.r*dist i.val b.c := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos rp bp),dist_eq_norm]
  refine ⟨R,x,⟨rp,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [Fintype.card_coe]; exact many
  · rw [Fintype.card_coe]; exact size
  · rw [Fintype.card_coe]
    apply (packing h b.c bp).trans
    rw [add_comm (2*R)]
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((div_le_iff₀ hp).mpr (by linarith))) _
  · intro i
    rw [norm,div_mul_eq_mul_div,div_le_iff₀ bp]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (Finset.mem_filter.mp i.property).2) rp.le
  · intro i j ne
    have t := h.sep _ (Finset.mem_filter.mp i.property).1 _ (Finset.mem_filter.mp j.property).1
      (fun e => ne (Subtype.ext e))
    unfold x
    rw [dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (div_pos rp bp),
      div_mul_eq_mul_div,one_le_div bp]
    exact scale.trans (mul_le_mul_of_nonneg_left t rp.le)
  · intro L pl
    let T := Finset.univ.filter (fun i => ‖x i‖ ≤ L)
    let j : Ball d := ⟨b.c,L*b.r/R,by positivity⟩
    have le : T.card ≤ (balls d).n P j := by
      apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro i hi
      have a := (Finset.mem_filter.mp hi).2
      rw [norm,div_mul_eq_mul_div,div_le_iff₀ bp] at a
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp i.property).1,
        mem_closedBall.mpr ((le_div_iff₀ rp).mpr (by linarith))⟩
    change (T.card:ℝ) ≤ _
    by_cases small : T.card ≤ 1
    · exact le_trans (by exact_mod_cast small : (T.card:ℝ) ≤ 1) (le_max_left _ _)
    apply le_trans (Nat.cast_le.mpr le) (le_trans _ (le_max_right _ _))
    have t := hb.2 j (le_trans (show 2 ≤ T.card by omega) le)
    change ((balls d).n P j:ℝ)/(L*b.r/R)^d ≤ (S.card:ℝ)/b.r^d at t
    rw [size,mul_pow,div_pow,mul_pow] at t
    field_simp at t
    rw [mul_pow]
    linarith
end Exact

namespace PaperII
theorem large (d : ℕ) (hd : 4 ≤ d) : Sharp.LargeCase d := by
  by_cases hi : 12 ≤ d
  · exact large_high d hi
  let _ : NeZero d := ⟨by omega⟩
  intro P δ h b hb _ many
  by_contra no
  have m : Exact.floorCount d ≤ (balls d).n P b := by
    unfold Exact.floorCount
    split <;> omega
  obtain ⟨_,_,model⟩ := Exact.normalize h hb m
  obtain ⟨a,c⟩ := Exact.checks d hd (by omega)
  exact Exact.rejected model hd a c

theorem theorem_1 :
    ((disk 3).K = 6 ∧ (disk 3).L = 6) ∧
    ((disk 4).K = 2 ∧ (disk 4).L = 8) ∧
    ∀ d [NeZero d], 5 ≤ d → (disk d).K = 2 ∧ (disk d).L = 2 :=
  counts_of_estimates three_upper large

theorem density {d : ℕ} [NeZero d] (hd : 4 ≤ d) {P : Finset (E d)} {δ : ℝ}
    (h : Closest P δ) {b} (hb : (balls d).Best P b) :
    ((balls d).n P b:ℝ)/volume.real (closedBall b.c b.r) = 2^(d+1)/(unitVol d*δ^d) :=
  Sharp.density hd (large d hd) h hb

theorem closest_pair {d : ℕ} (hd : 4 ≤ d) {P : Finset (E d)} {δ : ℝ}
    (h : Closest P δ) {b} (pair : Sharp.PairBall P δ b) : (balls d).Best P b := by
  obtain ⟨x,hx,y,hy,ne,eq,r,c⟩ := pair
  apply (Sharp.pair_optimal hd (large d hd) h r ?_).1
  apply two_hits hx hy ne
  · change dist x b.c ≤ b.r
    rw [c,r,dist_left_midpoint,eq]; norm_num; linarith
  · change dist y b.c ≤ b.r
    rw [c,r,dist_right_midpoint,eq]; norm_num; linarith

theorem classification {d : ℕ} (hd : 5 ≤ d) {P : Finset (E d)} {δ : ℝ}
    (h : Closest P δ) (b) : (balls d).Best P b ↔ Sharp.PairBall P δ b :=
  Sharp.classification hd (large d (by omega)) h b

def Cross (P : Finset (E 4)) (δ : ℝ) (b : Ball 4) : Prop :=
  (b.r/δ)^2 = 1/2 ∧ ∃ v : Fin 4 → E 4, (∀ i, ‖v i‖ = b.r) ∧
    (∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) ∧
    ∀ i, b.c + v i ∈ P ∧ b.c - v i ∈ P

theorem four_classification {P : Finset (E 4)} {δ : ℝ} (h : Closest P δ) (b : Ball 4) :
    (balls 4).Best P b ↔ Sharp.PairBall P δ b ∨ Cross P δ b := by
  have big := large 4 le_rfl
  constructor
  · intro hb
    rcases Sharp.alternatives le_rfl big h hb with a|⟨_,n,r⟩
    · exact Or.inl a.2
    obtain ⟨v,u,o,all⟩ := four_rigidity P δ h b hb n
    exact Or.inr ⟨r,v,u,o,fun i =>
      ⟨(Finset.mem_filter.mp ((all _).mpr ⟨i,Or.inl rfl⟩)).1,
       (Finset.mem_filter.mp ((all _).mpr ⟨i,Or.inr rfl⟩)).1⟩⟩
  rintro (pair|⟨r,v,u,o,pts⟩)
  · exact closest_pair le_rfl h pair
  let s := fun a : Bool => if a then (1:ℝ) else -1
  let f := fun i : Fin 4 × Bool => b.c + s i.2 • v i.1
  have nz (i) : 0 < ‖v i‖ := (u i).symm ▸ b.pos
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,t⟩ e
    have eq : s a • v i = s t • v j := add_left_cancel e
    have q := congrArg (inner ℝ (v i)) eq
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at q
    have ij : i=j := by
      by_contra ne
      rw [o i j ne,mul_zero] at q
      exact (mul_ne_zero (by cases a <;> simp [s]) (sq_pos_of_pos (nz i)).ne') q
    subst j
    have st := mul_right_cancel₀ (sq_pos_of_pos (nz i)).ne' (by simpa using q : s a*‖v i‖^2=s t*‖v i‖^2)
    cases a <;> cases t <;> simp [s] at st ⊢ <;> linarith
  have sub : Finset.univ.image f ⊆ hits P (closedBall b.c b.r) := by
    intro z hz
    obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨?_,mem_closedBall.mpr ?_⟩
    · cases a
      · simpa [f,s,sub_eq_add_neg] using (pts i).2
      · simpa [f,s] using (pts i).1
    · change dist (b.c + s a • v i) b.c ≤ b.r
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,u]
      cases a <;> simp [s]
  have n : 8 ≤ (balls 4).n P b := le_trans (by simp [Finset.card_image_of_injective _ inj]) (Finset.card_le_card sub)
  obtain ⟨j,hj⟩ := Balls.exists_best (n.trans' (by decide : 2 ≤ 8) |>.trans (Finset.card_filter_le _ _))
  have score := Sharp.scaled_score le_rfl big h hj
  refine ⟨le_trans (by decide : 2 ≤ 8) n,fun k hk => (hj.2 k hk).trans (score.le.trans ?_)⟩
  change _ ≤ ((balls 4).n P b:ℝ)/b.r^4
  apply le_trans _ (div_le_div_of_nonneg_right (show (8:ℝ) ≤ (balls 4).n P b by exact_mod_cast n)
    (pow_pos b.pos _).le)
  have := h.pos
  have := b.pos
  field_simp at r ⊢
  nlinarith [congrArg (fun x : ℝ => x^2) r]
end PaperII

theorem PaperIV.theorem_1_6 (d : ℕ) [NeZero d] :
    sSup ((disk d).volumes true) = unitVol d / 2^d * (PaperIV.multipliers d).1 ∧
    sSup ((disk d).volumes false) = unitVol d / 2^d * (PaperIV.multipliers d).2 ∧
    (sSup ((disk d).volumes true) ∈ (disk d).volumes true ↔ d ≠ 2 ∧ d ≠ 3) :=
  PaperIV.theorem_1_6_of_counts PaperII.three_upper PaperII.large d
end Density
