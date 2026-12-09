module
public import Density.PrismBody
@[expose] public section
noncomputable section
open Metric Set MeasureTheory
open scoped Classical
namespace Density.Prism
set_option maxHeartbeats 1200000
theorem pair_limit (q : Copy 3) {a b} (ha : a ∈ body.region q) (hb : b ∈ body.region q) :
    dist a b ≤ q.r*(1575/1000) :=
  (body.span_le q ha hb).trans (mul_le_mul_of_nonneg_left diameter q.pos.le)
theorem triangle_limit (q : Copy 3) {a b c} (ha : a ∈ body.region q)
    (hb : b ∈ body.region q) (hc : c ∈ body.region q) :
    per a b c ≤ q.r*(4157/1000) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  obtain ⟨w,hw,rfl⟩ := hc
  unfold per
  simp_rw [Copy.scales,← mul_add]
  exact mul_le_mul_of_nonneg_left (perimeter u hu v hv w hw) q.pos.le

theorem all_limit (q : Copy 3) (h : ∀ i, x i ∈ body.region q) : 1 ≤ q.r := by
  have e (i) : 677241/1000000 - 2*inner ℝ (x i) q.b + ‖q.b‖^2 ≤ q.r^2*(677241/1000000) := by
    have t : dist (x i) q.b ≤ q.r*R := by
      obtain ⟨z,hz,eq⟩ := h i
      rw [← eq,Copy.act,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos q.pos,q.U.property.2]
      exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall] using enclosed hz) q.pos.le
    have a := pow_le_pow_left₀ dist_nonneg t 2
    rwa [dist_eq_norm,norm_sub_sq_real,norm,mul_pow,radius.2.1] at a
  have t := congrArg (fun z => inner ℝ z q.b) balance
  simp only [inner_add_left,inner_zero_left] at t
  nlinarith [e 0,e 2,e 4,e 6,q.pos,sq_nonneg ‖q.b‖]

theorem optimal_scale (q : Copy 3) (best : body.family.Best P q) : 1 ≤ q.r := by
  let S := hits P (body.region q)
  let T := Finset.univ.filter (fun i => x i ∈ body.region q)
  have eq : S=T.image x := Finset.filter_image
  have tc : T.card=S.card := by rw [eq,Finset.card_image_of_injective _ inj]
  let j := asCopy (Witness.unit 3)
  have full : body.family.n P j=8 := by
    have h : hits P (body.region j)=P := Finset.filter_eq_self.mpr (fun z hz =>
      ⟨z,inc (Or.inr hz),by change (0:E 3)+(1:ℝ) • z=z; simp⟩)
    exact (congrArg Finset.card h).trans card
  have sc := best.2 j (by omega)
  change (body.family.n P j:ℝ)/1^3 ≤ (S.card:ℝ)/q.r^3 at sc
  rw [full,Nat.cast_ofNat,one_pow,div_one,le_div_iff₀ (pow_pos q.pos _)] at sc
  have few (k : ℕ) (le : S.card ≤ k) : 8*q.r^3 ≤ (k:ℝ) := sc.trans (Nat.cast_le.mpr le)
  have impossible (a b k : ℝ) (bp : 0 < b) (lo : a ≤ q.r*b) (hi : 8*q.r^3 ≤ k)
      (gap : k*b^3 < 8*a^3) (ap : 0 ≤ a) : False := by
    nlinarith [pow_le_pow_left₀ ap lo 3,mul_le_mul_of_nonneg_right hi (pow_pos bp 3).le]
  have n : 2 ≤ S.card := best.1
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp n
  have one (a) (ha : a ∈ S) (b) (hb : b ∈ S) (ne : a ≠ b) : 1 ≤ dist a b :=
    closest.sep _ (Finset.mem_filter.mp ha).1 _ (Finset.mem_filter.mp hb).1 ne
  by_cases two : S.card ≤ 2
  · have h := (one a ha b hb ab).trans (pair_limit q (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    exact (impossible 1 _ _ (by norm_num) h (few 2 two) (by norm_num) zero_le_one).elim
  by_cases three : S.card ≤ 3
  · obtain ⟨c,hc,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a,b} : Finset (E 3)).card < S.card by rw [Finset.card_pair ab]; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    have h := triangle_limit q (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    unfold per at h
    have le : 3 ≤ q.r*(4157/1000) := by
      linarith [one a ha b hb ab,one b hb c hc (Ne.symm ne.2),one c hc a ha ne.1]
    exact (impossible 3 _ _ (by norm_num) le (few 3 three) (by norm_num) (by norm_num)).elim
  have far_le (z : ℚ) (h : far T z) : (z:ℝ) ≤ q.r*(1575/1000) := by
    obtain ⟨i,hi,k,hk,u⟩ := h
    have t := (Rat.cast_le (K := ℝ)).mpr u
    push_cast at t
    apply le_trans _ (pair_limit q (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2)
    nlinarith [distance i k,show 0 ≤ dist (x i) (x k) from dist_nonneg]
  have w := sets T (Finset.mem_powerset.mpr (Finset.subset_univ _))
  by_cases five : S.card ≤ 5
  · have h := far_le _ (w.1 (by omega))
    push_cast at h
    exact (impossible _ _ _ (by norm_num) h (few 5 five) (by norm_num) (by norm_num)).elim
  by_cases seven : S.card ≤ 7
  · have h := far_le _ (w.2 (by omega))
    push_cast at h
    exact (impossible _ _ _ (by norm_num) h (few 7 seven) (by norm_num) (by norm_num)).elim
  have same : S=P := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [card]; omega)
  exact all_limit q (fun i => (Finset.mem_filter.mp (show x i ∈ S by rw [same]; exact mem i)).2)

theorem superior (low : Bool) : 9*Real.pi/16 < sSup (body.volumes low) := by
  obtain ⟨q,h⟩ := body.selected_exists low (show 2 ≤ P.card by rw [card]; decide)
  have v : body.W 1 q ∈ body.volumes low := ⟨P,1,q,closest,h,rfl⟩
  have bd : BddAbove (body.volumes low) := by
    cases low
    · exact ⟨_,body.volume_theorem.2.1.2⟩
    · exact ⟨_,body.volume_theorem.1.1⟩
  apply lt_of_lt_of_le _ (le_csSup bd v)
  rw [Shape.W,body.volume_region,one_pow,div_one]
  exact large.trans_le (le_mul_of_one_le_left body.positive.le (one_le_pow₀ (optimal_scale _ h.1)))

theorem proposition_5_1 : ∃ C : Shape 3, Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧
    ∀ low, sSup ((disk 3).volumes low) = Real.pi/2 ∧ Real.pi/2 < 9*Real.pi/16 ∧
      9*Real.pi/16 < sSup (C.volumes low) := by
  refine ⟨body,(convex_convexHull ℝ seed).closure,
    ⟨0,interior_maximal ball_inc isOpen_ball (mem_ball_self (by unfold rad; norm_num))⟩,
    fun low => ⟨?_,by linarith [Real.pi_pos],superior low⟩⟩
  obtain ⟨a,b,_⟩ := PaperIV.theorem_1_6 3
  cases low
  · rw [b,volume_three]; norm_num [PaperIV.multipliers]; ring
  · rw [a,volume_three]; norm_num [PaperIV.multipliers]; ring
end Density.Prism
namespace Density.PaperIV
theorem theorem_5_3 {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    ∃ C : Shape d, Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧
      sSup ((disk d).volumes true) < sSup (C.volumes true) ∧
      (d ≠ 4 → sSup ((disk d).volumes false) < sSup (C.volumes false)) := by
  by_cases h : d=3
  · subst d
    obtain ⟨C,cv,i,w⟩ := Prism.proposition_5_1
    refine ⟨C,cv,i,?_,fun _ => ?_⟩
    · rw [(w true).1]; exact (w true).2.1.trans (w true).2.2
    · rw [(w false).1]; exact (w false).2.1.trans (w false).2.2
  obtain ⟨C,cv,i,a,b⟩ := Growth.improves_high (show 4 ≤ d by omega)
  exact ⟨C,cv,i,a,fun ne => b (by omega)⟩
end Density.PaperIV
