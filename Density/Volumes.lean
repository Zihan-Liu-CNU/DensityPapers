module

public import Density.Copies

@[expose] public section

noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density.Shape
variable {d : ℕ} (C : Shape d) {P : Finset (E d)} {δ : ℝ} {q : Copy d}

def W (δ : ℝ) (q : Copy d) := volume.real (C.region q) / δ^d
def rate (P : Finset (E d)) (q : Copy d) := (C.family.n P q : ℝ) / C.D q ^ d
theorem a_pos : 0 < C.a := div_pos C.positive (pow_pos C.diam_pos _)
theorem W_eq (δ : ℝ) (q : Copy d) : C.W δ q = C.a * (C.D q / δ)^d := by
  rw [W,C.volume_region,a,D,div_pow,mul_pow]
  have := C.diam_pos.ne'
  field_simp

theorem score_rate (P : Finset (E d)) (q : Copy d) :
    C.family.score P q = C.rate P q * diam C.carrier ^ d := by
  change _ / q.r^d = _ / (q.r * diam C.carrier)^d * _
  rw [mul_pow]
  have := C.diam_pos.ne'
  have := q.pos.ne'
  field_simp

theorem best_iff : C.family.Best P q ↔
    2 ≤ C.family.n P q ∧ ∀ j, 2 ≤ C.family.n P j → C.rate P j ≤ C.rate P q := by
  simp only [Family.Best,C.score_rate,mul_le_mul_iff_of_pos_right (pow_pos C.diam_pos d)]

theorem rate_pos (hq : C.family.Best P q) : 0 < C.rate P q := by
  have hn : 0 < C.family.n P q := lt_of_lt_of_le (by decide) hq.1
  exact div_pos (by exact_mod_cast hn) (pow_pos (C.D_pos q) _)

theorem factor (h : Closest P δ) (hq : C.family.Best P q) :
    C.W δ q = C.a * C.family.n P q / (C.rate P q * δ^d) := by
  have hn : 0 < (C.family.n P q : ℝ) := by
    exact_mod_cast (show 0 < C.family.n P q from lt_of_lt_of_le (by decide) hq.1)
  rw [C.W_eq,rate,div_pow]
  have := C.D_pos q
  have := h.pos
  field_simp

theorem baseline (h : Closest P δ) (hq : C.family.Best P q) :
    2 ≤ C.rate P q * δ^d := by
  have a := C.lower h hq
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos h.pos _)] at a
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (C.D_pos q) _)]
  exact a

theorem bounds (h : Closest P δ) (hq : C.family.Best P q) :
    C.a ≤ C.W δ q ∧ C.W δ q ≤ C.a * C.family.n P q / 2 := by
  rw [C.W_eq]
  have lo := (one_le_div h.pos).mpr (C.feasible_span h hq.1)
  exact ⟨le_mul_of_one_le_right C.a_pos.le (one_le_pow₀ lo),
    (le_div_iff₀ two_pos).mpr (by linarith [mul_le_mul_of_nonneg_left (C.lower h hq) C.a_pos.le])⟩

theorem baseline_eq (h : Closest P δ) (hq : C.family.Best P q) :
    C.rate P q * δ^d = 2 ↔ ∃ j, C.family.Best P j ∧ C.family.n P j = 2 := by
  constructor
  · intro e
    apply C.tie h hq
    rw [rate,div_mul_eq_mul_div,div_eq_iff (pow_pos (C.D_pos q) _).ne'] at e
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos h.pos _)]
    exact e.le
  · rintro ⟨j,hj,hn⟩
    have he := (C.best_iff.mp hj).2 q hq.1
    have hb := C.feasible_span h hj.1
    apply le_antisymm _ (C.baseline h hq)
    apply (le_div_iff₀ (pow_pos h.pos d)).mp
    apply he.trans
    rw [rate,hn,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left two_pos.le (pow_pos h.pos _) (pow_le_pow_left₀ h.pos.le hb _)

private theorem far_pair [NeZero d] (h : Closest P δ) {t M : ℝ}
    (ht : 0 < t) (htδ : t ≤ δ) (hm : δ ≤ M) :
    ∃ T : Finset (E d), T.card = 2 ∧ Closest (P ∪ T) t ∧
      ∀ x ∈ P, ∀ y ∈ T, M < dist x y := by
  obtain ⟨u,hu,_,_,_,_⟩ := h.attained
  obtain ⟨p,_,hp⟩ := P.exists_max_image norm ⟨u,hu⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (E d) (show 0 ≤ ‖p‖+M+t+1 by linarith [norm_nonneg p])
  obtain ⟨z,hz⟩ := exists_norm_eq (E d) ht.le
  let y := x+z
  have he : dist x y = t := by simp [y,dist_eq_norm,hz]
  have hn := dist_pos.mp (he.symm ▸ ht : 0 < dist x y)
  let T : Finset (E d) := {x,y}
  have far (a) (ha : a ∈ P) (b) (hb : b ∈ T) : M < dist a b := by
    have hax : M+t < dist a x := by
      have tr := dist_triangle x a 0
      rw [dist_zero_right,dist_zero_right,dist_comm x a] at tr
      linarith [hp a ha]
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl
    · linarith
    · linarith [dist_triangle a y x,dist_comm y x]
  refine ⟨T,Finset.card_pair hn,⟨ht,?_,x,by simp [T],y,by simp [T],hn,he⟩,far⟩
  intro a ha b hb hab
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact htδ.trans (h.sep a ha b hb hab)
  · linarith [far a ha b hb]
  · linarith [far b hb a ha,dist_comm a b]
  · simp only [T,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (hab rfl).elim
    · exact he.ge
    · rw [dist_comm,he]
    · exact (hab rfl).elim

/-- Paper IV, Lemma 2.2. The same optimal copy survives. Every new
maximizer with a changed count is a two-point tie at the endpoint. -/
theorem extend [NeZero d] (h : Closest P δ) (hq : C.family.Best P q)
    {t : ℝ} (ht : 0 < t) (htδ : t ≤ δ) (hb : 2 ≤ C.rate P q * t^d) :
    ∃ P' : Finset (E d), P ⊆ P' ∧ Closest P' t ∧ C.family.Best P' q ∧
      C.family.n P' q = C.family.n P q ∧
      ∀ j, C.family.Best P' j →
        (C.family.Best P j ∧ C.family.n P' j = C.family.n P j) ∨
        (C.family.n P' j = 2 ∧ C.rate P q * t^d = 2) := by
  let R := C.rate P q
  have hr : 0 < R := C.rate_pos hq
  let M := max δ (max 1 (((P.card:ℝ)+2)/R))
  obtain ⟨T,hT,h',far⟩ := far_pair h ht htδ (show δ ≤ M from le_max_left _ _)
  let A := P ∪ T
  have sub : P ⊆ A := Finset.subset_union_left
  have mono : C.family.n P q ≤ C.family.n A q :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have monoR : R ≤ C.rate A q := div_le_div_of_nonneg_right (Nat.cast_le.mpr mono)
    (pow_pos (C.D_pos q) _).le
  have classify (j) (hj : 2 ≤ C.family.n A j) (high : R ≤ C.rate A j) :
      C.rate A j = R ∧ ((C.family.Best P j ∧ C.family.n A j = C.family.n P j) ∨
        (C.family.n A j = 2 ∧ R * t^d = 2)) := by
    have hjp := pow_pos (C.D_pos j) d
    have hn := (le_div_iff₀ hjp).mp high
    by_cases old : ∃ x ∈ P, x ∈ C.region j
    · obtain ⟨x,hx,hx'⟩ := old
      have miss : ∀ y ∈ T, y ∉ C.region j := by
        intro y hy hy'
        have large := (far x hx y hy).trans_le (C.span_le j hx' hy')
        have h1 : 1 ≤ C.D j := le_trans ((le_max_left _ _).trans (le_max_right _ _)) large.le
        have h2 : ((P.card:ℝ)+2)/R < C.D j :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) large
        have h3 := (div_lt_iff₀ hr).mp (h2.trans_le (le_self_pow₀ h1 (NeZero.ne d)))
        have h4 : C.family.n A j ≤ P.card+2 :=
          (Finset.card_filter_le _ _).trans ((Finset.card_union_le P T).trans (by rw [hT]))
        have h5 : (C.family.n A j : ℝ) ≤ P.card+2 := by exact_mod_cast h4
        linarith
      have eq : C.family.n A j = C.family.n P j := by
        change (hits (P ∪ T) (C.region j)).card = (hits P (C.region j)).card
        simp only [hits,Finset.filter_union,Finset.filter_eq_empty_iff.mpr miss,Finset.union_empty]
      have er : C.rate A j = C.rate P j := by rw [rate,eq,rate]
      have feas := eq ▸ hj
      have upper := (C.best_iff.mp hq).2 j feas
      exact ⟨le_antisymm (er.le.trans upper) high,Or.inl
        ⟨C.best_iff.mpr ⟨feas,fun k hk => ((C.best_iff.mp hq).2 k hk).trans (high.trans er.le)⟩,eq⟩⟩
    · have small : C.family.n A j ≤ 2 := by
        rw [← hT]
        apply Finset.card_le_card
        intro x hx
        obtain ⟨ha,hx'⟩ := Finset.mem_filter.mp hx
        exact (Finset.mem_union.mp ha).resolve_left (fun hx => old ⟨x,hx,hx'⟩)
      have eq := le_antisymm small hj
      rw [eq,Nat.cast_ofNat] at hn
      have htj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (C.feasible_span h' hj) d) hr.le
      refine ⟨le_antisymm ?_ high,Or.inr ⟨eq,le_antisymm (htj.trans hn) hb⟩⟩
      rw [rate,eq,Nat.cast_ofNat,div_le_iff₀ hjp]
      exact le_trans hb htj
  have fq := hq.1.trans mono
  have eq := (classify q fq monoR).1
  have best : C.family.Best A q := C.best_iff.mpr ⟨fq,fun j hj => by
    rw [eq]
    exact le_of_not_gt (fun gt => gt.ne' (classify j hj gt.le).1)⟩
  refine ⟨A,sub,h',best,?_,fun j hj => (classify j hj.1
    (eq.ge.trans ((C.best_iff.mp hj).2 q fq))).2⟩
  have he : (C.family.n A q : ℝ) = C.family.n P q :=
    (div_left_inj₀ (pow_pos (C.D_pos q) d).ne').mp eq
  exact_mod_cast he
end Density.Shape
