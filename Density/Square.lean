module
public import Density.AllDimensions
public import Density.Unique
@[expose] public section
noncomputable section
open Metric Set MeasureTheory
open scoped Classical
namespace Density.PaperIV
set_option maxHeartbeats 1300000

theorem proposition_3_1 (C : Shape 2) {P : Finset (E 2)} {δ : ℝ} {q : Copy 2}
    (h : Closest P δ) (best : C.family.Best P q) (eq : C.W δ q = Real.pi/2) :
    ∃ c r, 0 < r ∧ 2*r^2=δ^2 ∧ C.region q=closedBall c r ∧
      (hits P (C.region q)).card=4 ∧ ∃ v : Fin 2 → E 2,
        (∀ i, ‖v i‖=r) ∧ (∀ i j, i ≠ j → inner ℝ (v i) (v j)=0) ∧
        ∀ z, z ∈ hits P (C.region q) ↔ ∃ i, z=c+v i ∨ z=c-v i := by
  have pos := h.pos
  have hi := C.a_le
  rw [Plane.unit_area] at hi
  have b := (C.bounds h best).2
  have n := Plane.at_most_four C Grid.verified h best
  have nr : (C.family.n P q:ℝ) ≤ 4 := by exact_mod_cast n
  have a : C.a=Real.pi/4 := by nlinarith [mul_le_mul_of_nonneg_left nr C.a_pos.le]
  have four : C.family.n P q=4 := by
    rw [a] at b
    exact Nat.cast_injective (R := ℝ) (by push_cast; nlinarith [Real.pi_pos])
  let r := C.D q/2
  have rp : 0 < r := half_pos (C.D_pos q)
  have sq : 2*r^2=δ^2 := by
    have e := eq
    rw [C.W_eq,a] at e
    field_simp [Real.pi_pos.ne'] at e
    unfold r; linarith
  have K : IsCompact (C.region q) := C.compact.image (by unfold Copy.act; fun_prop)
  have full : Equality.Full (C.D q) (C.region q) := by
    refine ⟨C.D_pos q,K.measurableSet,?_,fun _ hx _ hy => C.span_le q hx hy⟩
    rw [Shape.W,div_eq_iff (pow_pos pos _).ne'] at eq
    rw [eq,Plane.unit_area,← sq]; unfold r; ring
  let S := hits P (C.region q)
  let e := S.equivFinOfCardEq (show S.card=4 from four)
  have mem (i) := Finset.mem_filter.mp (e.symm i).property
  obtain ⟨c,reg⟩ := Equality.ball_of_full full K ⟨_,(mem 0).2⟩
  let x := fun i => (e.symm i).val-c
  have inside (i) : ‖x i‖ ≤ r := by
    have t := (mem i).2
    rw [reg] at t
    simpa [x,r,dist_eq_norm] using mem_closedBall.mp t
  have far (i j) (ne : i ≠ j) : 2*r^2 ≤ dist (x i) (x j)^2 := by
    unfold x
    rw [sq,dist_sub_right]
    exact pow_le_pow_left₀ pos.le (h.sep _ (mem i).1 _ (mem j).1
      (fun eq => ne (e.symm.injective (Subtype.ext eq)))) 2
  obtain ⟨v,hv,ho,all⟩ := Sharp.antipodal (d := 2) (m := 4) rfl (by decide) x rp inside far
  refine ⟨c,r,rp,sq,reg,four,v,hv,ho,fun z => ?_⟩
  have ee : z ∈ S ↔ ∃ i, z-c = x i := by
    constructor
    · exact fun hz => ⟨e ⟨z,hz⟩,by simp [x]⟩
    · rintro ⟨i,hi⟩
      rw [sub_left_inj.mp (show z-c = (e.symm i).val-c from hi)]
      exact (e.symm i).property
  change z ∈ S ↔ _
  rw [ee,all]
  simp only [sub_eq_iff_eq_add]
  simp only [sub_eq_add_neg,add_comm c]

/-- Converse in circumcenter coordinates. The four vertices lie on the
circle in antipodal pairs, with squared side length twice the squared radius. -/
theorem square_converse {P : Finset (E 2)} {δ r : ℝ} {c : E 2}
    (h : Closest P δ) (card : P.card=4) (rp : 0 < r) (sq : 2*r^2=δ^2)
    (pts : ∀ z ∈ P, dist z c=r ∧ c+c-z ∈ P) :
    ∃ q, (disk 2).region q=closedBall c r ∧ (disk 2).family.Best P q ∧ (disk 2).W δ q=Real.pi/2 := by
  let C := disk 2
  let q := asCopy (⟨c,r,rp⟩ : Ball 2)
  have dp := h.pos
  have reg : C.region q=closedBall c r := disk_region q
  have n : C.family.n P q=4 := by
    change (hits P (C.region q)).card=4
    rw [reg,hits,Finset.filter_eq_self.mpr (fun z hz => mem_closedBall.mpr (pts z hz).1.le),card]
  have D : C.D q=2*r := by
    change r*diam (closedBall (0:E 2) 1)=_
    rw [diam_closedBall_eq _ one_pos.le]; ring
  refine ⟨q,reg,C.best_iff.mpr ⟨by omega,?_⟩,?_⟩
  · intro j hj
    let S := hits P (C.region j)
    have sub : S ⊆ P := Finset.filter_subset _ _
    have le : S.card ≤ 4 := (Finset.card_le_card sub).trans_eq card
    rw [Shape.rate,Shape.rate,n,D,Nat.cast_ofNat]
    change (S.card:ℝ)/C.D j^2 ≤ _
    rw [div_le_div_iff₀ (pow_pos (C.D_pos _) _) (by positivity)]
    by_cases low : S.card ≤ 2
    · have t : (S.card:ℝ) ≤ 2 := by exact_mod_cast low
      nlinarith [pow_le_pow_left₀ dp.le (C.feasible_span h hj) 2,mul_le_mul_of_nonneg_right t (sq_nonneg r)]
    let f := fun z => c+c-z
    have fi : Function.Injective f := fun _ _ e => sub_right_inj.mp e
    have inc : S.image f ⊆ P := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (pts x (sub hx)).2
    have overlap : ¬ Disjoint S (S.image f) := by
      intro dis
      have a := Finset.card_le_card (Finset.union_subset sub inc)
      rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ fi,card] at a
      omega
    obtain ⟨y,hy,hf⟩ := Finset.not_disjoint_iff.mp overlap
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
    have t := C.span_le j (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have a : dist x (f x)=2*r := by
      rw [dist_eq_norm,show x-f x=(2:ℝ) • (x-c) by unfold f; rw [two_smul]; abel,
        norm_smul,← dist_eq_norm,(pts x (sub hx)).1]; norm_num
    rw [a] at t
    exact mul_le_mul (by exact_mod_cast le) (pow_le_pow_left₀ (by positivity) t 2) (sq_nonneg _) (by norm_num)
  · change C.W δ q=_
    rw [C.W_eq,D,show C.a=Real.pi/2^2 by rw [← Plane.unit_area]; exact disk_a,div_pow,← sq]
    field_simp
end Density.PaperIV
