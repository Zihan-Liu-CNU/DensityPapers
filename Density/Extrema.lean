module

public import Density.Volumes

@[expose] public section

noncomputable section
open Set
open scoped Classical
namespace Density.Shape
variable {d : ℕ} (C : Shape d) {P : Finset (E d)} {δ : ℝ} {q : Copy d}

/-- With low=true select the smallest count among ties. With low=false
keep all ties, since we take the supremum over their union. -/
def Selected (low : Bool) (P : Finset (E d)) (q : Copy d) :=
  C.family.Best P q ∧ (low = true → ∀ j, C.family.Best P j → C.family.n P q ≤ C.family.n P j)

def counts (low : Bool) : Set ℕ :=
  {m | ∃ P δ q, Closest P δ ∧ C.Selected low P q ∧ C.family.n P q = m}
def volumes (low : Bool) : Set ℝ :=
  {v | ∃ P δ q, Closest P δ ∧ C.Selected low P q ∧ C.W δ q = v}
def K := sSup (C.counts true)
def L := sSup (C.counts false)

theorem rate_eq {j} (hq : C.family.Best P q) (hj : C.family.Best P j) :
    C.rate P q = C.rate P j :=
  le_antisymm ((C.best_iff.mp hj).2 q hq.1) ((C.best_iff.mp hq).2 j hj.1)

theorem order_iff {j} (h : Closest P δ) (hq : C.family.Best P q) (hj : C.family.Best P j) :
    C.W δ q ≤ C.W δ j ↔ C.family.n P q ≤ C.family.n P j := by
  rw [C.factor h hq,C.factor h hj,C.rate_eq hq hj,
    div_le_div_iff_of_pos_right (mul_pos (C.rate_pos hj) (pow_pos h.pos _)),
    mul_le_mul_iff_of_pos_left C.a_pos,Nat.cast_le]

theorem selected_exists (low : Bool) (hp : 2 ≤ P.card) : ∃ q, C.Selected low P q := by
  obtain ⟨q,hq⟩ := C.exists_best hp
  let S : Set ℕ := {m | ∃ j, C.family.Best P j ∧ C.family.n P j = m}
  obtain ⟨j,hj,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,q,hq,rfl⟩)
  exact ⟨j,hj,fun _ k hk => he.le.trans (Nat.sInf_le (show C.family.n P k ∈ S from ⟨k,hk,rfl⟩))⟩

theorem two_input [NeZero d] (low : Bool) :
    2 ∈ C.counts low ∧ C.a ∈ C.volumes low := by
  obtain ⟨x,y,hn⟩ := exists_pair_ne (E d)
  let S : Finset (E d) := {x,y}
  have hs : S.card = 2 := Finset.card_pair hn
  obtain ⟨q,hq⟩ := C.selected_exists low hs.ge
  obtain ⟨δ,h⟩ := closest_exists hs.ge
  have he := le_antisymm ((show C.family.n S q ≤ S.card from Finset.card_filter_le S (· ∈ C.region q)).trans hs.le) hq.1.1
  have b := C.bounds h hq.1
  rw [he,Nat.cast_ofNat] at b
  exact ⟨⟨S,δ,q,h,hq,he⟩,⟨S,δ,q,h,hq,by linarith [b.1,b.2]⟩⟩

theorem min_volume [NeZero d] (low : Bool) : IsLeast (C.volumes low) C.a := by
  refine ⟨(C.two_input low).2,?_⟩
  rintro _ ⟨_,_,_,h,hq,rfl⟩
  exact (C.bounds h hq.1).1

theorem count_bounded (iso : Isodiametry d) (hd : 0 < d) (low : Bool) :
    BddAbove (C.counts low) := by
  refine ⟨cap d,?_⟩
  rintro _ ⟨_,_,_,h,hq,rfl⟩
  exact (C.universal iso hd h hq.1).2

/-- Target the denominator z = rate * t^d. This avoids taking limits of
optimizers. At z=2 the two-point tie can change the minimum count. -/
theorem realize [NeZero d] {low} (h : Closest P δ) (hq : C.Selected low P q)
    {z : ℝ} (hz : 2 ≤ z) (hz' : z ≤ C.rate P q * δ^d)
    (keep : low = true → 2 < z) :
    C.a * C.family.n P q / z ∈ C.volumes low := by
  have hr := C.rate_pos hq.1
  have hpos : 0 < z := by linarith
  let t := (z / C.rate P q) ^ (d : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hpos hr) _
  have he : t^d = z / C.rate P q := Real.rpow_inv_natCast_pow (div_pos hpos hr).le (NeZero.ne d)
  have eq : C.rate P q * t^d = z := by rw [he,mul_div_cancel₀ _ hr.ne']
  have htδ : t ≤ δ := le_of_pow_le_pow_left₀ (NeZero.ne d) h.pos.le
    (he.le.trans ((div_le_iff₀ hr).mpr (by linarith)))
  obtain ⟨A,_,ha,hb,hn,hall⟩ := C.extend h hq.1 ht htδ (eq.ge.trans' hz)
  have er : C.rate A q = C.rate P q := by rw [rate,hn,rate]
  refine ⟨A,t,q,ha,⟨hb,?_⟩,by rw [C.factor ha hb,er,eq,hn]⟩
  intro hl j hj
  rcases hall j hj with ⟨ho,he'⟩|⟨_,he'⟩
  · rw [hn,he']
    exact hq.2 hl j ho
  · linarith [keep hl]

theorem strict_base (h : Closest P δ) (hq : C.Selected true P q) (hn : 2 < C.family.n P q) :
    2 < C.rate P q * δ^d := by
  apply lt_of_le_of_ne (C.baseline h hq.1)
  intro he
  obtain ⟨j,hj,ht⟩ := (C.baseline_eq h hq.1).mp he.symm
  exact hn.not_ge ((hq.2 rfl j hj).trans ht.le)

theorem vol_upper {low : Bool} (hb : BddAbove (C.counts low)) :
    C.a * ((sSup (C.counts low) : ℕ) : ℝ) / 2 ∈ upperBounds (C.volumes low) := by
  rintro _ ⟨P,δ,q,h,hq,rfl⟩
  have hn := le_csSup hb (show C.family.n P q ∈ C.counts low from ⟨P,δ,q,h,hq,rfl⟩)
  exact (C.bounds h hq.1).2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) C.a_pos.le) two_pos.le)

/-- Paper IV, upper endpoint and its attainment. -/
theorem upper_attained [NeZero d] (hb : BddAbove (C.counts false)) :
    IsGreatest (C.volumes false) (C.a * C.L / 2) := by
  obtain ⟨P,δ,q,h,hq,he⟩ := Nat.sSup_mem ⟨2,(C.two_input false).1⟩ hb
  refine ⟨?_,C.vol_upper hb⟩
  unfold L
  rw [← he]
  exact C.realize h hq le_rfl (C.baseline h hq.1) (by simp)

private theorem approach [NeZero d] (h : Closest P δ) (hq : C.Selected true P q)
    (hn : 2 < C.family.n P q) {b : ℝ} (hb : C.a ≤ b)
    (hlt : b < C.a * C.family.n P q / 2) :
    ∃ v ∈ C.volumes true, b < v := by
  have hp := C.a_pos.trans_le hb
  have h1 := C.strict_base h hq hn
  have h2 : 2 < C.a * C.family.n P q / b := (lt_div_iff₀ hp).mpr (by linarith)
  obtain ⟨z,hz,hm⟩ := exists_between (lt_min h1 h2)
  exact ⟨_,C.realize h hq hz.le (lt_min_iff.mp hm).1.le (fun _ => hz),
    (lt_div_iff₀ (by linarith : 0 < z)).mpr (by
      linarith [(lt_div_iff₀ hp).mp (lt_min_iff.mp hm).2])⟩

/-- Paper IV, lower endpoint as a genuine least upper bound. -/
theorem lower_sup [NeZero d] (hb : BddAbove (C.counts true)) :
    IsLUB (C.volumes true) (C.a * C.K / 2) := by
  refine ⟨C.vol_upper hb,?_⟩
  intro b hbound
  have ha := hbound (C.two_input true).2
  obtain ⟨P,δ,q,h,hq,he⟩ := Nat.sSup_mem ⟨2,(C.two_input true).1⟩ hb
  unfold K
  rw [← he]
  by_contra! hlt
  by_cases hn : 2 < C.family.n P q
  · obtain ⟨v,hv,hv'⟩ := C.approach h hq hn ha hlt
    exact hv'.not_ge (hbound hv)
  · rw [le_antisymm (le_of_not_gt hn) hq.1.1,Nat.cast_ofNat] at hlt
    linarith

theorem lower_attained_iff [NeZero d] (hb : BddAbove (C.counts true)) :
    C.a * C.K / 2 ∈ C.volumes true ↔ C.K = 2 := by
  constructor
  · rintro ⟨P,δ,q,h,hq,he⟩
    have hn : C.family.n P q ≤ C.K := le_csSup hb ⟨P,δ,q,h,hq,rfl⟩
    have ha := C.a_pos
    have hv := (C.bounds h hq.1).2
    have heq : C.K = C.family.n P q := by
      apply le_antisymm _ hn
      have hh : (C.K : ℝ) ≤ C.family.n P q := le_of_mul_le_mul_left (by linarith) ha
      exact_mod_cast hh
    rw [heq]
    by_contra hne
    have hs := C.strict_base h hq (lt_of_le_of_ne hq.1.1 (Ne.symm hne))
    have hn' : 0 < (C.family.n P q : ℝ) := by
      exact_mod_cast (show 0 < C.family.n P q from lt_of_lt_of_le (by decide) hq.1.1)
    rw [C.factor h hq.1,heq] at he
    exact (div_lt_div_of_pos_left (mul_pos ha hn') two_pos hs).ne he
  · intro he
    rw [he,Nat.cast_ofNat,mul_div_cancel_right₀ _ two_ne_zero]
    exact (C.two_input true).2

theorem fixed_shape [NeZero d] (iso : Isodiametry d) :
    IsLUB (C.volumes true) (C.a * C.K / 2) ∧
    IsGreatest (C.volumes false) (C.a * C.L / 2) ∧
    (C.a * C.K / 2 ∈ C.volumes true ↔ C.K = 2) ∧ IsLeast (C.volumes false) C.a :=
  ⟨C.lower_sup (C.count_bounded iso (NeZero.pos d) _),
   C.upper_attained (C.count_bounded iso (NeZero.pos d) _),
   C.lower_attained_iff (C.count_bounded iso (NeZero.pos d) _),C.min_volume false⟩
end Density.Shape
