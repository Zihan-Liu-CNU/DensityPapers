module
public import Density.CountLimits
@[expose] public section
noncomputable section
open Real Filter Set Metric
open scoped Classical Topology
namespace Density.Design
set_option maxHeartbeats 1100000
variable {d m k t : ℕ}

/-- Normalizing the minimum separation to at least one yields the same minimum
as the diameter/separation ratio, by uniform scaling. -/
def widths (d m : ℕ) : Set ℝ :=
  {D | 1 ≤ D ∧ ∃ x : Fin m → E d, ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ D}
def rho (d m : ℕ) := sInf (widths d m)

theorem line [NeZero d] : (m:ℝ)+1 ∈ widths d m := by
  let v := Witness.vertex ((0:Fin d),true)
  refine ⟨by simp,fun i => (i.val:ℝ) • v,fun i j ne => ?_⟩
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,show ‖v‖=1 from Witness.norm_vertex _,mul_one]
  have e : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have u : (i.val:ℝ) < m := by exact_mod_cast i.isLt
  have w : (j.val:ℝ) < m := by exact_mod_cast j.isLt
  rcases lt_or_gt_of_ne e with h|h
  · have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · have l : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]

theorem minimum [NeZero d] (hm : 2 ≤ m) : IsLeast (widths d m) (rho d m) := by
  let B := (m:ℝ)+1
  let S : Set (ℝ × (Fin m → E d)) :=
    (Icc 1 B ×ˢ univ.pi (fun _ => closedBall 0 B)) ∩
    ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {p | 1 ≤ dist (p.2 i) (p.2 j) ∧ dist (p.2 i) (p.2 j) ≤ p.1}
  have compact : IsCompact S := by
    apply (isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_closedBall _ _))).inter_right
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    have h : Continuous (fun p : ℝ × (Fin m → E d) => dist (p.2 i) (p.2 j)) := by fun_prop
    exact (isClosed_le (continuous_const (y := (1:ℝ))) h).inter (isClosed_le h continuous_fst)
  have lift (D) (h : D ∈ widths d m) (le : D ≤ B) : ∃ x, (D,x) ∈ S := by
    obtain ⟨p,x,sep⟩ := h
    let a : Fin m := ⟨0,by omega⟩
    refine ⟨fun i => x i-x a,⟨⟨p,le⟩,?_⟩,mem_iInter.mpr (fun i =>
      mem_iInter.mpr (fun j => mem_iInter.mpr (fun ne => ?_)))⟩
    · intro i _
      apply mem_closedBall.mpr
      change dist (x i-x a) 0 ≤ B
      rw [dist_zero_right,← dist_eq_norm]
      by_cases e : i=a
      · rw [e,dist_self]; linarith
      exact (sep i a e).2.trans le
    · simpa only [mem_ofPred_eq,dist_sub_right] using sep i j ne
  obtain ⟨x,hx⟩ := lift B line le_rfl
  obtain ⟨p,hp,low⟩ := compact.exists_isMinOn ⟨_,hx⟩ continuous_fst.continuousOn
  have l : IsLeast (widths d m) p.1 := by
    refine ⟨⟨hp.1.1.1,p.2,fun i j ne => mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hp.2 i) j) ne⟩,?_⟩
    intro D h
    rcases le_total D B with le|le
    · obtain ⟨y,hy⟩ := lift D h le
      exact low hy
    exact hp.1.1.2.trans le
  rw [rho,l.csInf_eq]
  exact l

theorem lower_width [NeZero d] (hk : 3 ≤ k) :
    √(k:ℝ)-2 ≤ ((d:ℝ)+k)*(rho d (d+k)-1) := by
  obtain ⟨h,x,sep⟩ := (minimum (d := d) (m := d+k) (by omega)).1
  obtain ⟨s,sp,le,b⟩ := Frame.finite_bound x (by omega) h sep
  push_cast at le b
  have sq : √(k:ℝ) ≤ s := (sqrt_le_iff).mpr ⟨by linarith,by linarith⟩
  have e : 2/(s^2+s-2) ≤ 2 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  unfold Frame.f at b
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (zero_lt_one.trans_le h))
    (show 0 ≤ (d:ℝ)+k by positivity)]

theorem upper_width [NeZero d] {q : ℕ} (ht : 2 ≤ t) (hq : 2 ≤ q) (co : cop q t)
    (kq : k ≤ q^2) (hk : 2 ≤ k) (hp : 0 < repeats d q t) (sm : alpha d q t < 1) :
    rho d (d+k)-1 ≤ alpha d q t/(1-alpha d q t) := by
  let a := alpha d q t
  have ap : 0 ≤ a := by
    have : 0 ≤ (t:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ t by omega))
    unfold a alpha; positivity
  have p := sub_pos.mpr sm
  obtain ⟨x,h⟩ := (lemma_10 hq ht co hp).interval ap sm
  have hq' : 1+a/(1-a) ∈ widths d (d+k) := by
    have le : ratio a ≤ 1+a/(1-a) := by
      have pos : 0 < 1-a := p
      rw [show 1+a/(1-a)=1/(1-a) by field_simp; ring]
      apply (sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      field_simp; nlinarith [sq_nonneg a]
    let e := Nat.add_le_add_left kq d
    refine ⟨le_add_of_nonneg_right (div_nonneg ap p.le),fun i => x (Fin.castLE e i),fun i j ne => ?_⟩
    exact ⟨(h _ _ ((Fin.castLE_injective e).ne ne)).1,(h _ _ ((Fin.castLE_injective e).ne ne)).2.trans le⟩
  have b := (minimum (d := d) (m := d+k) (by omega)).2 hq'
  change rho d (d+k)-1 ≤ a/(1-a)
  linarith

def side (t k : ℕ) := 1+⌊(√(k:ℝ)+t.factorial)/t.factorial⌋₊*t.factorial
theorem side_spec (t k : ℕ) : cop (side t k) t ∧ √(k:ℝ) ≤ side t k ∧
    (side t k:ℝ) ≤ √(k:ℝ)+t.factorial+1 := by
  refine ⟨fun i hi it => Nat.Coprime.of_dvd_left (Nat.dvd_factorial hi it.le)
    ((Nat.coprime_add_mul_right_right _ 1 _).mpr (Nat.coprime_one_right _)),?_⟩
  have p : 0 < (t.factorial:ℝ) := by exact_mod_cast t.factorial_pos
  have a := (le_div_iff₀ p).mp (Nat.floor_le (show 0 ≤ (√(k:ℝ)+t.factorial)/t.factorial by positivity))
  have b := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((√(k:ℝ)+t.factorial)/t.factorial))
  unfold side; push_cast; constructor <;> linarith

theorem row_error (hq : 2 ≤ q) (ht : 2 ≤ t) :
    (d:ℝ)-2*t*q^2 ≤ rows d q t ∧ (rows d q t:ℝ) ≤ d+(q:ℝ)^2 := by
  obtain ⟨a,b⟩ := order_range hq
  have op : 0 < order q := by omega
  have p : 0 < t*q*order q := by positivity
  have le : t*q*order q ≤ 2*t*q^2 := by
    calc
      _ ≤ t*q*(2*q) := by gcongr
      _ = _ := by ring
  have h := Nat.lt_mul_div_succ (d+q^2) p
  rw [mul_add,mul_one] at h
  have lo : d ≤ rows d q t + 2*t*q^2 := by unfold rows repeats; omega
  have hi : rows d q t ≤ d+q^2 := by unfold rows repeats; rw [mul_comm]; exact Nat.div_mul_le_self _ _
  exact ⟨sub_le_iff_le_add.mpr (by exact_mod_cast lo),by exact_mod_cast hi⟩
end Density.Design
