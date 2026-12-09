module
public import Density.PaperII
@[expose] public section
noncomputable section
open Metric Set Module
open scoped Classical
namespace Density.Sharp
variable {d : ℕ} {ι : Type}

/-- Rankin's orthoplex bound with the equality case. Project away from a
chosen vector. Only one other vector can disappear in the projection. -/
theorem rankin (V : Submodule ℝ (E d)) (S : Finset ι) (x : ι → E d)
    (mem : ∀ i ∈ S, x i ∈ V) (nz : ∀ i ∈ S, x i ≠ 0)
    (off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (x i) (x j) ≤ 0) :
    S.card ≤ 2 * finrank ℝ V ∧
    (S.card = 2 * finrank ℝ V → ∀ i ∈ S, ∃ j ∈ S, ∃ a : ℝ, a < 0 ∧ x j = a • x i) := by
  induction S using Finset.strongInductionOn generalizing V x with
  | _ S ih =>
    have step (i) (hi : i ∈ S) :
        S.card ≤ 2 * finrank ℝ V ∧
        (S.card = 2 * finrank ℝ V → ∃ j ∈ S, ∃ a : ℝ, a < 0 ∧ x j = a • x i) := by
      let W := V ⊓ (ℝ ∙ x i)ᗮ
      have p : 0 < inner ℝ (x i) (x i) := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (nz i hi))
      have lt : W < V := lt_of_le_of_ne inf_le_left (by
        intro he
        have t : x i ∈ W := he.symm ▸ mem i hi
        exact p.ne' (Submodule.mem_orthogonal_singleton_iff_inner_right.mp t.2))
      have dim := Submodule.finrank_lt_finrank_of_lt lt
      let a j := inner ℝ (x i) (x j) / inner ℝ (x i) (x i)
      let y j := x j - a j • x i
      have neg (j) (hj : j ∈ S.erase i) : a j ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (off i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm) p.le
      have vanish (j) (hj : j ∈ S.erase i) (h : y j = 0) : a j < 0 ∧ x j = a j • x i := by
        have e : x j = a j • x i := sub_eq_zero.mp h
        exact ⟨lt_of_le_of_ne (neg j hj) (fun z => nz j (Finset.mem_erase.mp hj).2 (by rw [e,z,zero_smul])),e⟩
      let Z := (S.erase i).filter (fun j => y j = 0)
      let T := (S.erase i).filter (fun j => ¬ y j = 0)
      have few : Z.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro j hj k hk
        obtain ⟨u,v⟩ := Finset.mem_filter.mp hj
        obtain ⟨w,z⟩ := Finset.mem_filter.mp hk
        obtain ⟨b,e⟩ := vanish j u v
        obtain ⟨c,f⟩ := vanish k w z
        by_contra ne
        have le := off j (Finset.mem_erase.mp u).2 k (Finset.mem_erase.mp w).2 ne
        rw [e,f,real_inner_smul_left,real_inner_smul_right,← mul_assoc] at le
        exact (mul_pos (mul_pos_of_neg_of_neg b c) p).not_ge le
      have sub : T ⊆ S.erase i := Finset.filter_subset _ _
      have bd : T.card ≤ 2 * finrank ℝ W := by
        refine (ih T (Finset.ssubset_of_subset_of_ssubset sub (Finset.erase_ssubset hi)) W y ?_
          (fun _ h => (Finset.mem_filter.mp h).2) ?_).1
        · intro j hj
          refine ⟨V.sub_mem (mem j (Finset.mem_erase.mp (sub hj)).2) (V.smul_mem _ (mem i hi)),
            Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
          rw [show y j = x j - a j • x i from rfl,inner_sub_right,real_inner_smul_right,
            show a j = inner ℝ (x i) (x j) / inner ℝ (x i) (x i) from rfl,
            div_mul_cancel₀ _ p.ne',sub_self]
        · intro j hj k hk ne
          have h := off j (Finset.mem_erase.mp (sub hj)).2 k (Finset.mem_erase.mp (sub hk)).2 ne
          have b := mul_nonneg_of_nonpos_of_nonpos (neg k (sub hk))
            (off i hi j (Finset.mem_erase.mp (sub hj)).2 (Finset.mem_erase.mp (sub hj)).1.symm)
          unfold y
          rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
            real_inner_smul_right,real_inner_smul_left,real_inner_comm (x i) (x j)]
          have eq : a k * inner ℝ (x i) (x i) = inner ℝ (x i) (x k) := div_mul_cancel₀ _ p.ne'
          nlinarith [congrArg (fun t => a j * t) eq]
      have count : Z.card + T.card = S.card - 1 :=
        (Finset.card_filter_add_card_filter_not (s := S.erase i) (fun j => y j = 0)).trans
          (Finset.card_erase_of_mem hi)
      have pos := Finset.card_pos.mpr ⟨i,hi⟩
      refine ⟨by omega,fun eq => ?_⟩
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
      obtain ⟨u,v⟩ := Finset.mem_filter.mp hj
      exact ⟨j,(Finset.mem_erase.mp u).2,a j,vanish j u v⟩
    refine ⟨?_,fun eq i hi => (step i hi).2 eq⟩
    rcases S.eq_empty_or_nonempty with e|⟨i,h⟩
    · simp [e]
    · exact (step i h).1

private theorem reps {m : ℕ} (dim : m=2*d) (f : Fin m → Fin m) (hf : Function.Involutive f) (ne : ∀ i, f i ≠ i) :
    ∃ g : Fin d → Fin m, Function.Injective g ∧ (∀ i j, f (g i) ≠ g j) ∧
      ∀ k, ∃ i, k = g i ∨ k = f (g i) := by
  let S := Finset.univ.filter (fun i => i < f i)
  let T := Finset.univ.filter (fun i => ¬ i < f i)
  have a (i) : i ∈ S ↔ i < f i := by simp [S]
  have b (i) : i ∈ T ↔ f i < i := by simp [T,le_iff_lt_or_eq,ne]
  have e : S.image f = T := by
    ext i
    rw [Finset.mem_image,b]
    constructor
    · rintro ⟨j,h,rfl⟩
      rw [hf j]; exact (a j).mp h
    · intro h; exact ⟨f i,(a _).mpr (by rwa [hf i]),hf i⟩
  have cnt : S.card + T.card = m := by
    simpa [S,T] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => i < f i)
  rw [← e,Finset.card_image_of_injective _ hf.injective] at cnt
  let u := S.equivFinOfCardEq (show S.card = d by omega)
  refine ⟨fun i => (u.symm i).val,Subtype.val_injective.comp u.symm.injective,?_,?_⟩
  · intro i j eq
    have h := (a _).mp (u.symm j).property
    change f (u.symm i).val = (u.symm j).val at eq
    rw [← eq,hf] at h
    exact (lt_asymm h ((a _).mp (u.symm i).property))
  · intro k
    rcases lt_or_gt_of_ne (ne k) with h|h
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (e.symm ▸ (b k).mpr h : k ∈ S.image f)
      exact ⟨u ⟨z,hz⟩,Or.inr (by simpa using he.symm)⟩
    · exact ⟨u ⟨k,(a k).mpr h⟩,Or.inl (by simp)⟩

theorem antipodal {m : ℕ} (dim : m=2*d) (hm : 3 ≤ m) (x : Fin m → E d) {r : ℝ} (p : 0 < r)
    (inside : ∀ i, ‖x i‖ ≤ r)
    (far : ∀ i j, i ≠ j → 2*r^2 ≤ dist (x i) (x j)^2) :
    ∃ v : Fin d → E d, (∀ i, ‖v i‖ = r) ∧
      (∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) ∧
      ∀ z, (∃ k, z = x k) ↔ ∃ i, z = v i ∨ z = -v i := by
  have sq (i) := pow_le_pow_left₀ (norm_nonneg _) (inside i) 2
  have apart (i j) (h : i ≠ j) := far i j h
  simp_rw [dist_eq_norm,norm_sub_sq_real] at apart
  have off (i j) (h : i ≠ j) : inner ℝ (x i) (x j) ≤ 0 := by linarith [apart i j h,sq i,sq j]
  have nz (i) : x i ≠ 0 := by
    obtain ⟨j,hj⟩ : ∃ j : Fin m, j ≠ i := by
      by_cases e : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro u; have v := congrArg Fin.val u; simp at v; omega⟩
      · exact ⟨⟨0,by omega⟩,by intro u; have v := congrArg Fin.val u; simp at v; omega⟩
    intro e
    have h := far i j hj.symm
    rw [e,dist_zero_left] at h
    nlinarith [sq j]
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    have h := far i j ne
    rw [eq,dist_self] at h
    nlinarith
  have h := (rankin ⊤ Finset.univ x (by simp) (fun i _ => nz i) (fun i _ j _ => off i j)).2
    (by simp [finrank_euclideanSpace,dim])
  have ex (i) : ∃ j, ∃ a : ℝ, a < 0 ∧ x j = a • x i := by
    obtain ⟨j,_,u⟩ := h i (Finset.mem_univ i)
    exact ⟨j,u⟩
  choose f a ha hx using ex
  have orth (i j) (ne : i ≠ j) (nf : f i ≠ j) : inner ℝ (x i) (x j) = 0 := by
    have b := off _ _ nf
    rw [hx,real_inner_smul_left] at b
    exact le_antisymm (off i j ne) (nonneg_of_mul_nonpos_right b (ha i))
  have full (i) : ‖x i‖ = r := by
    obtain ⟨j,hj⟩ : ∃ j : Fin m, j ≠ i ∧ j ≠ f i := by
      obtain ⟨j,_,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({i,f i} : Finset (Fin m)).card < Finset.univ.card by
          have h := Finset.card_insert_le i ({f i} : Finset (Fin m))
          simp only [Finset.card_singleton] at h
          rw [Finset.card_univ,Fintype.card_fin]; omega)
      exact ⟨j,by simpa using ne⟩
    nlinarith [apart i j hj.1.symm,orth i j hj.1.symm hj.2.symm,sq j,inside i,norm_nonneg (x i)]
  have ant (i) : x (f i) = -x i := by
    have u := full (f i)
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_neg (ha i),full] at u
    have t : a i = -1 := by
      apply mul_right_cancel₀ p.ne'
      linarith
    rw [hx,t,neg_one_smul]
  obtain ⟨g,gi,gn,all⟩ := reps dim f (fun i => inj (by rw [ant,ant,neg_neg])) (by
    intro i eq
    have t := ant i
    rw [eq] at t
    have h0 := real_inner_self_eq_norm_sq (x i)
    have h1 := congrArg (inner ℝ (x i)) t
    rw [inner_neg_right] at h1
    nlinarith [norm_pos_iff.mpr (nz i)])
  refine ⟨fun i => x (g i),fun i => full _,fun i j ne => orth _ _ (gi.ne ne) (gn i j),fun z => ⟨?_,?_⟩⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨i,rfl|rfl⟩ := all k
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr (ant _)⟩
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨g i,rfl⟩
    · exact ⟨f (g i),(ant _).symm⟩

theorem eight (x : Fin 8 → E 4) {r : ℝ} (p : 0 < r)
    (inside : ∀ i, ‖x i‖ ≤ r)
    (far : ∀ i j, i ≠ j → 2*r^2 ≤ dist (x i) (x j)^2) :
    ∃ v : Fin 4 → E 4, (∀ i, ‖v i‖ = r) ∧
      (∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) ∧
      ∀ z, (∃ k, z = x k) ↔ ∃ i, z = v i ∨ z = -v i := by
  exact antipodal (m := 8) (d := 4) rfl (by decide) x p inside far
end Density.Sharp

namespace Density.PaperII
theorem four_rigidity : FourRigidity := by
  intro P δ h b hb hn
  let S := hits P (closedBall b.c b.r)
  let e := S.equivFinOfCardEq (show S.card = 8 from hn)
  let x := fun i => (e.symm i).val - b.c
  have hp := h.pos
  have bp := b.pos
  have lo := Balls.lower h hb
  rw [hn,Nat.cast_ofNat] at lo
  have le : 2*b.r^2 ≤ δ^2 := by
    field_simp at lo
    nlinarith [sq_nonneg δ]
  have mem (i) := Finset.mem_filter.mp (e.symm i).property
  have inside (i) : ‖x i‖ ≤ b.r := by
    simpa [x,dist_eq_norm] using mem_closedBall.mp (mem i).2
  have far (i j) (ne : i ≠ j) : 2*b.r^2 ≤ dist (x i) (x j)^2 := by
    rw [show dist (x i) (x j) = dist (e.symm i).val (e.symm j).val from dist_sub_right ..]
    exact le.trans (pow_le_pow_left₀ hp.le (h.sep _ (mem i).1 _ (mem j).1
      (fun eq => ne (e.symm.injective (Subtype.ext eq)))) 2)
  obtain ⟨v,hv,ho,all⟩ := Sharp.eight x bp inside far
  refine ⟨v,hv,ho,fun z => ?_⟩
  have eq : z ∈ S ↔ ∃ i, z-b.c = x i := by
    constructor
    · exact fun hz => ⟨e ⟨z,hz⟩,by simp [x]⟩
    · rintro ⟨i,hi⟩
      rw [sub_left_inj.mp (show z-b.c = (e.symm i).val-b.c from hi)]
      exact (e.symm i).property
  change z ∈ S ↔ _
  rw [eq,all]
  simp only [sub_eq_iff_eq_add]
  simp only [sub_eq_add_neg,add_comm b.c]
end Density.PaperII
