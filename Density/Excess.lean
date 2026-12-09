module
public import Density.Realization
@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Classical Topology
namespace Density.PaperV
open Config
variable {d m : ℕ} [NeZero d]

theorem strict_realization : StrictRealization := by
  intro d _ _ m hm x h
  have s : Strict (threshold d m) x := by
    intro i j k l ne
    have p : 0 < threshold d m := by unfold threshold; positivity
    apply lt_of_lt_of_le _ (le_mul_of_one_le_right p.le (h k l ne).1)
    by_cases e : i=j
    · simpa [e] using p
    exact (h i j e).2
  obtain ⟨y,_,inj,C,all⟩ := realizes hm s univ_mem
  have hp : 2 ≤ (points y).card := by rw [card inj]; omega
  obtain ⟨δ,hδ⟩ := closest_exists hp
  obtain ⟨q,hq⟩ := C.selected_exists true hp
  have eq : C.family.n (points y) q = m := (congrArg Finset.card (all q hq.1)).trans (card inj)
  exact (maximum_count d true).2 (mem_iUnion.mpr ⟨C,points y,δ,q,hδ,hq,eq⟩)

theorem proposition_5 (hd : 2 ≤ d) : IsGreatest (strictCounts d) (uniformK d) :=
  proposition_5_of_realization strict_realization d hd

/-- Every upper bound on actual excess bounds every strict configuration.
Pass through the realization lemma in any neighborhood. -/
theorem transfer (hm : 3 ≤ m) {t : ℝ} (pos : 0 < t+1) (ub : t ∈ upperBounds (excess d))
    {x : X m d} (s : Strict (threshold d m) x) (i j k l : Fin m) (ne : k ≠ l) :
    dist (x i) (x j) ≤ (t+1)*dist (x k) (x l) := by
  by_cases e : i=j
  · rw [e,dist_self]; exact mul_nonneg pos.le dist_nonneg
  by_contra! gt
  have op : IsOpen {y : X m d | (t+1)*dist (y k) (y l) < dist (y i) (y j)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨y,hy,inj,C,all⟩ := realizes hm s (op.mem_nhds gt)
  have hp : 2 ≤ (points y).card := by rw [card inj]; omega
  obtain ⟨δ,hδ⟩ := closest_exists hp
  obtain ⟨q,hq⟩ := C.exists_best hp
  have inside (a) : y a ∈ hits (points y) (C.region q) := by rw [all q hq]; exact Config.mem _ _
  have le : dist (y i) (y j) / δ - 1 ≤ t :=
    ub ⟨C,points y,δ,q,y i,y j,hδ,hq,inside _,inside _,inj.ne e,rfl⟩
  exact (not_lt_of_ge (((div_le_iff₀ hδ.pos).mp (by linarith : dist (y i) (y j) / δ ≤ t+1)).trans
    (mul_le_mul_of_nonneg_left (hδ.sep _ (Config.mem _ _) _ (Config.mem _ _) (inj.ne ne)) pos.le))) hy

omit [NeZero d] in
/-- Move one vertex into another, keeping two distinct vertices fixed.
A strict gap would make the set of admissible parameters both open and
closed, although it contains zero and excludes one. -/
theorem collision (hm : 3 ≤ m) {B T : ℝ} (gap : T < B)
    {x : X m d} (s : Strict B x)
    (bound : ∀ y : X m d, Strict B y → ∀ i j k l, k ≠ l →
      dist (y i) (y j) ≤ T*dist (y k) (y l)) : False := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have bc : b ≠ c := by simp [b,c]
  let f := fun t : ℝ => Function.update x a (x a + t • (x b-x a))
  have cf : Continuous f := (continuous_update a).comp
    (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))
  let S := {t | Strict B (f t)}
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr (fun t ht =>
    (cf.continuousAt (x := t)).eventually (Strict.near (show Strict B (f t) from ht)))
  have cl : IsClosed S := by
    apply isClosed_of_closure_subset
    intro t ht
    have le (i j k l) (ne : k ≠ l) : dist (f t i) (f t j) ≤ T*dist (f t k) (f t l) := by
      have co (i) := (continuous_apply i).comp cf
      have closed := isClosed_le ((co i).dist (co j)) ((continuous_const (y := T)).mul ((co k).dist (co l)))
      exact closure_minimal (fun u hu => bound (f u) hu i j k l ne) closed ht
    intro i j k l ne
    have p : 0 < dist (f t b) (f t c) := by
      simpa [f,Function.update_of_ne ab.symm,Function.update_of_ne ac.symm] using dist_pos.mpr (s.inj.ne bc)
    have q : 0 < dist (f t k) (f t l) := lt_of_le_of_ne dist_nonneg (by
      intro e
      have v := le b c k l ne
      rw [← e,mul_zero] at v
      exact p.not_ge v)
    exact (le i j k l ne).trans_lt (mul_lt_mul_of_pos_right gap q)
  have zero : (0:ℝ) ∈ S := by simpa [S,f] using s
  have one : (1:ℝ) ∈ S := (IsClopen.eq_univ ⟨cl,op⟩ ⟨0,zero⟩).symm ▸ mem_univ _
  exact ab ((show Strict B (f 1) from one).inj (by simp [f,Function.update_of_ne ab.symm,add_comm (x a)]))

theorem exact_excess : ExactExcess := by
  intro d _
  refine ⟨excess_upper d,fun t ub => ?_⟩
  obtain ⟨C,hm⟩ := mem_iUnion.mp (maximum_count d false).1
  obtain ⟨P,δ,q,h,hq,eq⟩ := hm
  let S := hits P (C.region q)
  have lo : 2 ≤ S.card := hq.1.1
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card from lo)
  have l := (C.near (NeZero.pos d) h hq.1 hx hy ne).1
  have r : dist x y / δ - 1 ≤ t := ub ⟨C,P,δ,q,x,y,h,hq.1,hx,hy,ne,rfl⟩
  have pos : 0 < t+1 := by linarith
  change S.card = uniformL d at eq
  by_cases two : S.card = 2
  · rw [← eq,two,threshold]
    norm_num
    linarith
  by_contra! gap
  rw [← eq] at gap
  have lt : t+1 < threshold d S.card := by linarith
  let e := S.equivFin.symm
  let z := fun i => (e i).val
  have nz : Function.Injective z := Subtype.val_injective.comp e.injective
  have s : Strict (threshold d S.card) z := by
    intro i j k l' diff
    have low := h.sep (z k) (Finset.mem_filter.mp (e k).property).1
      (z l') (Finset.mem_filter.mp (e l').property).1 (nz.ne diff)
    have a : dist (z i) (z j) ≤ (t+1)*δ := by
      by_cases same : i=j
      · rw [same,dist_self]; exact (mul_pos pos h.pos).le
      have u : dist (z i) (z j)/δ - 1 ≤ t :=
        ub ⟨C,P,δ,q,z i,z j,h,hq.1,(e i).property,(e j).property,nz.ne same,rfl⟩
      exact (div_le_iff₀ h.pos).mp (by linarith)
    exact a.trans_lt ((mul_lt_mul_of_pos_right lt h.pos).trans_le
      (mul_le_mul_of_nonneg_left low (pos.trans lt).le))
  have three : 3 ≤ S.card := by omega
  exact collision three lt s (fun _ hy => transfer three pos ub hy)

theorem distance_supremum :
    sSup (excess d) = threshold d (uniformL d) - 1 := by
  obtain ⟨P,δ,q,h,hq,_⟩ := ((disk d).two_input false).1
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (hits P ((disk d).region q)).card from hq.1.1)
  exact (exact_excess d).csSup_eq ⟨_,_,P,δ,q,x,y,h,hq.1,hx,hy,ne,rfl⟩
end Density.PaperV
