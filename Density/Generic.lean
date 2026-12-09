module
public import Density.PaperV
@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Classical Topology
namespace Density.Config
variable {m d : ℕ}
abbrev X (m d : ℕ) := Fin m → E d

/-- Every distance is strictly below B times every nonzero distance. -/
def Strict (B : ℝ) (x : X m d) : Prop :=
  ∀ i j k l, k ≠ l → dist (x i) (x j) < B * dist (x k) (x l)

theorem Strict.inj {B : ℝ} {x : X m d} (h : Strict B x) : Function.Injective x := by
  intro i j eq
  by_contra ne
  have a := h i i i j ne
  simp [eq] at a

theorem Strict.near {B : ℝ} {x : X m d} (h : Strict B x) :
    ∀ᶠ y in 𝓝 x, Strict B y := by
  unfold Strict
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
  by_cases e : k=l
  · simp [e]
  exact ((isOpen_lt (f := fun y : X m d => dist (y i) (y j))
    (g := fun y => B * dist (y k) (y l)) (by fun_prop) (by fun_prop)).eventually_mem
    (h i j k l e)).mono fun _ p _ => p

structure Test (m : ℕ) where
  i : Fin m
  j : Fin m
  k : Fin m
  a : Fin m
  b : Fin m
  c : Fin m
  ij : i ≠ j
  ik : i ≠ k
  ia : i ≠ a
  ib : i ≠ b
  ic : i ≠ c
  bc : b ≠ c
instance : Fintype (Test m) := Fintype.ofInjective
  (fun t => (t.i,t.j,t.k,t.a,t.b,t.c)) (by rintro ⟨⟩ ⟨⟩; simp)

def pass (t : Test m) : Set (X m d) :=
  {x | dist (x t.i) (x t.j) * dist (x t.b) (x t.c) ≠
       dist (x t.j) (x t.k) * dist (x t.a) (x t.b)}

theorem perturb (t : Test m) {x : X m d} (inj : Function.Injective x)
    {U : Set (X m d)} (hu : U ∈ 𝓝 x) : (U ∩ pass t).Nonempty := by
  by_cases good : x ∈ pass t
  · exact ⟨x,mem_of_mem_nhds hu,good⟩
  have eq := not_ne_iff.mp good
  let f := fun s : ℝ => Function.update x t.i (x t.j + s • (x t.i-x t.j))
  have cf : Continuous f := (continuous_update t.i).comp
    (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))
  have e : f 1 = x := by simp [f,add_comm (x t.j)]
  have mem : ∀ᶠ s in 𝓝[>] (1:ℝ), f s ∈ U :=
    ((cf.continuousAt (x := 1)).mono_left nhdsWithin_le_nhds).eventually (e.symm ▸ hu)
  obtain ⟨s,hs,gt⟩ := (mem.and self_mem_nhdsWithin).exists
  change 1 < s at gt
  refine ⟨f s,hs,?_⟩
  change dist (f s t.i) (f s t.j) * dist (f s t.b) (f s t.c) ≠
    dist (f s t.j) (f s t.k) * dist (f s t.a) (f s t.b)
  simp only [f,Function.update_self,Function.update_of_ne t.ij.symm,Function.update_of_ne t.ik.symm,
    Function.update_of_ne t.ia.symm,Function.update_of_ne t.ib.symm,Function.update_of_ne t.ic.symm,← eq]
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < s),
    ← dist_eq_norm,mul_assoc]
  exact (lt_mul_of_one_lt_left (mul_pos (dist_pos.mpr (inj.ne t.ij)) (dist_pos.mpr (inj.ne t.bc))) gt).ne'

def Generic (x : X m d) := ∀ t : Test m, x ∈ pass t

theorem generic_near {B : ℝ} {x : X m d} (h : Strict B x)
    {U : Set (X m d)} (hu : U ∈ 𝓝 x) : ∃ y ∈ U, Strict B y ∧ Generic y := by
  let V := interior U ∩ interior {y | Strict B y}
  have vo : IsOpen V := isOpen_interior.inter isOpen_interior
  have vx : x ∈ V := ⟨mem_interior_iff_mem_nhds.mpr hu,mem_interior_iff_mem_nhds.mpr h.near⟩
  have all (s : Finset (Test m)) : (V ∩ ⋂ t ∈ s, pass t).Nonempty := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,vx,by simp⟩
    | @insert t s _ ih =>
      obtain ⟨y,hy⟩ := ih
      have op (a : Test m) : IsOpen (pass (d := d) a) := isOpen_ne_fun (by fun_prop) (by fun_prop)
      have o := vo.inter (s.finite_toSet.isOpen_biInter (fun a _ => op a))
      have sy : Strict B y := interior_subset hy.1.2
      obtain ⟨z,⟨v,w⟩,g⟩ := perturb t sy.inj (o.mem_nhds hy)
      exact ⟨z,v,by simpa using And.intro g w⟩
  obtain ⟨y,⟨a,b⟩,w⟩ := all Finset.univ
  exact ⟨y,interior_subset a,interior_subset b,by simpa [Generic] using w⟩

/-- A strict contraction of a subset with at least three points cannot
land back among the generic points. An exclusive target vertex would
violate a test, and equal index sets would decrease their own diameter. -/
theorem no_contraction {x : X m d} (inj : Function.Injective x) (gen : Generic x)
    {k : ℕ} (hk : 3 ≤ k) (f : Fin k ↪ Fin m) (g : Fin k → Fin m)
    {r : ℝ} (hr : 0 ≤ r) (small : r < 1)
    (eq : ∀ i j, dist (x (f i)) (x (f j)) = r * dist (x (g i)) (x (g j))) : False := by
  have gi : Function.Injective g := by
    intro i j e
    have a := eq i j
    rw [e,dist_self,mul_zero] at a
    exact f.injective (inj (dist_eq_zero.mp a))
  have sub : Finset.univ.image f ⊆ Finset.univ.image g := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    by_contra no
    have miss (j) : f i ≠ g j := fun e => no (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩)
    obtain ⟨j,hj,l,hl,ne⟩ := Finset.one_lt_card.mp
      (show 1 < ((Finset.univ : Finset (Fin k)).erase i).card by simp; omega)
    let t : Test m := ⟨f i,f j,f l,g i,g j,g l,
      f.injective.ne (Finset.mem_erase.mp hj).1.symm,f.injective.ne (Finset.mem_erase.mp hl).1.symm,
      miss _,miss _,miss _,gi.ne ne⟩
    apply gen t
    change dist (x (f i)) (x (f j)) * dist (x (g j)) (x (g l)) =
      dist (x (f j)) (x (f l)) * dist (x (g i)) (x (g j))
    rw [eq,eq j l]; ring
  have same := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ gi,Finset.card_image_of_injective _ f.injective])
  have pre (i) : ∃ j, f j = g i := by
    have h : g i ∈ Finset.univ.image f := same.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
    simpa using h
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨⟨a,b⟩,_,mx⟩ := Finset.univ.exists_max_image
    (fun p : Fin k × Fin k => dist (x (f p.1)) (x (f p.2))) Finset.univ_nonempty
  obtain ⟨i,hi⟩ := pre a
  obtain ⟨j,hj⟩ := pre b
  have le : dist (x (g a)) (x (g b)) ≤ dist (x (f a)) (x (f b)) := by
    rw [← hi,← hj]; exact mx (i,j) (Finset.mem_univ _)
  let l : Fin k := ⟨1,by omega⟩
  have pos : 0 < dist (x (f a)) (x (f b)) :=
    (dist_pos.mpr (inj.ne (f.injective.ne (show (0:Fin k) ≠ l by simp [l])))).trans_le
      (mx (0,l) (Finset.mem_univ _))
  exact (lt_irrefl _ ((eq a b).trans_lt ((mul_le_mul_of_nonneg_left le hr).trans_lt
    (mul_lt_of_lt_one_left pos small))))
end Density.Config
