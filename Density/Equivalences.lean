module
public import Density.Consequences
@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace Density
variable {d : ℕ}
theorem Shape.transport_best (A B : Shape d) (sub : range B.region ⊆ range A.region)
    {p q : Copy d} (e : B.region q=A.region p) {P} (h : A.family.Best P p) :
    B.family.Best P q := by
  rw [← B.volume_iff]
  rw [← A.volume_iff] at h
  change 2 ≤ count P (B.region q) ∧ ∀ j, 2 ≤ count P (B.region j) →
    (count P (B.region j):ℝ)/volume.real (B.region j) ≤
      (count P (B.region q):ℝ)/volume.real (B.region q)
  rw [e]
  refine ⟨h.1,fun j hj => ?_⟩
  obtain ⟨i,hi⟩ := sub (mem_range_self j)
  rw [← hi] at hj ⊢
  exact h.2 i hj

theorem Shape.transport_volumes (A B : Shape d) (eq : range A.region=range B.region)
    (low : Bool) : A.volumes low ⊆ B.volumes low := by
  rintro _ ⟨P,δ,p,h,hp,rfl⟩
  obtain ⟨q,e⟩ := eq.le (mem_range_self p)
  refine ⟨P,δ,q,h,⟨A.transport_best B eq.ge e hp.1,?_⟩,by rw [Shape.W,Shape.W,e]⟩
  intro l j hj
  obtain ⟨i,u⟩ := eq.ge (mem_range_self j)
  change count P (B.region q) ≤ count P (B.region j)
  rw [e,← u]
  exact hp.2 l i (B.transport_best A eq.le u hj)

theorem Shape.ball_regions [NeZero d] (C : Shape d) {c r} (p : 0 < r)
    (e : C.carrier=closedBall c r) : range C.region=range (disk d).region := by
  have reg (q : Copy d) : C.region q=closedBall (q.act c) (q.r*r) := by
    have sur : Function.Surjective q.U.val := by
      apply LinearMap.surjective_of_injective (f := q.U.val.toLinearMap)
      intro x y h
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [← q.U.property.2,map_sub,show q.U.val x = q.U.val y from h,sub_self,norm_zero]
    rw [Shape.region,e]
    ext z
    constructor
    · rintro ⟨x,h,rfl⟩
      rw [mem_closedBall,Copy.scales]
      exact mul_le_mul_of_nonneg_left (mem_closedBall.mp h) q.pos.le
    · intro h
      obtain ⟨x,hx⟩ := sur (q.r⁻¹ • (z-q.b))
      have u : q.act x=z := by rw [Copy.act,hx,smul_inv_smul₀ q.pos.ne',add_sub_cancel]
      rw [← u,mem_closedBall,Copy.scales] at h
      exact ⟨x,mem_closedBall.mpr (le_of_mul_le_mul_left h q.pos),u⟩
  apply Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    exact ⟨asCopy ⟨q.act c,q.r*r,mul_pos q.pos p⟩,(disk_region _).trans (reg q).symm⟩
  · rintro _ ⟨q,rfl⟩
    let j : Copy d := ⟨q.b-(q.r/r) • q.U.val c,q.r/r,div_pos q.pos p,q.U⟩
    refine ⟨j,?_⟩
    rw [reg,disk_region,show j.act c=q.b from sub_add_cancel _ _,show j.r*r=q.r from div_mul_cancel₀ _ p.ne']

theorem PaperIV.disk_iff (C : Shape 2) (low : Bool) :
    sSup (C.volumes low) = (if low then 3*Real.pi/8 else Real.pi/2) ↔
      ∃ c r, 0 < r ∧ C.carrier=closedBall c r := by
  constructor
  · intro h
    apply only_disks C
    cases low
    · exact Or.inr h
    · exact Or.inl h
  rintro ⟨c,r,p,e⟩
  have a := C.ball_regions p e
  rw [Subset.antisymm (C.transport_volumes _ a low) ((disk 2).transport_volumes C a.symm low)]
  obtain ⟨l,u,_⟩ := theorem_1_6 2
  cases low
  · rw [u,Plane.unit_area]; norm_num [multipliers]; ring
  · rw [l,Plane.unit_area]; norm_num [multipliers]; ring

theorem PaperV.proposition_5_rho [NeZero d] (hd : 2 ≤ d) :
    IsGreatest {m : ℕ | 3 ≤ m ∧ Design.rho d m < threshold d m} (uniformK d) := by
  obtain ⟨⟨n,x,h⟩,max⟩ := proposition_5 hd
  constructor
  · refine ⟨n,?_⟩
    let a : Fin (uniformK d) := ⟨0,by omega⟩
    let b : Fin (uniformK d) := ⟨1,by omega⟩
    have ne : a ≠ b := by intro e; have t := congrArg Fin.val e; simp [a,b] at t
    let f := fun p : Fin (uniformK d) × Fin (uniformK d) => dist (x p.1) (x p.2)
    obtain ⟨p,_,le⟩ := Finset.univ.exists_max_image f ⟨(a,b),Finset.mem_univ _⟩
    have l : 1 ≤ f p := (h a b ne).1.trans (le (a,b) (Finset.mem_univ _))
    have u : p.1 ≠ p.2 := by intro e; simp [f,e] at l; linarith
    apply lt_of_le_of_lt _ (h _ _ u).2
    exact (Design.minimum (d := d) (by omega : 2 ≤ uniformK d)).2
      ⟨l,x,fun i j ij => ⟨(h _ _ ij).1,le (i,j) (Finset.mem_univ _)⟩⟩
  · rintro m ⟨hm,lt⟩
    obtain ⟨_,v,s⟩ := (Design.minimum (d := d) (m := m) (by omega)).1
    exact max ⟨hm,v,fun i j ne => ⟨(s i j ne).1,(s i j ne).2.trans_lt lt⟩⟩
end Density
