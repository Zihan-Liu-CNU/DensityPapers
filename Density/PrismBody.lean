module
public import Density.Antiprism
@[expose] public section
noncomputable section
open Metric Set MeasureTheory
open scoped Classical
namespace Density.Prism
set_option maxHeartbeats 1400000
def rad : ℝ := 7501/10000
def seed := closedBall (0:E 3) rad ∪ (P : Set (E 3))
def hull := closure (convexHull ℝ seed)
theorem inc : seed ⊆ hull := (subset_convexHull ℝ _).trans subset_closure
theorem small {a} (h : a ∈ closedBall (0:E 3) rad) : ‖a‖ ≤ rad := by simpa [mem_closedBall] using h
theorem inside {a} (h : a ∈ seed) : ‖a‖ ≤ R := by
  rcases h with h|h
  · have u := small h; unfold rad at u; nlinarith [radius.1,radius.2.1]
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  nlinarith [norm i,radius.1,radius.2.1]
theorem enclosed : hull ⊆ closedBall 0 R :=
  closure_minimal (convexHull_min (fun _ h => by simpa [mem_closedBall] using inside h)
    (convex_closedBall _ _)) isClosed_closedBall
theorem compact : IsCompact hull := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure enclosed
theorem diameter : diam hull ≤ 1575/1000 := by
  have h (a) (ha : a ∈ seed) (b) (hb : b ∈ seed) : dist a b ≤ 1575/1000 := by
    have u := inside ha
    have v := inside hb
    have t : dist a b ≤ ‖a‖+‖b‖ := by simpa using dist_triangle a 0 b
    rcases ha with ha|ha
    · have g := small ha; unfold rad at g; linarith [radius.2.2]
    rcases hb with hb|hb
    · have g := small hb; unfold rad at g; linarith [radius.2.2]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    linarith [bound i j]
  have ext (a : E 3) (p : ∀ b ∈ seed, dist b a ≤ 1575/1000) :
      hull ⊆ closedBall a (1575/1000) :=
    closure_minimal (convexHull_min (fun _ hb => mem_closedBall.mpr (p _ hb))
      (convex_closedBall _ _)) isClosed_closedBall
  apply diam_le_of_forall_dist_le (by norm_num)
  intro a ha b hb
  exact mem_closedBall.mp (ext b (fun c hc => (dist_comm c b).le.trans
    (mem_closedBall.mp (ext c (fun z hz => h z hz c hc) hb))) ha)

def per (a b c : E 3) := dist a b+dist b c+dist c a
theorem cycle (a b c) : per a b c=per b c a := by unfold per; ring
theorem ball_per {a b c} (ha : a ∈ closedBall (0:E 3) rad) (hb : b ∈ seed) (hc : c ∈ seed) :
    per a b c ≤ 4157/1000 := by
  have u := small ha
  unfold rad at u
  have v := pow_le_pow_left₀ (norm_nonneg _) (inside hb) 2
  have w := pow_le_pow_left₀ (norm_nonneg _) (inside hc) 2
  have e : dist a b ^2 + dist b c ^2 + dist c a ^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
    have t := sq_nonneg ‖a+b+c‖
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_comm c a] at t
    simp only [dist_eq_norm,norm_sub_sq_real]
    linarith
  unfold per
  nlinarith [radius.2.1,norm_nonneg a,sq_nonneg (dist a b-dist b c),
    sq_nonneg (dist b c-dist c a),sq_nonneg (dist c a-dist a b)]
theorem seed_per (a) (ha : a ∈ seed) (b) (hb : b ∈ seed) (c) (hc : c ∈ seed) :
    per a b c ≤ 4157/1000 := by
  by_cases u : a ∈ closedBall 0 rad
  · exact ball_per u hb hc
  by_cases v : b ∈ closedBall 0 rad
  · rw [cycle]; exact ball_per v hc ha
  by_cases w : c ∈ closedBall 0 rad
  · rw [← cycle c]; exact ball_per w ha hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (ha.resolve_left u)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hb.resolve_left v)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (hc.resolve_left w)
  have le (i j) (h : ds i j ≤ (101/100)^2) : dist (x i) (x j) ≤ 101/100 := by
    have p : (ds i j:ℝ) ≤ (101/100)^2 := by
      have e := Rat.cast_le (K := ℝ) |>.mpr h
      push_cast at e; exact e
    nlinarith [distance i j]
  unfold per
  rcases triples i j k with h|h|h
  · linarith [le _ _ h,bound j k,bound k i]
  · linarith [le _ _ h,bound i j,bound k i]
  · linarith [le _ _ h,bound i j,bound j k]
theorem extend (b c) (h : ∀ a ∈ seed, per a b c ≤ 4157/1000) :
    ∀ a ∈ hull, per a b c ≤ 4157/1000 := by
  have cv : Convex ℝ {a | per a b c ≤ 4157/1000} := by
    intro a ha z hz u v hu hv eq
    have bd (p : E 3) : dist (u • a + v • z) p ≤ u*dist a p + v*dist z p := by
      have e : u • a+v • z-p = u • (a-p)+v • (z-p) := by
        have t : u • p+v • p=p := by rw [← add_smul,eq,one_smul]
        rw [smul_sub,smul_sub]; nth_rw 1 [← t]; abel
      simp only [dist_eq_norm,e]
      simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv] using
        norm_add_le (u • (a-p)) (v • (z-p))
    change per a b c ≤ _ at ha
    change per z b c ≤ _ at hz
    change per _ b c ≤ _
    unfold per at *
    rw [dist_comm c] at ha hz ⊢
    linarith [bd b,bd c,mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hz hv,
      congrArg (· * dist b c) eq]
  exact fun _ ha => closure_minimal (convexHull_min (fun a ha => h a ha) cv)
    (isClosed_le (by unfold per; fun_prop) continuous_const) ha

theorem perimeter (a) (ha : a ∈ hull) (b) (hb : b ∈ hull) (c) (hc : c ∈ hull) :
    per a b c ≤ 4157/1000 := by
  refine extend b c (fun u hu => ?_) a ha
  rw [cycle]
  refine extend c u (fun v hv => ?_) b hb
  rw [cycle]
  exact extend u v (fun w hw => seed_per w hw u hu v hv) c hc

theorem volume_three : unitVol 3 = 4*Real.pi/3 := by
  rw [unitVol,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal,Real.pi_pos.le]
  ring_nf
  exact ENNReal.toReal_ofReal (by positivity)
theorem ball_inc : ball (0:E 3) rad ⊆ hull := ball_subset_closedBall.trans (subset_union_left.trans inc)
theorem large : 9*Real.pi/16 < volume.real hull := by
  apply lt_of_lt_of_le _ (measureReal_mono ball_inc compact.measure_ne_top)
  rw [ballVol _ (by unfold rad; norm_num),volume_three,rad]
  linarith [Real.pi_pos]
def body := shapeOfCompact hull compact ((by positivity : 0 < 9*Real.pi/16).trans large)
end Density.Prism
