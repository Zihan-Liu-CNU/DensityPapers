module
public import Density.ConvexGrowth
public import Density.High
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Classical Topology
namespace Density.SecondOrder
open Sector MatrixBound
variable {d m : ℕ}

/-- Jung's dimension-free estimate, by varying the minimizing center
towards a farthest point. -/
theorem jung [NeZero m] (x : Fin m → E d) {D : ℝ} (p : 0 < D)
    (bd : ∀ i j, dist (x i) (x j) ≤ D) :
    ∃ c, ∀ i, ‖x i-c‖^2 ≤ D^2/2 := by
  let K := range x
  have k : IsCompact K := (finite_range x).isCompact
  have ne : K.Nonempty := range_nonempty _
  have b {a z} (ha : a ∈ K) (hz : z ∈ K) : dist a z ≤ D := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hz
    exact bd i j
  let g := fun c z : E d => dist z c ^ 2
  let R := fun c => sSup (g c '' K)
  have cont : Continuous R := k.continuous_sSup (f := g)
    (by change Continuous (fun z : E d × E d => dist z.2 z.1 ^ 2); fun_prop)
  have max (c) : ∃ z ∈ K, dist z c ^ 2 = R c := by
    have cg : Continuous (g c) := by unfold g; fun_prop
    obtain ⟨z,hz,h⟩ := k.exists_isMaxOn ne cg.continuousOn
    exact ⟨z,hz,le_antisymm (le_csSup (k.image cg).bddAbove (mem_image_of_mem _ hz))
      (csSup_le (ne.image _) (by rintro _ ⟨w,hw,rfl⟩; exact h hw))⟩
  obtain ⟨c,hc,low⟩ := (isCompact_closedBall (x 0) D).exists_isMinOn
    ⟨_,mem_closedBall_self p.le⟩ cont.continuousOn
  obtain ⟨z,hz,eq⟩ := max c
  have le (w) (hw : w ∈ K) : dist w c ^ 2 ≤ dist z c ^ 2 := by
    rw [eq]
    exact le_csSup (k.image (show Continuous (g c) by unfold g; fun_prop)).bddAbove (mem_image_of_mem _ hw)
  have step (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      dist z c ^ 2 ≤ D^2 - (1-t)*dist z c ^ 2 := by
    let a := (1-t) • c + t • z
    have ha : a ∈ closedBall (x 0) D := convex_closedBall (x 0) D hc
      (mem_closedBall.mpr (b hz (mem_range_self _))) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    obtain ⟨w,hw,he⟩ := max a
    have v : dist z c ^ 2 ≤ dist w a ^ 2 := by rw [eq,he]; exact low ha
    have ident : dist w a ^ 2 = (1-t)*dist w c^2+t*dist w z^2-t*(1-t)*dist z c^2 := by
      rw [dist_eq_norm,show w-a=(1-t) • (w-c)+t • (w-z) by unfold a; module,
        norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
        real_inner_smul_left,real_inner_smul_right,dist_eq_norm,dist_eq_norm,dist_eq_norm,
        show z-c=(w-c)-(w-z) by abel,norm_sub_sq_real (w-c) (w-z)]
      ring
    apply le_of_mul_le_mul_left _ ht.1
    linarith [mul_le_mul_of_nonneg_left (le w hw) (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (b hw hz) 2) ht.1.le]
  have mem : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
  have a : dist z c^2 ≤ D^2-(1-(0:ℝ))*dist z c^2 :=
    ContinuousWithinAt.closure_le (f := fun _ => dist z c^2) (g := fun t => D^2-(1-t)*dist z c^2)
      mem continuous_const.continuousWithinAt (by fun_prop) step
  exact ⟨c,fun i => by rw [← dist_eq_norm]; linarith [le _ (mem_range_self i)]⟩

theorem cylinder (d : ℕ) : unitVol (d+1) ≤ 2*unitVol d := by
  let S := Ioo (-1:ℝ) 1 ×ˢ ball (0:E d) 1
  have sub : ball (0:E (d+1)) 1 ⊆ split ⁻¹' S := by
    intro z hz
    have e := norm_vec (split z).1 (split z).2
    rw [rejoin] at e
    have a : ‖z‖ < 1 := by simpa [mem_ball] using hz
    refine ⟨⟨?_,?_⟩,mem_ball.mpr ?_⟩
    · nlinarith [sq_nonneg ‖(split z).2‖,norm_nonneg z]
    · nlinarith [sq_nonneg ‖(split z).2‖,norm_nonneg z]
    · rw [dist_zero_right]; nlinarith [sq_nonneg (split z).1,norm_nonneg z]
  have e := split_vol.measure_preimage (show MeasurableSet S from
    measurableSet_Ioo.prod measurableSet_ball).nullMeasurableSet
  unfold S at e
  rw [Measure.prod_prod,Real.volume_Ioo] at e
  norm_num at e
  have fin : volume (split ⁻¹' S) ≠ ⊤ := e.trans_ne (ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne)
  have a := measureReal_mono sub fin
  rw [measureReal_def,measureReal_def,e,ENNReal.toReal_mul] at a
  simpa [unitVol,measureReal_def] using a

/-- The two lifts and the cap average. Writing r=A/D cancels D^d. -/
theorem bootstrap [NeZero m] (x : Fin m → E d) {D A t : ℝ} (p : 0 < D) (pa : 0 < A)
    (count : (m:ℝ)=2*D^d)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ D)
    (pt : 0 ≤ t) (rel : 1-A⁻¹^2 ≤ t)
    (small : B (d+2)*t^3*(1+t) ≤ 1/2)
    (big : ((d:ℝ)+1)*(4*B (d+2)) < A^d) : D < A := by
  by_contra! le
  obtain ⟨c,hc⟩ := jung x p (fun i j => by
    by_cases e : i=j
    · simpa [e] using p.le
    exact (sep i j e).2)
  let R := Real.sqrt (D^2/2)
  have pr : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  have sq : R^2 = D^2/2 := Real.sq_sqrt (by positivity)
  let v := fun i => lift (x i-c) R
  have u (i) : ‖v i‖ = 1 := lift_unit pr (Real.le_sqrt_of_sq_le (hc i))
  let r := A/D
  have rp : 0 < r := div_pos pa p
  have ru : r ≤ 1 := (div_le_one p).mpr le
  let h := Real.sqrt (1-r^2)
  have ph : 0 ≤ h := Real.sqrt_nonneg _
  have e : h^2+r^2=1 := by unfold h; rw [Real.sq_sqrt (by nlinarith)]; ring
  have bound (z) : (Finset.univ.filter (fun i => z ∈ cone (v i) h)).card ≤ ⌊4*B (d+2)⌋₊ := by
    let S := Finset.univ.filter (fun i => z ∈ cone (v i) h)
    let a := ‖z‖⁻¹ • z
    let y := fun i : Fin S.card => v (S.equivFin.symm i).val - h • a
    let w := fun i => lift (y i) r
    have norm (i) : ‖w i‖ = 1 := by
      apply lift_unit rp
      let j := S.equivFin.symm i
      obtain ⟨n,l⟩ := axis ph (Finset.mem_filter.mp j.property).2
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) rp.le
      change ‖v j.val-h • a‖^2 ≤ _
      rw [norm_sub_sq_real,u,real_inner_smul_right,real_inner_comm a,norm_smul,
        show ‖a‖=1 from n,Real.norm_eq_abs,abs_of_nonneg ph]
      change h < inner ℝ a (v j.val) at l
      nlinarith [mul_le_mul_of_nonneg_left l.le ph]
    have off (i j) (ne : i ≠ j) : inner ℝ (w i) (w j) ≤ t := by
      let l := (S.equivFin.symm i).val
      let k := (S.equivFin.symm j).val
      have diff : l ≠ k := fun eq => ne (S.equivFin.symm.injective (Subtype.ext eq))
      have b := lift_dist pr (x l-c) (x k-c)
      rw [dist_sub_right,sq] at b
      have g := lift_dist rp (y i) (y j)
      rw [show dist (y i) (y j) = dist (v l) (v k) from dist_sub_right ..] at g
      have f : 2*A⁻¹^2 ≤ dist (w i) (w j)^2 := by
        apply le_trans _ g
        apply le_trans _ (div_le_div_of_nonneg_right b (sq_nonneg r))
        apply le_trans _ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ zero_le_one (sep l k diff).1 2) (by positivity)) (sq_nonneg r))
        unfold r
        field_simp; exact le_rfl
      rw [dist_eq_norm,norm_sub_sq_real,norm,norm] at f
      linarith
    exact Nat.le_floor (one_sided w norm pt off small)
  have b := average v h _ _ (fun i => sector_lower (u i) ph rp e) bound
  rw [Fintype.card_fin,count,← mul_div_assoc,div_le_iff₀ (by positivity)] at b
  have a := Nat.floor_le (show 0 ≤ 4*B (d+2) by unfold B; positivity)
  have loss := mul_le_mul_of_nonneg_right (mul_le_mul a (cylinder d) (unitVol_pos _).le
    (show 0 ≤ 4*B (d+2) by unfold B; positivity)) (show 0 ≤ (d:ℝ)+1 by positivity)
  have eq : D^d*r^d=A^d := by rw [← mul_pow,show D*r=A by unfold r; field_simp]
  linarith [mul_lt_mul_of_pos_right big (unitVol_pos d),congrArg (fun z => z*unitVol d) eq]
end Density.SecondOrder
