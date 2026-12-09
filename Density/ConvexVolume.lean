module
public import Density.LinearLimit
public import Density.AllDimensions
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Classical Topology
namespace Density.Growth
def convexValues (d : ℕ) (low : Bool) : Set ℝ :=
  {v | ∃ C : Shape d, Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧ v ∈ C.volumes low}

theorem convex_sandwich (d : ℕ) [NeZero d] (low : Bool) :
    unitVol d / 2^d * (1-((d:ℝ)+1)*decay^d) * ((d:ℝ)+1)/2 ≤ sSup (convexValues d low) ∧
    sSup (convexValues d low) ≤ V d low := by
  obtain ⟨C,cv,int,lo⟩ := convex_growth d
  have sub : convexValues d low ⊆ ⋃ B : Shape d, B.volumes low := by
    rintro _ ⟨B,_,_,h⟩; exact mem_iUnion.mpr ⟨B,h⟩
  have bd : BddAbove (⋃ B : Shape d, B.volumes low) := by
    refine ⟨unitVol d * (uniformL d:ℝ) / 2^(d+1),?_⟩
    intro v hv
    obtain ⟨B,h⟩ := mem_iUnion.mp hv
    exact B.global_upper h
  have ne : (C.volumes low).Nonempty := ⟨_,(C.two_input low).2⟩
  have inc : C.volumes low ⊆ convexValues d low := fun _ h => ⟨C,cv,int,h⟩
  exact ⟨(lo low).trans (csSup_le_csSup (bd.mono sub) ne inc),csSup_le_csSup bd (ne.mono inc) sub⟩

theorem convex_asymptotics (low : Bool) :
    Tendsto (fun d : ℕ => sSup (convexValues d low) / ((d:ℝ)*unitVol d / 2^(d+1))) atTop (𝓝 1) := by
  have t := (tendsto_self_mul_const_pow_of_lt_one decay_pos.le decay_lt).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one decay_pos.le decay_lt)
  have b : Tendsto (fun d : ℕ => (1-((d:ℝ)+1)*decay^d)*(1+1/(d:ℝ))) atTop (𝓝 1) := by
    simpa [add_mul] using ((tendsto_const_nhds (x := (1:ℝ))).sub t).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b (PaperV.volume_asymptotics low)
  · filter_upwards [eventually_gt_atTop 0] with d hd
    let _ : NeZero d := ⟨hd.ne'⟩
    have p := unitVol_pos d
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ (convex_sandwich d low).1
    rw [pow_succ]; apply le_of_eq; field_simp
  · filter_upwards [eventually_gt_atTop 0] with d hd
    let _ : NeZero d := ⟨hd.ne'⟩
    have p := unitVol_pos d
    exact div_le_div_of_nonneg_right (convex_sandwich d low).2 (by positivity)

open Sector
theorem small_cylinder (n : ℕ) (hn : 3 ≤ n) :
    9*(28/100:ℝ)*(7/10)^n*unitVol n < unitVol (n+1) := by
  have pi : (14/5:ℝ) < Real.pi := by
    have h := Real.sin_le (show 0 ≤ Real.pi/4 by positivity)
    rw [Real.sin_pi_div_four] at h
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have v3 : unitVol 3 = 4*Real.pi/3 := by
    rw [unitVol,measureReal_def,EuclideanSpace.volume_ball_fin_three]
    norm_num
    ring_nf
    exact ENNReal.toReal_ofReal (by positivity)
  have v4 := vol_step 2
  rw [Plane.unit_area] at v4
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 5
    · interval_cases n
      · change _ < unitVol 4
        rw [v3,v4]; push_cast; nlinarith
      · change _ < unitVol (3+2)
        rw [vol_step 3,v4,v3]; push_cast; nlinarith
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    let _ : NeZero k := ⟨by omega⟩
    have t := ih k (by omega) (by omega)
    have p : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    rw [show k+2+1=k+1+2 by omega,vol_step (k+1),vol_step k,pow_add]
    push_cast
    field_simp
    linarith [mul_lt_mul_of_pos_right t (show 0 < (k:ℝ)+1+2 by linarith),
      mul_pos (show 0 < 100*((k:ℝ)+2)-49*(k+1+2) by linarith) (unitVol_pos (k+1))]

theorem cut_bound {n : ℕ} (hn : 3 ≤ n) (p : E (n+1)) (hp : ‖p‖^2=1/3) :
    9*volume.real {x | ‖x‖ < 1/2 ∧ 1 < dist x p} < (1/2:ℝ)^(n+1)*unitVol (n+1) := by
  let v := (-‖p‖⁻¹) • p
  have pp : 0 < ‖p‖ := by nlinarith [norm_nonneg p]
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr pp),inv_mul_cancel₀ pp.ne']
  let e : E (n+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let U := (ℝ ∙ (v-e))ᗮ.reflection
  have u : U v = e := Submodule.reflection_sub (hv.trans he.symm)
  let S := Ioo (36/100:ℝ) (1/2) ×ˢ ball (0:E n) (35/100)
  have sub : {x | ‖x‖ < 1/2 ∧ 1 < dist x p} ⊆ (split ∘ U) ⁻¹' S := by
    rintro x ⟨l,h⟩
    have t := U.inner_map_map v x
    rw [u] at t
    have a : (split (U x)).1 = -‖p‖⁻¹ * inner ℝ x p := by
      simpa [e,v,split,EuclideanSpace.inner_single_left,real_inner_smul_left,real_inner_comm p x] using t
    have b := norm_vec (split (U x)).1 (split (U x)).2
    rw [rejoin,U.norm_map] at b
    have z := pow_lt_pow_left₀ h zero_le_one (by decide : 2 ≠ 0)
    rw [dist_eq_norm,norm_sub_sq_real] at z
    have c : 36/100 < (split (U x)).1 := by
      rw [a,neg_mul,inv_mul_eq_div,← neg_div,lt_div_iff₀ pp]
      have pp2 : ‖p‖ < 578/1000 := by nlinarith
      nlinarith [norm_nonneg x]
    refine ⟨⟨c,?_⟩,mem_ball.mpr ?_⟩
    · change (split (U x)).1 < _
      nlinarith [sq_nonneg ‖(split (U x)).2‖,norm_nonneg x]
    · rw [dist_zero_right]
      change ‖(split (U x)).2‖ < _
      nlinarith [norm_nonneg x]
  have eq := (split_vol.comp U.measurePreserving).measure_preimage
    (show MeasurableSet S from measurableSet_Ioo.prod measurableSet_ball).nullMeasurableSet
  unfold S at eq
  rw [Measure.prod_prod,Real.volume_Ioo] at eq
  have le := measureReal_mono sub (eq.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
  rw [measureReal_def (s := (split ∘ U) ⁻¹' S),eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2-36/100),
    ← measureReal_def,ballVol _ (by norm_num : (0:ℝ)<35/100)] at le
  rw [
    show (35/100:ℝ)^n=(1/2)^n*(7/10)^n by rw [← mul_pow]; norm_num] at le
  rw [pow_succ]
  linarith [mul_lt_mul_of_pos_left (small_cylinder n hn) (by positivity : 0 < (1/2:ℝ)^n)]

theorem triangle {d : ℕ} [NeZero d] (hd : 4 ≤ d) :
    ∃ C : Shape d, Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧
      ∀ low, unitVol d/2^d < sSup (C.volumes low) := by
  obtain ⟨n,rfl⟩ : ∃ n,d=n+1 := ⟨d-1,by omega⟩
  let f := fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (n+1))
  have fi : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val (n+1)) e)
  let v := fun i => (Real.sqrt 2)⁻¹ • Simplex.point (some (f i))
  have sep (i j) (ne : i ≠ j) : dist (v i) (v j) = 1 := by
    unfold v
    rw [dist_smul₀,Simplex.sep (show some (f i) ≠ some (f j) by simp [fi.ne ne]),
      Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]
  obtain ⟨c,hc⟩ := centered_exact v sep
  let x := fun i => v i - c
  have norm (i) : ‖x i‖^2=1/3 := by
    have h := hc i
    norm_num at h
    unfold x
    linarith
  have eq (i j) (ne : i ≠ j) : dist (x i) (x j) = 1 := by
    unfold x; rw [dist_sub_right,sep i j ne]
  have inj : Function.Injective x := by
    intro i j e
    by_contra ne
    have a := eq i j ne
    simp [e] at a
  let P := Config.points x
  have card : P.card = 3 := Config.card inj
  obtain ⟨C,ec,cv,int,D,k⟩ := construction P (by omega) (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    linarith [norm i]) (by
    intro z hz w hw ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact eq i j (fun e => ne (congrArg x e)))
  let F := fun i => {z | ‖z‖ < 1/2 ∧ 1 < dist z (x i)}
  let B := ball (0:E (n+1)) (1/2)
  have cover : B ⊆ C.carrier ∪ ⋃ i, F i := by
    intro z hz
    apply or_iff_not_imp_right.mpr
    intro no
    rw [ec]
    apply subset_closure
    apply subset_convexHull ℝ _
    left
    refine ⟨ball_subset_closedBall hz,mem_iInter₂.mpr ?_⟩
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact mem_closedBall.mpr (le_of_not_gt fun lt => no
      (mem_iUnion.mpr ⟨i,⟨by simpa [B,mem_ball] using hz,lt⟩⟩))
  have fin : volume (C.carrier ∪ ⋃ i, F i) ≠ ⊤ := measure_ne_top_of_subset
    (union_subset_union_right _ (iUnion_subset fun _ => show F _ ⊆ closedBall 0 (1/2) from fun z hz =>
      mem_closedBall.mpr (by simpa using hz.1.le))) (C.compact.union (isCompact_closedBall _ _)).measure_ne_top
  have le := (measureReal_mono cover fin).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_iUnion_fintype_le F)))
  have t := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun i _ => cut_bound (show 3 ≤ n by omega) _ (norm i))
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  unfold B at le
  rw [ballVol _ (by norm_num)] at le
  have a : 2*(unitVol (n+1)/2^(n+1)) < 3*C.a := by
    rw [Shape.a,D,one_pow,div_one,show unitVol (n+1)/2^(n+1) =
      (1/2:ℝ)^(n+1)*unitVol (n+1) by rw [one_div,inv_pow,div_eq_inv_mul]]
    unfold F at le
    linarith
  have b : (3:ℝ) ≤ C.K := by exact_mod_cast (card.ge.trans k)
  have l := b.trans (Nat.cast_le.mpr C.constants.2.1)
  refine ⟨C,cv,int,fun low => ?_⟩
  cases low
  · rw [C.volume_suprema.2]; linarith [mul_le_mul_of_nonneg_left l C.a_pos.le]
  · rw [C.volume_suprema.1]; linarith [mul_le_mul_of_nonneg_left b C.a_pos.le]

theorem improves_high {d : ℕ} [NeZero d] (hd : 4 ≤ d) :
    ∃ C : Shape d, Convex ℝ C.carrier ∧ (interior C.carrier).Nonempty ∧
      sSup ((disk d).volumes true) < sSup (C.volumes true) ∧
      (5 ≤ d → sSup ((disk d).volumes false) < sSup (C.volumes false)) := by
  obtain ⟨C,cv,i,h⟩ := triangle hd
  obtain ⟨a,b,_⟩ := PaperIV.theorem_1_6 d
  refine ⟨C,cv,i,?_,fun gt => ?_⟩
  · rw [a]
    by_cases e : d = 4 <;> simpa [PaperIV.multipliers,e,show d ≠ 2 by omega,show d ≠ 3 by omega] using h true
  · rw [b]
    simpa [PaperIV.multipliers,show d ≠ 2 by omega,show d ≠ 3 by omega,show d ≠ 4 by omega] using h false
end Density.Growth
