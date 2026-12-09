module

public import Mathlib
public import UniformLSI.Lib.HighRow.Moll
public import UniformLSI.Lib.Core.CoverMeasure
public import UniformLSI.Lib.GroundState.Defs

/-!
# Extending a smooth-test inequality to Lipschitz tests

If `∫ w v² dP ≤ A ∫ ∑_{i ∈ S, c} (∂_{i,c} v)² dP + B ∫ v² dP` holds for every smooth labeled test
`v`, for a bounded measurable weight `w` and a finite `P ≪ m^{⊗N}`, then it holds for every `v`
whose lift to the cover is Lipschitz, with the cover gradient `covGrad v`.  The proof mollifies
the lift on the cover (`Moll`) and passes to the limit by dominated convergence; Lebesgue-null
sets of the cover are `P`-null after `coverRep`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.HighRow

open UniformLSI UniformLSI.Lib.Core UniformLSI.Lib.GroundState

noncomputable section

variable {d N : ℕ}

/-- Coordinate hyperplanes are null in the cover. -/
theorem volume_coord_eq' (c : Fin N × Fin d) (a : ℝ) :
    (volume : Measure (Cover d N)) {y | y c = a} = 0 := by
  have h := (PiLp.volume_preserving_ofLp (Fin N × Fin d)).measure_preimage
    (s := {f : Fin N × Fin d → ℝ | f c = a})
    (measurableSet_eq_fun (measurable_pi_apply c) measurable_const).nullMeasurableSet
  rw [volume_pi, Measure.pi_hyperplane] at h
  exact h

/-- The boundary `(0,1]^{Nd} \ (0,1)^{Nd}` is null. -/
theorem volume_cubeIoc_diff :
    (volume : Measure (Cover d N)) (cubeIoc d N \ cubeIoo d N) = 0 := by
  refine measure_mono_null (t := ⋃ c : Fin N × Fin d, {y : Cover d N | y c = 1}) ?_
    (measure_iUnion_null fun c => volume_coord_eq' c 1)
  rintro y ⟨hy1, hy2⟩
  simp only [cubeIoo, Set.mem_ofPred_eq, not_forall] at hy2
  obtain ⟨c, hc⟩ := hy2
  have hyc := hy1 c
  refine Set.mem_iUnion.2 ⟨c, ?_⟩
  simp only [Set.mem_ofPred_eq]
  simp only [Set.mem_Ioc] at hyc
  simp only [Set.mem_Ioo, not_and, not_lt] at hc
  exact le_antisymm hyc.2 (hc hyc.1)

/-- **Null-set transfer**: a property holding Lebesgue-a.e. on the cover holds `P`-a.e. at the
representatives, for any `P ≪ m^{⊗N}`. -/
theorem ae_coverRep {P : Measure (Config d N)} (hP : P ≪ configHaar d N) {Q : Cover d N → Prop}
    (hQ : ∀ᵐ y ∂(volume : Measure (Cover d N)), Q y) : ∀ᵐ X ∂P, Q (coverRep X) := by
  set B := toMeasurable (volume : Measure (Cover d N)) {y | ¬ Q y} with hBdef
  have hB0 : (volume : Measure (Cover d N)) B = 0 := by
    rw [hBdef, measure_toMeasurable]; exact ae_iff.1 hQ
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hS : MeasurableSet (coverRep ⁻¹' B : Set (Config d N)) := Calculus.measurable_coverRep hBm
  have h1 : configHaar d N (coverRep ⁻¹' B) = 0 := by
    rw [← measurePreserving_coverProj.measure_preimage hS.nullMeasurableSet,
      Measure.restrict_apply (measurePreserving_coverProj.measurable hS)]
    refine measure_mono_null (t := B ∪ (cubeIoc d N \ cubeIoo d N)) ?_
      (measure_union_null hB0 volume_cubeIoc_diff)
    rintro y ⟨hy, hyc⟩
    by_cases ho : y ∈ cubeIoo d N
    · left
      have e : coverRep (coverProj y) = y := coverRep_coverProj_of_mem ho
      have hy' : coverRep (coverProj y) ∈ B := hy
      rwa [e] at hy'
    · right; exact ⟨hyc, ho⟩
  have h2 : P (coverRep ⁻¹' B) = 0 := hP h1
  rw [ae_iff]
  exact measure_mono_null (t := coverRep ⁻¹' B)
    (fun X hX => subset_toMeasurable _ {y | ¬ Q y} hX) h2

theorem abs_apply_le_norm (x : Cover d N) (c : Fin N × Fin d) : |x c| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x c
  simpa [Real.norm_eq_abs] using this

theorem norm_gradient_le_of_lipschitz {F : Cover d N → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (y : Cover d N) : ‖gradient F y‖ ≤ K := by
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hF

theorem measurable_gradient_comp_coverRep {F : Cover d N → ℝ} (hF : ContDiff ℝ 1 F) :
    Measurable (fun X : Config d N => gradient F (coverRep X)) := by
  unfold gradient
  exact ((InnerProductSpace.toDual ℝ (Cover d N)).symm.continuous.comp
    (hF.continuous_fderiv (by simp))).measurable.comp Calculus.measurable_coverRep

/-- **Extension of a smooth-test inequality to Lipschitz tests.** -/
theorem extend_lipschitz {P : Measure (Config d N)} [IsFiniteMeasure P]
    (hP : P ≪ configHaar d N) {w : Config d N → ℝ} (hwm : Measurable w) {Mw : ℝ}
    (hwb : ∀ X, |w X| ≤ Mw) (S : Finset (Fin N)) (A Bc : ℝ)
    (h : ∀ (v : Config d N → ℝ) (hv : IsSmoothTest v), ∫ X, w X * v X ^ 2 ∂P ≤
      A * ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient v hv X (i, c) ^ 2 ∂P +
        Bc * ∫ X, v X ^ 2 ∂P)
    {v : Config d N → ℝ} {K : ℝ≥0} (hv : LipschitzWith K (v ∘ coverProj)) :
    ∫ X, w X * v X ^ 2 ∂P ≤
      A * ∫ X, ∑ i ∈ S, ∑ c : Fin d, covGrad v X (i, c) ^ 2 ∂P + Bc * ∫ X, v X ^ 2 ∂P := by
  set V := v ∘ coverProj with hVdef
  set vn : ℕ → Config d N → ℝ := fun n X => mollify n V (coverRep X) with hvn
  have hcomp : ∀ n, vn n ∘ coverProj = mollify n V := fun n => funext fun y =>
    mollify_comp_coverProj_eq n v (Calculus.coverProj_coverRep (coverProj y))
  have hsm : ∀ n, IsSmoothTest (vn n) := fun n => by
    unfold IsSmoothTest; rw [hcomp n]; exact contDiff_mollify n hv.continuous
  have hvrep : ∀ X, v X = V (coverRep X) := fun X => by
    simp [hVdef, Calculus.coverProj_coverRep]
  obtain ⟨Mv, hMv⟩ := Poincare.exists_bound_comp_coverRep V hv.continuous
  have hvb : ∀ X, |v X| ≤ Mv := fun X => by
    rw [hvrep X, ← Real.norm_eq_abs]; exact hMv X
  have hdiff : ∀ n X, |vn n X - v X| ≤ K * (1 / ((n : ℝ) + 1)) := fun n X => by
    rw [hvrep X]; exact abs_mollify_sub_le n hv _
  have hK1 : ∀ n : ℕ, (K : ℝ) * (1 / ((n : ℝ) + 1)) ≤ K := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    calc (K : ℝ) * (1 / ((n : ℝ) + 1)) ≤ K * 1 := mul_le_mul_of_nonneg_left h1 K.2
      _ = K := mul_one _
  have hvnb : ∀ n X, |vn n X| ≤ Mv + K := fun n X => by
    have h1 := hdiff n X
    have h2 := hvb X
    have h3 := hK1 n
    calc |vn n X| = |(vn n X - v X) + v X| := by ring_nf
      _ ≤ |vn n X - v X| + |v X| := abs_add_le _ _
      _ ≤ Mv + K := by linarith
  have hconv : ∀ X, Tendsto (fun n => vn n X) atTop (𝓝 (v X)) := fun X => by
    have hlim : Tendsto (fun n : ℕ => (K : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K : ℝ))
    have h0 : Tendsto (fun n => vn n X - v X) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hdiff n X) hlim
    simpa using h0.add_const (v X)
  have hvnm : ∀ n, Measurable (vn n) := fun n =>
    (contDiff_mollify n hv.continuous).continuous.measurable.comp Calculus.measurable_coverRep
  have hlg : ∀ n X, labeledGradient (vn n) (hsm n) X = gradient (mollify n V) (coverRep X) := by
    intro n X
    show gradient (vn n ∘ coverProj) (coverRep X) = _
    rw [hcomp n]
  have hgb : ∀ n (X : Config d N) c, |gradient (mollify n V) (coverRep X) c| ≤ K :=
    fun n X c => (abs_apply_le_norm _ c).trans
      (norm_gradient_le_of_lipschitz (lipschitz_mollify n hv) _)
  have hgc : ∀ᵐ X ∂P, ∀ c, Tendsto (fun n => gradient (mollify n V) (coverRep X) c) atTop
      (𝓝 (covGrad v X c)) := ae_coverRep hP (ae_tendsto_gradient_mollify hv)
  have hgm : ∀ n c, Measurable (fun X : Config d N => gradient (mollify n V) (coverRep X) c) :=
    fun n c => (PiLp.continuous_apply 2 _ c).measurable.comp
      (measurable_gradient_comp_coverRep ((contDiff_mollify n hv.continuous).of_le (by simp)))
  -- the three limits
  have L1 : Tendsto (fun n => ∫ X, w X * vn n X ^ 2 ∂P) atTop (𝓝 (∫ X, w X * v X ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Mw * (Mv + K) ^ 2)
      (fun n => (hwm.mul ((hvnm n).pow_const 2)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun X => ?_)
      (Eventually.of_forall fun X => ((hconv X).pow 2).const_mul (w X))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 := hwb X
    have h2 := hvnb n X
    have h3 : |vn n X| ^ 2 ≤ (Mv + K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : 0 ≤ Mw := (abs_nonneg _).trans h1
    exact mul_le_mul h1 h3 (by positivity) h4
  have L2 : Tendsto (fun n => ∫ X, vn n X ^ 2 ∂P) atTop (𝓝 (∫ X, v X ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (Mv + K) ^ 2)
      (fun n => ((hvnm n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun X => ?_)
      (Eventually.of_forall fun X => (hconv X).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hvnb n X) 2
  have L3 : Tendsto (fun n => ∫ X, ∑ i ∈ S, ∑ c : Fin d,
      labeledGradient (vn n) (hsm n) X (i, c) ^ 2 ∂P) atTop
      (𝓝 (∫ X, ∑ i ∈ S, ∑ c : Fin d, covGrad v X (i, c) ^ 2 ∂P)) := by
    simp_rw [hlg]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => ∑ i ∈ S, ∑ c : Fin d, (K : ℝ) ^ 2)
      (fun n => (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
        (hgm n (i, c)).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun X => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun c _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb n X (i, c)) 2
    · filter_upwards [hgc] with X hX
      exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun c _ => (hX (i, c)).pow 2))
  have hn : ∀ n, ∫ X, w X * vn n X ^ 2 ∂P ≤
      A * ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient (vn n) (hsm n) X (i, c) ^ 2 ∂P +
        Bc * ∫ X, vn n X ^ 2 ∂P := fun n => h (vn n) (hsm n)
  exact le_of_tendsto_of_tendsto' L1 ((L3.const_mul A).add (L2.const_mul Bc)) hn

end

end UniformLSI.Lib.HighRow
