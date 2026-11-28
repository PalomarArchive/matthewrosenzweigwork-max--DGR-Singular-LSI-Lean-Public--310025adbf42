import RieszPoincare.Providers.WSMobile.Basic

/-!
# The bounded-overlap sum (E-45): `WSCellBlockStmt → WSMobileBlockStmt`

Source L2498–L2503: "Sum this estimate over tags, cells and neighbours; each label lies in
boundedly many enlarged cubes."  The Bochner grid terms are bounded by their lower-integral form
(`ofReal_wsGridTerm_le`), the configuration law is transported to labelled positions
(`wsPiLaw = bpLaw.map ofCfg`), the cell sum is exchanged with the integral (Tonelli in `ℝ≥0∞`), the
one-cell bound is applied, and `∑_C 1{x ∈ enlarged cube of C} ≤ (2A+1)^d` (`tsum_supCube_le`),
`|cellNbhd| = 3^d`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg side cellCenter labelGradSq
  continuous_cfgOf measurable_ofCfg)
open RieszPoincare.Providers.EuclidCondVar (sum_labelGradSq labelGradSq_nonneg
  continuous_gradient' exists_bound_gradient)
open RieszPoincare.Providers.EuclidMobile (supCube measurableSet_supCube)

variable {d N : ℕ}

lemma continuous_labelGradSq {F : ParticleConfig d N → ℝ} (hF : ContDiff ℝ ∞ F) (k : Fin N) :
    Continuous fun X : Fin N → OneParticle d => labelGradSq F k (cfgOf X) := by
  unfold labelGradSq
  exact continuous_finsetSum _ fun c _ =>
    (((PiLp.continuous_apply 2 _ (k, c)).comp (continuous_gradient' hF)).comp
      continuous_cfgOf).pow 2

lemma measurable_locEnergy {F : ParticleConfig d N → ℝ} (hF : ContDiff ℝ ∞ F) (L A : ℕ)
    (κ : Fin d → ℤ) : Measurable (locEnergy F L A κ) := by
  unfold locEnergy
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun k _ => ?_)
  exact (Measurable.ite (measurable_pi_apply k (measurableSet_supCube _ _)) measurable_const
    measurable_const).mul (continuous_labelGradSq hF k).measurable

/-- Pointwise overlap: `∑_C locEnergy_C ≤ (2A+1)^d |∇F|²`. -/
lemma tsum_locEnergy_le (F : ParticleConfig d N → ℝ) (L A : ℕ) (X : Fin N → OneParticle d) :
    ∑' κ, locEnergy F L A κ X ≤
      ((2 * A + 1 : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (‖EuclideanGradient F (cfgOf X)‖ ^ 2) := by
  have e : ∀ κ, locEnergy F L A κ X = ∑ k, (if X k ∈ supCube (cellCenter L κ) (A * side L)
      then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (labelGradSq F k (cfgOf X)) := by
    intro κ
    unfold locEnergy
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (by split_ifs <;> norm_num) (labelGradSq_nonneg F k _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [e]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  calc ∑ k, ∑' κ, (if X k ∈ supCube (cellCenter L κ) (A * side L) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (labelGradSq F k (cfgOf X))
      = ∑ k, (∑' κ, (if X k ∈ supCube (cellCenter L κ) (A * side L) then (1 : ℝ≥0∞) else 0)) *
          ENNReal.ofReal (labelGradSq F k (cfgOf X)) := by
        simp_rw [ENNReal.tsum_mul_right]
    _ ≤ ∑ k, ((2 * A + 1 : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (labelGradSq F k (cfgOf X)) := by
        gcongr with k
        exact tsum_supCube_le L A (X k)
    _ = _ := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun k _ => labelGradSq_nonneg F k _,
          sum_labelGradSq]

/-- **Bounded-overlap assembly** (L2498–L2503). -/
theorem wsMobileBlock_of_cell (hcell : WSCellBlockStmt) : WSMobileBlockStmt := by
  intro d s bds hpar B L C₁ κ α M₁ Cr
  obtain ⟨D, A, C, hC0, hc⟩ := hcell d s bds hpar B L C₁ κ α M₁ Cr
  refine ⟨D, C * 3 ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d, by positivity, ?_⟩
  intro N hN J hJ β hβ hβB b hb F hFs hFc
  obtain ⟨hd2, hsd2, -, hbds⟩ := hpar
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hint : ∫ x, Real.exp (b x) = 1 := hb.2.1.2.2.1
  have := bpRef_isProb hint
  have : IsProbabilityMeasure (bpLaw d N s bds β b) :=
    bpLaw_isProbability (by omega) hs (by positivity) hint
  set P := bpLaw d N s bds β b with hP
  set Pπ := wsPiLaw d N s bds β b with hPπ
  set l := side (J + D) with hl
  have hFcont : Continuous F := hFs.continuous
  set G : Fin N → (Fin d → ℤ) → (Fin d → ℤ) → (Fin N → OneParticle d) → ℝ≥0∞ :=
    fun i κc κc' Y => {Y : Fin N → OneParticle d | WSLocalBounds s J M₁ Cr i (cfgOf Y)}.indicator
      (fun Y => gridLow (bpRef b) s bds β F i Y (J + D) κc κc') Y with hG
  have hGm : ∀ i κc κc', Measurable (G i κc κc') := fun i κc κc' =>
    (measurable_gridLow (bpRef b) s bds β hFcont i (J + D) κc κc').indicator
      (measurableSet_wsLB s J M₁ Cr i)
  have hpt : ∀ i X, {X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
      (fun X => wsGridSum s bds β b F i X (J + D)) X ≤
        ∑' κc, ∑ κc' ∈ cellNbhd κc, G i κc κc' (ofCfg X) := by
    intro i X
    by_cases hX : WSLocalBounds s J M₁ Cr i X
    · rw [Set.indicator_of_mem (show X ∈ {X | WSLocalBounds s J M₁ Cr i X} from hX)]
      refine ENNReal.tsum_le_tsum fun κc => Finset.sum_le_sum fun κc' _ => ?_
      simp only [hG]
      rw [Set.indicator_of_mem (show ofCfg X ∈ {Y : Fin N → OneParticle d |
        WSLocalBounds s J M₁ Cr i (cfgOf Y)} from hX)]
      exact ofReal_wsGridTerm_le s bds β b F i X (J + D) κc κc'
    · rw [Set.indicator_of_notMem (show X ∉ {X | WSLocalBounds s J M₁ Cr i X} from hX)]
      exact zero_le
  have hGsum : ∀ i, Measurable fun Y => ∑' κc, ∑ κc' ∈ cellNbhd κc, G i κc κc' Y := fun i =>
    Measurable.ennreal_tsum fun κc => Finset.measurable_sum _ fun κc' _ => hGm i κc κc'
  have hstep1 : ∀ i, ∫⁻ X, {X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
      (fun X => wsGridSum s bds β b F i X (J + D)) X ∂P ≤
        ∑' κc, ∑ κc' ∈ cellNbhd κc, ∫⁻ Y, G i κc κc' Y ∂Pπ := by
    intro i
    calc _ ≤ ∫⁻ X, ∑' κc, ∑ κc' ∈ cellNbhd κc, G i κc κc' (ofCfg X) ∂P := lintegral_mono (hpt i)
      _ = ∫⁻ Y, ∑' κc, ∑ κc' ∈ cellNbhd κc, G i κc κc' Y ∂Pπ := by
          rw [hPπ, wsPiLaw, lintegral_map (hGsum i) measurable_ofCfg]
      _ = _ := by
          rw [lintegral_tsum fun κc =>
            (Finset.measurable_sum _ fun κc' _ => hGm i κc κc').aemeasurable]
          exact tsum_congr fun κc => lintegral_finsetSum _ fun κc' _ => hGm i κc κc'
  -- the energy side
  obtain ⟨CF, hCF⟩ := exists_bound_gradient hFs hFc
  have hgm : Measurable fun X : ParticleConfig d N => ‖EuclideanGradient F X‖ ^ 2 :=
    ((continuous_gradient' hFs).norm.pow 2).measurable
  have hEint : Integrable (fun X : ParticleConfig d N => ‖EuclideanGradient F X‖ ^ 2) P := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (CF ^ 2)
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCF X) 2
  have hE : ∫⁻ Y, ENNReal.ofReal (‖EuclideanGradient F (cfgOf Y)‖ ^ 2) ∂Pπ =
      ENNReal.ofReal (PhysicalEnergy P F) := by
    rw [hPπ, wsPiLaw, lintegral_map (f := fun Y : Fin N → OneParticle d =>
      ENNReal.ofReal (‖EuclideanGradient F (cfgOf Y)‖ ^ 2)) (ENNReal.measurable_ofReal.comp
        (hgm.comp continuous_cfgOf.measurable)) measurable_ofCfg]
    exact (ofReal_integral_eq_lintegral_ofReal hEint
      (Filter.Eventually.of_forall fun X => sq_nonneg _)).symm
  have hloc : ∑' κc, ∫⁻ Y, locEnergy F (J + D) A κc Y ∂Pπ ≤
      ((2 * A + 1 : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (PhysicalEnergy P F) := by
    rw [← lintegral_tsum fun κc => (measurable_locEnergy hFs (J + D) A κc).aemeasurable, ← hE,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
    exact lintegral_mono fun Y => tsum_locEnergy_le F (J + D) A Y
  set c0 : ℝ≥0∞ := ENNReal.ofReal (C * l ^ 2) with hc0
  calc ∑ i : Fin N, ∫⁻ X, {X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
        (fun X => wsGridSum s bds β b F i X (J + D)) X ∂P
      ≤ ∑ i : Fin N, ∑' κc, ∑ κc' ∈ cellNbhd κc, ∫⁻ Y, G i κc κc' Y ∂Pπ :=
        Finset.sum_le_sum fun i _ => hstep1 i
    _ = ∑' κc, ∑ κc' ∈ cellNbhd κc, ∑ i : Fin N, ∫⁻ Y, G i κc κc' Y ∂Pπ := by
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact tsum_congr fun κc => Finset.sum_comm
    _ ≤ ∑' κc, ∑ _κc' ∈ cellNbhd κc, c0 * ∫⁻ Y, locEnergy F (J + D) A κc Y ∂Pπ := by
        refine ENNReal.tsum_le_tsum fun κc => Finset.sum_le_sum fun κc' hκc' => ?_
        exact hc N hN J hJ β hβ hβB b hb F hFs hFc κc κc' hκc'
    _ = ((3 ^ d : ℕ) : ℝ≥0∞) * c0 * ∑' κc, ∫⁻ Y, locEnergy F (J + D) A κc Y ∂Pπ := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun κc => ?_
        rw [Finset.sum_const, card_cellNbhd, nsmul_eq_mul, mul_assoc]
    _ ≤ ((3 ^ d : ℕ) : ℝ≥0∞) * c0 *
          (((2 * A + 1 : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (PhysicalEnergy P F)) := by
        gcongr
    _ = ENNReal.ofReal (C * 3 ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * l ^ 2 * PhysicalEnergy P F) := by
        have hE0 : 0 ≤ PhysicalEnergy P F := physicalEnergy_nonneg P F
        rw [hc0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring

end RieszPoincare.Providers.WSMobile
