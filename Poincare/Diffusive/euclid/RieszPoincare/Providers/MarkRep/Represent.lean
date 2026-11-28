import RieszPoincare.Providers.MarkRep.Functional
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-!


`exists_bounded_rep`: a linear functional `ℓ` on compactly supported smooth fields with
`|ℓ v| ≤ L ∫‖v‖ dμ` (`μ` finite) is `ℓ v = ∫ ⟪v, F⟫ dμ` for a measurable `F` with `‖F‖ ≤ L`
everywhere.


(Hahn–Banach, `exists_extension_norm_eq`) and is represented by `G ∈ L²(μ;ℝ^d)`
(`InnerProductSpace.toDual`).  By density of smooth compactly supported fields
(`Lp.dense_hasCompactSupport_contDiff`) and continuity of `w ↦ ∫‖w‖` on `L²`, the bound
`|⟪G,w⟫| ≤ L ∫‖w‖` holds on all of `L²`.  Route deviation (recorded): the Euclidean bound
`‖G‖ ≤ L` a.e. is obtained by testing against `w = 1_{‖G‖>L} G` (giving
`∫_{‖G‖>L} ‖G‖(‖G‖−L) ≤ 0`), instead of a countable dense set of directions.

`markRepresentStep : MarkRepresentStep` closes the step (the mark is `F = −G`).
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.MarkRep

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.EuclidLimFirst
open RieszPoincare.Providers.PLimLog

variable {d : ℕ}

section L2

variable (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]

/-- The constant `μ(ℝ^d)^{1/2}` of the `L¹ ≤ L²` comparison. -/
noncomputable def l2Const : ℝ := (μ univ).toReal ^ (1 / 2 : ℝ)

omit [IsFiniteMeasure μ] in
lemma l2Const_nonneg : 0 ≤ l2Const μ := Real.rpow_nonneg ENNReal.toReal_nonneg _

lemma integral_norm_le_of_memLp_two {f : OneParticle d → OneParticle d} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ l2Const μ * (eLpNorm f 2 μ).toReal := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2) one_le_two
    hf.aestronglyMeasurable
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at h
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm]
  have hfin : eLpNorm f 2 μ * μ univ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
  calc (eLpNorm f 1 μ).toReal ≤ (eLpNorm f 2 μ * μ univ ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hfin h
    _ = _ := by rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm, l2Const]

lemma integral_norm_Lp_le (w : Lp (OneParticle d) 2 μ) :
    ∫ x, ‖w x‖ ∂μ ≤ l2Const μ * ‖w‖ := by
  rw [Lp.norm_def]; exact integral_norm_le_of_memLp_two μ (Lp.memLp w)

lemma integrable_norm_Lp (w : Lp (OneParticle d) 2 μ) : Integrable (fun x => ‖w x‖) μ :=
  ((Lp.memLp w).integrable one_le_two).norm

lemma integral_norm_sub_le (w w' : Lp (OneParticle d) 2 μ) :
    ∫ x, ‖w x‖ ∂μ - ∫ x, ‖w' x‖ ∂μ ≤ l2Const μ * ‖w - w'‖ := by
  rw [← integral_sub (integrable_norm_Lp μ w) (integrable_norm_Lp μ w')]
  refine le_trans ?_ (integral_norm_Lp_le μ (w - w'))
  refine integral_mono_ae ((integrable_norm_Lp μ w).sub (integrable_norm_Lp μ w'))
    (integrable_norm_Lp μ _) ?_
  filter_upwards [Lp.coeFn_sub w w'] with x hx
  rw [hx, Pi.sub_apply]
  exact norm_sub_norm_le _ _

lemma continuous_integral_norm_Lp :
    Continuous fun w : Lp (OneParticle d) 2 μ => ∫ x, ‖w x‖ ∂μ := by
  refine (LipschitzWith.of_dist_le' (K := l2Const μ) fun w w' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  refine ⟨integral_norm_sub_le μ w w', ?_⟩
  rw [norm_sub_rev]
  exact integral_norm_sub_le μ w' w

lemma memLp_test {v : OneParticle d → OneParticle d} (hv : v ∈ testFields d) :
    MemLp v 2 μ :=
  hv.1.continuous.memLp_of_hasCompactSupport hv.2

/-- The embedding of test fields into `L²(μ;ℝ^d)`. -/
noncomputable def toL2 : testFields d →ₗ[ℝ] Lp (OneParticle d) 2 μ where
  toFun v := (memLp_test μ v.2).toLp v
  map_add' v w := MemLp.toLp_add (memLp_test μ v.2) (memLp_test μ w.2)
  map_smul' c v := MemLp.toLp_const_smul c (memLp_test μ v.2)

lemma toL2_apply (v : testFields d) : toL2 μ v = (memLp_test μ v.2).toLp v := rfl

lemma coeFn_toL2 (v : testFields d) :
    ⇑(toL2 μ v) =ᵐ[μ] (v : OneParticle d → OneParticle d) :=
  (memLp_test μ v.2).coeFn_toLp

lemma integral_norm_test_le (v : testFields d) :
    ∫ x, ‖(v : OneParticle d → OneParticle d) x‖ ∂μ ≤ l2Const μ * ‖toL2 μ v‖ := by
  refine le_of_eq_of_le (integral_congr_ae ?_) (integral_norm_Lp_le μ (toL2 μ v))
  filter_upwards [coeFn_toL2 μ v] with x hx
  rw [hx]

end L2

/-- **Duality for the mark.**  A linear functional on compactly supported smooth fields that is
`L`-bounded in `L¹(μ)` is integration against a measurable field `F` with `‖F‖ ≤ L` everywhere. -/
theorem exists_bounded_rep (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (ℓ : testFields d →ₗ[ℝ] ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hℓ : ∀ v : testFields d, |ℓ v| ≤ L * ∫ x, ‖(v : OneParticle d → OneParticle d) x‖ ∂μ) :
    ∃ F : OneParticle d → OneParticle d, Measurable F ∧ (∀ x, ‖F x‖ ≤ L) ∧
      ∀ v : testFields d, ℓ v = ∫ x, ⟪(v : OneParticle d → OneParticle d) x, F x⟫ ∂μ := by
  -- `ℓ` is bounded on the image in `L²`
  have hbd : ∀ v, |ℓ v| ≤ (L * l2Const μ) * ‖toL2 μ v‖ := fun v =>
    (hℓ v).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (integral_norm_test_le μ v) hL)
  have hker : LinearMap.ker (toL2 μ) ≤ LinearMap.ker ℓ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := hbd v
    rw [hv, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  -- `ℓ` factored through the range of the embedding
  let ℓ' : LinearMap.range (toL2 μ) →ₗ[ℝ] ℝ :=
    ((LinearMap.ker (toL2 μ)).liftQ ℓ hker).comp (toL2 μ).quotKerEquivRange.symm.toLinearMap
  have hℓ' : ∀ v, ℓ' ⟨toL2 μ v, LinearMap.mem_range_self _ v⟩ = ℓ v := by
    intro v
    simp only [ℓ', LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hbd' : ∀ y, ‖ℓ' y‖ ≤ (L * l2Const μ) * ‖y‖ := by
    rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hy
    rw [hℓ' v, Real.norm_eq_abs]
    exact hbd v
  -- Hahn–Banach extension and Riesz representation
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range (toL2 μ))
    (ℓ'.mkContinuous (L * l2Const μ) hbd')
  have hgT : ∀ v, g (toL2 μ v) = ℓ v := fun v => by
    rw [hg ⟨toL2 μ v, LinearMap.mem_range_self _ v⟩, LinearMap.mkContinuous_apply, hℓ']
  let G : Lp (OneParticle d) 2 μ := (InnerProductSpace.toDual ℝ (Lp (OneParticle d) 2 μ)).symm g
  have hG : ∀ w, ⟪G, w⟫ = g w := fun w => InnerProductSpace.toDual_symm_apply
  have hrep : ∀ v : testFields d,
      ℓ v = ∫ x, ⟪G x, (v : OneParticle d → OneParticle d) x⟫ ∂μ := by
    intro v
    rw [← hgT v, ← hG, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toL2 μ v] with x hx
    rw [hx]
  -- the `L¹` bound on all of `L²`, by density
  have hglob : ∀ w : Lp (OneParticle d) 2 μ, |g w| ≤ L * ∫ x, ‖w x‖ ∂μ := by
    have hclosed : IsClosed {w : Lp (OneParticle d) 2 μ | |g w| ≤ L * ∫ x, ‖w x‖ ∂μ} :=
      isClosed_le (continuous_abs.comp g.continuous)
        (continuous_const.mul (continuous_integral_norm_Lp μ))
    have hsub : {f : Lp (OneParticle d) 2 μ | ∃ u : OneParticle d → OneParticle d,
        f =ᵐ[μ] u ∧ HasCompactSupport u ∧ ContDiff ℝ ∞ u} ⊆
        {w : Lp (OneParticle d) 2 μ | |g w| ≤ L * ∫ x, ‖w x‖ ∂μ} := by
      rintro f ⟨u, hfu, huc, hu⟩
      have hut : u ∈ testFields d := ⟨hu, huc⟩
      have hf : f = toL2 μ ⟨u, hut⟩ := Lp.ext (hfu.trans (coeFn_toL2 μ ⟨u, hut⟩).symm)
      simp only [Set.mem_ofPred_eq]
      rw [hf, hgT]
      refine (hℓ _).trans_eq ?_
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toL2 μ ⟨u, hut⟩] with x hx
      rw [hx]
    have hd := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (F := OneParticle d) (μ := μ)
      (p := 2) ENNReal.ofNat_ne_top
    intro w
    exact closure_minimal hsub hclosed (hd w)
  -- the Euclidean bound `‖G‖ ≤ L` a.e.
  have hGa := Lp.aestronglyMeasurable G
  have hGmm : Measurable (hGa.mk G) := hGa.stronglyMeasurable_mk.measurable
  have hGe : (G : OneParticle d → OneParticle d) =ᵐ[μ] hGa.mk G := hGa.ae_eq_mk
  set Gm := hGa.mk G with hGm_def
  have hmem : MemLp Gm 2 μ := (Lp.memLp G).ae_eq hGe
  set A : Set (OneParticle d) := {x | L < ‖Gm x‖} with hA_def
  have hA : MeasurableSet A := measurableSet_lt measurable_const hGmm.norm
  have hmemA : MemLp (A.indicator Gm) 2 μ := hmem.indicator hA
  have h1 : g (hmemA.toLp (A.indicator Gm)) = ∫ x in A, ‖Gm x‖ ^ 2 ∂μ := by
    rw [← hG, MeasureTheory.L2.inner_def, ← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [hGe, hmemA.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, real_inner_self_eq_norm_sq]
    · simp only [Set.indicator_of_notMem hx, inner_zero_right]
  have h2 : ∫ x, ‖(hmemA.toLp (A.indicator Gm)) x‖ ∂μ = ∫ x in A, ‖Gm x‖ ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [hmemA.coeFn_toLp] with x hx2
    rw [hx2]
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, norm_zero]
  have hineq : ∫ x in A, ‖Gm x‖ ^ 2 ∂μ ≤ L * ∫ x in A, ‖Gm x‖ ∂μ := by
    rw [← h1, ← h2]; exact (le_abs_self _).trans (hglob _)
  have hsq : Integrable (fun x => ‖Gm x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hGmm.aestronglyMeasurable).1 hmem
  have hn : Integrable (fun x => ‖Gm x‖) μ := (hmem.integrable one_le_two).norm
  have hAnull : μ A = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x in A, (‖Gm x‖ ^ 2 - L * ‖Gm x‖) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun x => ‖Gm x‖ ^ 2 - L * ‖Gm x‖) ∩ A = A := by
          refine Set.inter_eq_right.2 fun x hx => ?_
          have hx' : L < ‖Gm x‖ := hx
          have : 0 < ‖Gm x‖ ^ 2 - L * ‖Gm x‖ := by nlinarith
          exact this.ne'
        rw [this]; exact pos_iff_ne_zero.2 hne
      · filter_upwards [ae_restrict_mem hA] with x hx
        have hx' : L < ‖Gm x‖ := hx
        simp only [Pi.zero_apply]; nlinarith
      · exact (hsq.sub (hn.const_mul L)).integrableOn
    rw [integral_sub hsq.integrableOn (hn.const_mul L).integrableOn, integral_const_mul] at hpos
    linarith
  have hGbd : ∀ᵐ x ∂μ, ‖Gm x‖ ≤ L := by
    rw [ae_iff]
    simpa only [not_le] using hAnull
  -- the measurable mark, bounded everywhere
  refine ⟨fun x => if ‖Gm x‖ ≤ L then Gm x else 0, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le hGmm.norm measurable_const) hGmm measurable_const
  · intro x
    dsimp only
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact hL
  · intro v
    rw [hrep v]
    refine integral_congr_ae ?_
    filter_upwards [hGe, hGbd] with x hx1 hx2
    rw [hx1, if_pos hx2]
    exact real_inner_comm _ _

/-- Formal statement. -/
theorem markRepresentStep : MarkRepresentStep := by
  intro d s b β L V hd hβ hL hV μ hμ hE hineq
  have hP := pairIntegrable_of_energy hd μ hE
  obtain ⟨F, hFm, hFb, hFrep⟩ := exists_bounded_rep μ (markLin s b β V hV μ hP hβ) hL
    (fun v => hineq v v.2.1 v.2.2)
  refine ⟨fun x => -F x, hFm.neg, fun x => by rw [norm_neg]; exact hFb x, ?_⟩
  intro v hv hvc
  have hrep := hFrep ⟨v, hv, hvc⟩
  rw [markLin_apply] at hrep
  have hint := integrable_inner_of_bound hv.continuous hvc hFm L (fun x _ => hFb x) μ
  have heq : ∀ x, divergence v x - ⟪v x, gradient V x - -F x⟫ =
      (divergence v x - ⟪v x, gradient V x⟫) - ⟪v x, F x⟫ := by
    intro x; rw [sub_neg_eq_add, inner_add_right]; ring
  show ∫ x, (divergence v x - ⟪v x, gradient V x - -F x⟫) ∂μ = _
  rw [integral_congr_ae (Eventually.of_forall heq),
    integral_sub (integrable_wellIntegrand hV hv hvc μ) hint]
  have hrep' : markFun s b β V μ v = ∫ x, ⟪v x, F x⟫ ∂μ := hrep
  rw [← hrep']
  unfold markFun
  ring

end RieszPoincare.Providers.MarkRep
