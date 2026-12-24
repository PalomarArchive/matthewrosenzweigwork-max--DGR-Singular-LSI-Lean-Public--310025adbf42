module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.Ext.EntropyDualitySup

/-!
# Truncation does not increase the extended entropy

`entropyExt_trunc_le`: `Ent_σ(F ∧ M) ≤ Ent_σ(F)` for a probability `σ`, via the optimal dual
test function `log((F ∧ M)/σ(F ∧ M)) ≥ 0` on `{F > M}` (the source's monotone-truncation claim).
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

open UniformLSI UniformLSI.Lib UniformLSI.Lib.Ext

theorem etR_mono {g g' : ℝ} (h : g ≤ g') (n : ℕ) : etR g n ≤ etR g' n := by
  unfold etR
  exact min_le_min_left _ (max_le_max_right _ h)

theorem entropyExt_trunc_le {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω)
    [IsProbabilityMeasure σ] (F : Ω → ℝ≥0) (hF : Measurable F) (M : ℝ≥0) :
    entropyExt σ (fun x => min (F x) M) (hF.min measurable_const).aemeasurable ≤
      entropyExt σ F hF.aemeasurable := by
  by_cases hlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) σ
  swap
  · rw [Ext.entropyExt_of_not_integrable σ F _ hlog]; exact le_top
  obtain ⟨hFi, _⟩ := Port.entropy_formula_nonneg' σ F hF.aemeasurable hlog
  set G : Ω → ℝ := fun x => ((min (F x) M : ℝ≥0) : ℝ) with hGdef
  have hG : Measurable G := (hF.min measurable_const).coe_nnreal_real
  have hG0 : ∀ x, 0 ≤ G x := fun x => NNReal.coe_nonneg _
  have hGM : ∀ x, G x ≤ M := fun x => by
    simp only [hGdef]; exact_mod_cast min_le_right _ _
  have hGi : Integrable G σ :=
    LSI.integrable_of_bdd_meas hG (C := M) fun x => by rw [abs_of_nonneg (hG0 x)]; exact hGM x
  have hGlog : Integrable (fun x => G x * Real.log (G x)) σ :=
    LSI.integrable_mul_log_of_bdd hG hG0 hGM
  set m : ℝ := ∫ x, G x ∂σ with hmdef
  have hm0 : 0 ≤ m := integral_nonneg hG0
  have hEnt : entropyExt σ (fun x => min (F x) M) (hF.min measurable_const).aemeasurable =
      ENNReal.ofReal (∫ x, G x * Real.log (G x) ∂σ - m * Real.log m) :=
    Ext.entropyExt_of_integrable σ _ _ hGlog
  -- the dual test functions converge to the entropy of `G`
  have hA : Tendsto (fun n => ∫ x, G x * Real.log (etR (G x) n) ∂σ) atTop
      (𝓝 (∫ x, G x * Real.log (G x) ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |G x * Real.log (G x)|)
      (fun n => (hG.mul (measurable_etR hG n).log).aestronglyMeasurable) hGlog.abs
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => tendsto_mul_log_etR (hG0 x))
    rcases (hG0 x).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left (abs_log_etR_le h0 n) h0.le
  have hB : Tendsto (fun n => m * Real.log (Zn σ G n)) atTop (𝓝 (m * Real.log m)) := by
    rcases hm0.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact tendsto_const_nhds.mul ((tendsto_Zn hG hG0 hGi).log h0.ne')
  have hT : Tendsto (fun n => ∫ x, G x * hApprox σ G n x ∂σ) atTop
      (𝓝 (∫ x, G x * Real.log (G x) ∂σ - m * Real.log m)) := by
    refine (hA.sub hB).congr fun n => ?_
    rw [integral_mul_hApprox hG hG0 hGi n]
  -- comparison with `F`
  have hle : ∀ n, ENNReal.ofReal (∫ x, G x * hApprox σ G n x ∂σ) ≤
      entropyExt σ F hF.aemeasurable := by
    intro n
    obtain ⟨C, hC⟩ := bdd_hApprox (μ := σ) G n
    have hmh := measurable_hApprox (μ := σ) hG n
    have hint1 : Integrable (fun x => G x * hApprox σ G n x) σ := integrable_mul_bdd hGi hmh hC
    have hint2 : Integrable (fun x => (F x : ℝ) * hApprox σ G n x) σ := integrable_mul_bdd hFi hmh hC
    have hpt : ∀ x, G x * hApprox σ G n x ≤ (F x : ℝ) * hApprox σ G n x := by
      intro x
      by_cases hx : F x ≤ M
      · have : G x = F x := by simp only [hGdef]; rw [min_eq_left hx]
        rw [this]
      · push Not at hx
        have hGx : G x = M := by simp only [hGdef]; rw [min_eq_right hx.le]
        have hFx : (M : ℝ) ≤ F x := by exact_mod_cast hx.le
        have hZ : Zn σ G n ≤ etR (M : ℝ) n := by
          unfold Zn
          calc ∫ y, etR (G y) n ∂σ ≤ ∫ _y, etR (M : ℝ) n ∂σ :=
                integral_mono (integrable_etR hG n) (integrable_const _)
                  (fun y => etR_mono (hGM y) n)
            _ = etR (M : ℝ) n := by simp
        have hh : 0 ≤ hApprox σ G n x := by
          unfold hApprox
          rw [hGx, sub_nonneg]
          exact Real.log_le_log (Zn_pos hG n) hZ
        rw [hGx]
        exact mul_le_mul_of_nonneg_right hFx hh
    calc ENNReal.ofReal (∫ x, G x * hApprox σ G n x ∂σ)
        ≤ ENNReal.ofReal (∫ x, (F x : ℝ) * hApprox σ G n x ∂σ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hint1 hint2 hpt)
      _ ≤ _ := ofReal_integral_mul_le_entropyExt F hF.aemeasurable _ hmh ⟨C, hC⟩
          (integral_exp_hApprox hG n).le
  rw [hEnt]
  exact le_of_tendsto' (ENNReal.tendsto_ofReal hT) hle

end UniformLSI.Lib.Reveal
