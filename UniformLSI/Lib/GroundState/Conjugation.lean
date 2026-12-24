module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Port.Entropy
public import UniformLSI.Lib.Ext.EntropyDuality
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.GroundState.Comparison

/-!
# Entropy conjugation under the ground-state transform (torus version)

With `ψ = Z^{-1/2} f e^{-U/2}`: `Ent_ρ(f²) = ⊤ ↔ Ent_m(ψ²) = ⊤`, and in the finite case
`Ent_ρ(f²) = Ent_m(ψ²) + ρ(f² U) + log Z · ρ(f²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.GroundState

open UniformLSI

variable {d N : ℕ}

theorem torus_entropy_conjugation {U f : Config d N → ℝ} (hU : IsSmoothTest U)
    (hfm : Measurable f) (hf2 : MemLp f 2 (torusGroundRef U)) :
    (@entropyExt _ _ (torusGroundRef U) (torusGroundRef_isProbability hU)
        (fun X => (f X ^ 2).toNNReal) (hfm.pow_const 2).real_toNNReal.aemeasurable = ⊤ ↔
      entropyExt (configHaar d N) (fun X => (torusGroundPsi U f X ^ 2).toNNReal)
        ((measurable_torusGroundPsi hU hfm).pow_const 2).real_toNNReal.aemeasurable = ⊤) ∧
    (entropyExt (configHaar d N) (fun X => (torusGroundPsi U f X ^ 2).toNNReal)
        ((measurable_torusGroundPsi hU hfm).pow_const 2).real_toNNReal.aemeasurable ≠ ⊤ →
     (@entropyExt _ _ (torusGroundRef U) (torusGroundRef_isProbability hU)
        (fun X => (f X ^ 2).toNNReal) (hfm.pow_const 2).real_toNNReal.aemeasurable).toReal =
      (entropyExt (configHaar d N) (fun X => (torusGroundPsi U f X ^ 2).toNNReal)
        ((measurable_torusGroundPsi hU hfm).pow_const 2).real_toNNReal.aemeasurable).toReal
      + ∫ X, f X ^ 2 * U X ∂torusGroundRef U
      + Real.log (torusGroundZ U) * ∫ X, f X ^ 2 ∂torusGroundRef U) := by
  have := torusGroundRef_isProbability hU
  set Z := torusGroundZ U with hZdef
  have hZ : 0 < Z := torusGroundZ_pos hU
  set w : Config d N → ℝ := fun X => Real.exp (-U X) / Z with hwdef
  have hw0 : ∀ X, 0 < w X := fun X => div_pos (Real.exp_pos _) hZ
  have hUm := measurable_of_isSmoothTest hU
  obtain ⟨C, hC⟩ := exists_bound_of_isSmoothTest hU
  have hFv : ∀ X, ((f X ^ 2).toNNReal : ℝ) = f X ^ 2 := fun X =>
    Real.coe_toNNReal _ (sq_nonneg _)
  have hGv : ∀ X, ((torusGroundPsi U f X ^ 2).toNNReal : ℝ) = w X * f X ^ 2 := fun X => by
    rw [Real.coe_toNNReal _ (sq_nonneg _), torusGroundPsi_sq hU]
  have hlogw : ∀ X, Real.log (w X) = -U X - Real.log Z := fun X => by
    simp only [w]; rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hlogG : ∀ X, w X * f X ^ 2 * Real.log (w X * f X ^ 2) =
      w X * (f X ^ 2 * Real.log (f X ^ 2)) + w X * f X ^ 2 * (-U X - Real.log Z) := fun X => by
    by_cases hf0 : f X = 0
    · simp [hf0]
    · rw [Real.log_mul (hw0 X).ne' (pow_ne_zero 2 hf0), hlogw]; ring
  -- integrability of the correction term
  have hf2i : Integrable (fun X => f X ^ 2) (torusGroundRef U) := hf2.integrable_sq
  have hwf2 : Integrable (fun X => w X * f X ^ 2) (configHaar d N) :=
    (integrable_torusGroundRef_iff hU).1 hf2i
  have hA : Integrable (fun X => w X * f X ^ 2 * (-U X - Real.log Z)) (configHaar d N) := by
    refine hwf2.mul_bdd (c := C + |Real.log Z|) (hUm.neg.sub_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs]
    calc |-U X - Real.log Z| ≤ |-U X| + |Real.log Z| := abs_sub _ _
      _ ≤ C + |Real.log Z| := by rw [abs_neg]; linarith [hC X]
  -- integrability equivalence
  have hIF : Integrable (fun X => ((f X ^ 2).toNNReal : ℝ) * Real.log ((f X ^ 2).toNNReal))
      (torusGroundRef U) ↔
      Integrable (fun X => w X * (f X ^ 2 * Real.log (f X ^ 2))) (configHaar d N) := by
    simp only [hFv]
    exact integrable_torusGroundRef_iff hU
  have hIG : Integrable (fun X => ((torusGroundPsi U f X ^ 2).toNNReal : ℝ) *
      Real.log ((torusGroundPsi U f X ^ 2).toNNReal)) (configHaar d N) ↔
      Integrable (fun X => w X * (f X ^ 2 * Real.log (f X ^ 2))) (configHaar d N) := by
    simp only [hGv, hlogG]
    constructor
    · intro h
      have := h.sub hA
      refine this.congr (Filter.Eventually.of_forall fun X => ?_)
      simp only [Pi.sub_apply]; ring
    · intro h
      exact h.add hA
  refine ⟨?_, fun hfin => ?_⟩
  · rw [entropyExt_eq_top_iff, entropyExt_eq_top_iff, hIF, hIG]
  · have hGi : Integrable (fun X => ((torusGroundPsi U f X ^ 2).toNNReal : ℝ) *
        Real.log ((torusGroundPsi U f X ^ 2).toNNReal)) (configHaar d N) := by
      by_contra h
      exact hfin ((entropyExt_eq_top_iff _ _ _).2 h)
    have hWi := hIG.1 hGi
    have hFi := hIF.2 hWi
    rw [entropyExt_toReal_of_integrable _ _ _ hFi, entropyExt_toReal_of_integrable _ _ _ hGi]
    simp only [hFv, hGv]
    have e1 : ∫ X, w X * f X ^ 2 ∂configHaar d N = ∫ X, f X ^ 2 ∂torusGroundRef U :=
      (integral_torusGroundRef hU _).symm
    have e2 : ∫ X, w X * f X ^ 2 * Real.log (w X * f X ^ 2) ∂configHaar d N =
        ∫ X, f X ^ 2 * Real.log (f X ^ 2) ∂torusGroundRef U +
          ∫ X, f X ^ 2 * (-U X - Real.log Z) ∂torusGroundRef U := by
      simp only [hlogG]
      rw [integral_add hWi hA, integral_torusGroundRef hU, integral_torusGroundRef hU]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [w]; ring)
    have hf2U : Integrable (fun X => f X ^ 2 * U X) (torusGroundRef U) :=
      hf2i.mul_bdd (c := C) hUm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hC X)
    have e3 : ∫ X, f X ^ 2 * (-U X - Real.log Z) ∂torusGroundRef U =
        -∫ X, f X ^ 2 * U X ∂torusGroundRef U -
          Real.log Z * ∫ X, f X ^ 2 ∂torusGroundRef U := by
      have h1 : Integrable (fun X => -(f X ^ 2 * U X)) (torusGroundRef U) := hf2U.neg
      have h2 : Integrable (fun X => Real.log Z * f X ^ 2) (torusGroundRef U) :=
        hf2i.const_mul _
      rw [← integral_neg, ← integral_const_mul, ← integral_sub h1 h2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X => by ring)
    rw [e1, e2, e3]
    ring

end UniformLSI.Lib.GroundState

end
