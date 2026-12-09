module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Main
public import UniformLSI.Lib.GroundState.Rothaus
public import UniformLSI.Lib.Calculus.CoverProj

/-!
# Tightening a defective LSI with a Poincaré inequality

Rothaus' inequality `Ent(u²) ≤ Ent((u - Pu)²) + 2 Var(u)`, the defective LSI applied to the
centred test `u - Pu`, and the Poincaré inequality `Var(u) ≤ C_P 𝓔(u)` give the tight LSI
`Ent(u²) ≤ (A + (D + 2) C_P) 𝓔(u)` on smooth tests, hence on the closure.
Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.GroundState

variable {d N : ℕ}

theorem isSmoothTest_sub_const {u : Config d N → ℝ} (hu : IsSmoothTest u) (c : ℝ) :
    IsSmoothTest (fun X => u X - c) := by
  unfold IsSmoothTest at hu ⊢
  exact ContDiff.sub (f := u ∘ coverProj) hu contDiff_const

theorem labeledGradient_sub_const {u : Config d N → ℝ} (hu : IsSmoothTest u) (c : ℝ)
    (X : Config d N) :
    labeledGradient (fun X => u X - c) (isSmoothTest_sub_const hu c) X =
      labeledGradient u hu X := by
  unfold labeledGradient
  show gradient (fun y => (u ∘ coverProj) y - c) _ = _
  unfold gradient
  rw [fderiv_sub_const]

theorem toNNReal_sq_eq (y : ℝ) : (y ^ 2).toNNReal = ‖y‖₊ ^ 2 := by
  rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnnorm,
    Real.norm_eq_abs, sq_abs]

/-- **Tightening.** A defective LSI and a Poincaré inequality on the gradient-graph closure give
the tight LSI on the closure. -/
theorem tight_of_defective {P : Measure (Config d N)} [IsProbabilityMeasure P] {A D CP : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hdef : ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ gradientGraphClosure P →
      entropyExt P (fun X => ‖f X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal (A * ‖v‖ ^ 2 + D * ‖f‖ ^ 2))
    (hpi : ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ gradientGraphClosure P →
      variance (fun X => f X) P ≤ CP * ‖v‖ ^ 2)
    (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P) (hfv : (f, v) ∈ gradientGraphClosure P) :
    entropyExt P (fun X => ‖f X‖₊ ^ 2)
        ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
      ENNReal.ofReal ((A + (D + 2) * CP) * ‖v‖ ^ 2) := by
  have h := entropyExt_le_of_mem_closure (A + (D + 2) * CP) 0 ?_ f v hfv
  · rwa [zero_mul, add_zero] at h
  intro g hg
  obtain ⟨h1, h2, hmem⟩ := Calculus.smooth_mem_smoothGraph' P g hg
  set c := ∫ X, g X ∂P with hc
  obtain ⟨h1', h2', hmem'⟩ :=
    Calculus.smooth_mem_smoothGraph' P (fun X => g X - c) (isSmoothTest_sub_const hg c)
  set G := ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂P with hG
  set V := variance g P with hV
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hV0 : 0 ≤ V := variance_nonneg _ _
  -- the Poincaré inequality for `g`
  have hPI : V ≤ CP * G := by
    have h := hpi _ _ (subset_closure hmem)
    rw [variance_congr h1.coeFn_toLp, norm_sq_Lp_eq_integral,
      integral_congr_ae (h2.coeFn_toLp.mono fun X hX => by rw [hX])] at h
    exact h
  -- the defective LSI for `g - c`
  have hE : entropyExt P (fun X => ((g X - c) ^ 2).toNNReal)
      ((h1.aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).real_toNNReal ≤
      ENNReal.ofReal (A * G + D * V) := by
    have h := hdef _ _ (subset_closure hmem')
    have e1 : entropyExt P (fun X => ((g X - c) ^ 2).toNNReal)
        ((h1.aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).real_toNNReal =
        entropyExt P (fun X => ‖h1'.toLp (fun X => g X - c) X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable _).aemeasurable.nnnorm.pow_const 2) :=
      Ext.entropyExt_congr_ae P _ _ _ _ (h1'.coeFn_toLp.mono fun X hX => by
        beta_reduce; rw [hX, toNNReal_sq_eq])
    have e2 : ‖h2'.toLp (labeledGradient (fun X => g X - c) (isSmoothTest_sub_const hg c))‖ ^ 2
        = G := by
      rw [norm_sq_Lp_eq_integral]
      refine integral_congr_ae (h2'.coeFn_toLp.mono fun X hX => ?_)
      beta_reduce
      rw [hX, labeledGradient_sub_const]
    have e3 : ‖h1'.toLp (fun X => g X - c)‖ ^ 2 = V := by
      rw [norm_sq_Lp_real, hV, variance_eq_integral h1.aestronglyMeasurable.aemeasurable]
      exact integral_congr_ae (h1'.coeFn_toLp.mono fun X hX => by beta_reduce; rw [hX])
    rw [e1]
    rw [e2, e3] at h
    exact h
  have hR := rothaus h1
  rw [← ofReal_variance h1] at hR
  refine hR.trans ?_
  calc entropyExt P (fun x => ((g x - ∫ y, g y ∂P) ^ 2).toNNReal)
          ((h1.aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).real_toNNReal +
        2 * ENNReal.ofReal (variance g P)
      ≤ ENNReal.ofReal (A * G + D * V) + ENNReal.ofReal (2 * V) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        exact add_le_add hE le_rfl
    _ = ENNReal.ofReal (A * G + D * V + 2 * V) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((A + (D + 2) * CP) * G + 0 * ∫ X, g X ^ 2 ∂P) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (D + 2) * V ≤ (D + 2) * (CP * G) :=
          mul_le_mul_of_nonneg_left hPI (by linarith)
        nlinarith

end UniformLSI.Lib.Completion

end
