module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.Mobile.HeatSmoothC2

/-!
# Differentiability of the heat smoothing of a smooth torus function
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI

noncomputable section

theorem wt_diff {d : ℕ} {w : Torus d → ℝ} (hw : IsSmoothTorus w) (ε : ℝ≥0)
    (hε : 0 < (ε : ℝ)) (y : Eucl d) :
    DifferentiableAt ℝ (fun z => heatSmooth w ε (liftE d z)) y ∧
      DifferentiableAt ℝ (fderiv ℝ (fun z => heatSmooth w ε (liftE d z))) y := by
  obtain ⟨M, hM0, hM⟩ := exists_global_bound hw
  have hW : ContDiff ℝ ∞ (Ae w) := Ae_contDiff hw
  have hW1 : Differentiable ℝ (Ae w) := hW.differentiable (by simp)
  have hW2 : Differentiable ℝ (fderiv ℝ (Ae w)) :=
    (hW.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hwc := continuous_of_isSmoothTorus_m hw
  have hrep : ∀ v : Torus d, ∀ z : Eucl d,
      w (liftE d z + v) = Ae w (z + torusRep d v) := fun v z => by
    simp only [Ae, liftE_add, (torusRep_spec d v).1]
  set f : Torus d → Eucl d → ℝ := fun v z => Lib.Kernel.hk d ε v * w (liftE d z + v) with hf
  have hfv : ∀ v, f v = fun z => Lib.Kernel.hk d ε v * Ae w (z + torusRep d v) := by
    intro v; funext z; simp only [hf, hrep]
  have hpos : ∀ v, 0 < Lib.Kernel.hk d ε v := fun v => Lib.Kernel.hk_pos hε v
  have hd1 : ∀ v z, fderiv ℝ (f v) z = Lib.Kernel.hk d ε v • fderiv ℝ (Ae w) (z + torusRep d v) := by
    intro v z
    rw [hfv v]
    have h := ((hW1 (z + torusRep d v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (torusRep d v))).const_mul (Lib.Kernel.hk d ε v)
    refine h.fderiv.trans ?_
    simp
  have hd2 : ∀ v z, fderiv ℝ (fderiv ℝ (f v)) z =
      Lib.Kernel.hk d ε v • fderiv ℝ (fderiv ℝ (Ae w)) (z + torusRep d v) := by
    intro v z
    have h1 : fderiv ℝ (f v) = fun z => Lib.Kernel.hk d ε v • fderiv ℝ (Ae w) (z + torusRep d v) :=
      funext (hd1 v)
    have h := ((hW2 (z + torusRep d v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (torusRep d v))).const_smul (Lib.Kernel.hk d ε v)
    rw [h1]
    refine h.fderiv.trans ?_
    simp
  have hdiff1 : ∀ v z, DifferentiableAt ℝ (f v) z := fun v z => by
    rw [hfv v]
    exact ((hW1 (z + torusRep d v)).comp z (differentiable_id.add_const _ z)).const_mul _
  have hdiff2 : ∀ v z, DifferentiableAt ℝ (fderiv ℝ (f v)) z := fun v z => by
    have h1 : fderiv ℝ (f v) = fun z => Lib.Kernel.hk d ε v • fderiv ℝ (Ae w) (z + torusRep d v) :=
      funext (hd1 v)
    rw [h1]
    exact (((hW2 (z + torusRep d v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (torusRep d v))).const_smul (Lib.Kernel.hk d ε v)).differentiableAt
  have hMi : Integrable (fun v => Lib.Kernel.hk d ε v * M) (torusHaar d) :=
    (Lib.Kernel.integrable_hk hε).mul_const M
  have hIM : ∫ v, Lib.Kernel.hk d ε v * M ∂torusHaar d = M := by
    rw [integral_mul_const, Lib.Kernel.integral_hk hε, one_mul]
  have key := c2_param_integral (torusHaar d) (U := Set.univ) isOpen_univ f
    (fun v => Lib.Kernel.hk d ε v * M) hMi
    (Eventually.of_forall fun v z _ => hdiff1 v z)
    (Eventually.of_forall fun v z _ => hdiff2 v z)
    (Eventually.of_forall fun v z _ => by
      rw [hfv v]; simp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos v)]
      exact mul_le_mul_of_nonneg_left (hM _).1 (hpos v).le)
    (Eventually.of_forall fun v z _ => by
      rw [hd1 v z]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (hpos v)]
      exact mul_le_mul_of_nonneg_left (hM _).2.1 (hpos v).le)
    (Eventually.of_forall fun v z _ => by
      rw [hd2 v z]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (hpos v)]
      exact mul_le_mul_of_nonneg_left (hM _).2.2 (hpos v).le)
    (fun z _ => Continuous.aemeasurable (f := fun a => f a z)
      ((Lib.Kernel.continuous_hk hε).mul (hwc.comp (by fun_prop : Continuous fun v : Torus d => liftE d z + v))))
  have hF : (fun z => heatSmooth w ε (liftE d z)) = fun z => ∫ v, f v z ∂torusHaar d := by
    funext z; exact heatSmooth_liftE_eq w hε z
  have hc := c2_conclusions (F := fun z => ∫ v, f v z ∂torusHaar d)
    (G := fun z => ∫ v, fderiv ℝ (f v) z ∂torusHaar d)
    (H := fun z => ∫ v, fderiv ℝ (fderiv ℝ (f v)) z ∂torusHaar d) isOpen_univ
    (fun z _ => ⟨(key z (mem_univ z)).1, (key z (mem_univ z)).2.1⟩) y (mem_univ y)
  obtain ⟨h1, h2, _, _⟩ := hc
  have hF : (fun z => heatSmooth w ε (liftE d z)) = fun z => ∫ v, f v z ∂torusHaar d := by
    funext z; exact heatSmooth_liftE_eq w hε z
  rw [hF]
  exact ⟨h1, h2⟩

end

end UniformLSI.Lib.MobCurv
