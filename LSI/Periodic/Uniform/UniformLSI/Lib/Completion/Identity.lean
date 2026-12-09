module

public import Mathlib
public import UniformLSI.Lib.Completion.HeatFacts
public import UniformLSI.Lib.CondPI.Bridge

/-!
# The split `g_ε = S_{R,ε} + K_{R,ε} - M` at positive heat

For `ε > 0`, every `x`:
`g_ε(x) = S_{R,ε}(x) + (e^{εΔ} K_R)(x) - κ ∫₀^∞ t^{α/2-1} w_R(t) dt`,
from the heat representations of the three kernels (the heat smoothing of `K_R` is computed by
Fubini and the semigroup identity `integral_hk_sub_mul_integrand`).
Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.CondPI UniformLSI.Lib.PosSplit

variable {d : ℕ}

/-- The constant of the split. -/
noncomputable def splitConst (d : ℕ) (s a : ℝ) (p : ℕ) (R : ℝ) : ℝ :=
  kappa d s a * ∫ u in Set.Ioi (0 : ℝ), u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u

/-- Heat smoothing of `K_R` in heat form. -/
theorem longHeat_eq_integral {s : ℝ} (a : ℝ) (hsd : s < d) (p : ℕ) (R : ℝ) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) (x : Torus d) :
    heatSmooth (longKernel d s a p R) ε x =
      kappa d s a * ∫ u in Set.Ioi 0, (1 - wR p R u) * integrand d s ε x u := by
  rw [heatSmooth_of_pos _ hε]
  show ∫ w, hk d ε (x - w) * longKernel d s a p R w ∂torusHaar d = _
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hε
  have hsubc : Continuous fun w : Torus d => hk d ε (x - w) :=
    (continuous_hk hε).comp (continuous_const.sub continuous_id)
  have hP : Integrable (fun q : Torus d × ℝ =>
      hk d ε (x - q.1) * ((1 - wR p R q.2) * integrand d s 0 q.1 q.2))
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) :=
    (integrable_long_prod hsd p R).bdd_mul (hsubc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC _)
  have hpt : ∀ w, hk d ε (x - w) * longKernel d s a p R w =
      kappa d s a * ∫ u in Set.Ioi 0, hk d ε (x - w) * ((1 - wR p R u) * integrand d s 0 w u) := by
    intro w
    rw [longKernel_eq_integral, integral_const_mul]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_integral_swap hP]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have e : ∀ w, hk d ε (x - w) * ((1 - wR p R u) * integrand d s 0 w u) =
      (1 - wR p R u) * (hk d ε (x - w) * integrand d s 0 w u) := fun w => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_hk_sub_mul_integrand hε s x hu]

/-- **The split at positive heat.** -/
theorem kernel_eq_split (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    {p : ℕ} (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    (x : Torus d) :
    kernel d s a hd hs hsd ha ε x =
      (shortKernel d s a p R ε x + heatSmooth (longKernel d s a p R) ε x) +
        -splitConst d s a p R := by
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  have hx : ¬ (ε = 0 ∧ x = 0) := fun h => hε0 h.1
  set β : ℝ := ((d : ℝ) - s) / 2 - 1 with hβ
  have hI0 : IntegrableOn (integrand d s ε x) (Set.Ioi 0) :=
    integrableOn_integrand d hsd ε x (Or.inl hε0)
  have hI3 : IntegrableOn (fun u : ℝ => u ^ β * wR p R u) (Set.Ioi 0) :=
    integrableOn_rpow_wR (beta_gt hsd) (beta_lt hp) hR
  set T : ℝ := ∑' k, tailCoeff (d := d) (ε : ℝ) k + 1 with hT
  have hI1 : IntegrableOn (shortIntegrand d s p R ε x) (Set.Ioi 0) := by
    refine Integrable.mono' (hI3.const_mul T) ?_ ?_
    · have hm : AEStronglyMeasurable (fun u : ℝ => hk d (u + ε) x)
          (volume.restrict (Set.Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable
          (fun u hu => (continuousAt_hk_shift ε x hu).continuousWithinAt) measurableSet_Ioi
      exact (((measurable_id.pow_const _).mul measurable_wR).aestronglyMeasurable).mul hm
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      have hu' : 0 < u := hu
      have hh := hk_abs_le_of_le (d := d) hε (by linarith : (ε : ℝ) ≤ u + ε) x
      have h0 : 0 ≤ u ^ β * wR p R u :=
        mul_nonneg (Real.rpow_pos_of_pos hu' _).le (wR_nonneg hu')
      rw [Real.norm_eq_abs, shortIntegrand, abs_mul, abs_of_nonneg h0]
      calc u ^ β * wR p R u * |hk d (u + ε) x| ≤ u ^ β * wR p R u * T :=
            mul_le_mul_of_nonneg_left hh h0
        _ = T * (u ^ β * wR p R u) := by ring
  have hI2 : IntegrableOn (fun u => (1 - wR p R u) * integrand d s ε x u) (Set.Ioi 0) := by
    refine Integrable.mono' hI0.norm
      ((measurable_const.sub measurable_wR).aestronglyMeasurable.mul hI0.1) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    rw [norm_mul, Real.norm_of_nonneg (one_sub_wR_nonneg hu')]
    exact mul_le_of_le_one_left (norm_nonneg _) (one_sub_wR_le_one hu')
  have h1 : ∫ u in Set.Ioi 0, integrand d s ε x u =
      (∫ u in Set.Ioi 0, shortIntegrand d s p R ε x u) +
        (∫ u in Set.Ioi 0, (1 - wR p R u) * integrand d s ε x u) -
          ∫ u in Set.Ioi 0, u ^ β * wR p R u := by
    have hI12 : IntegrableOn (fun u => shortIntegrand d s p R ε x u +
        (1 - wR p R u) * integrand d s ε x u) (Set.Ioi 0) := hI1.add hI2
    rw [← integral_add hI1 hI2, ← integral_sub hI12 hI3]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [integrand, shortIntegrand]
    ring
  rw [kernel_eq_integral d s a hd hs hsd ha ε hx, shortKernel_eq hx,
    longHeat_eq_integral a hsd p R hε x, splitConst, h1]
  simp only [kappa]
  ring

end UniformLSI.Lib.Completion

end
