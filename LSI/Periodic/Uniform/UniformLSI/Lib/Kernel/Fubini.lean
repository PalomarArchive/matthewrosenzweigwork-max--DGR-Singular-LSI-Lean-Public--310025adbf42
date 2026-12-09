module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Lib.Kernel.Integrable

/-!
# The heat representation (2.1) as an `L¹(m)` function

The time integrand `(x, t) ↦ t^{α/2-1} (p_{t+ε}(x) - 1)` is integrable on `𝕋^d × (0, ∞)`
(Tonelli with `‖p_{t+ε} - 1‖₁ ≤ C e^{-4π²t}`), so `g_ε` is `m`-integrable; off the single null
point `ε = 0, x = 0` the frozen `kernel` is the time integral.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Kernel

open UniformLSI

variable {d : ℕ}

/-- The one-dimensional Haar measure has no atoms. -/
theorem haarAddCircle_nullSingleton :
    NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  refine ⟨fun x => ?_⟩
  rw [← h]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
  calc (volume : Measure UnitAddCircle) {x}
      ≤ volume (Metric.closedBall x ((δ : ℝ) / 2)) :=
        measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity)))
    _ = ENNReal.ofReal (min 1 (2 * ((δ : ℝ) / 2))) := AddCircle.volume_closedBall (T := 1) _
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal (by
        rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _)
    _ = 0 + δ := by simp

theorem torusHaar_singleton (hd : 1 ≤ d) (x : Torus d) : torusHaar d {x} = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have := haarAddCircle_nullSingleton
  unfold torusHaar
  exact measure_singleton x

theorem ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ x ∂torusHaar d, x ≠ 0 := by
  rw [ae_iff]
  simpa using torusHaar_singleton hd 0

/-- Off the collision point, `kernel` is the time integral of `integrand` over `(0, ∞)`. -/
theorem kernel_eq_integral (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) {x : Torus d} (hx : ¬ (ε = 0 ∧ x = 0)) :
    kernel d s a hd hs hsd ha ε x =
      a / Real.Gamma (((d : ℝ) - s) / 2) * ∫ u in Set.Ioi 0, integrand d s ε x u := by
  rw [kernel, ite_eq_right hx, ← integral_subtype_comap measurableSet_Ioi]
  rfl

theorem kernel_ae_eq (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) :
    kernel d s a hd hs hsd ha ε =ᵐ[torusHaar d]
      fun x => a / Real.Gamma (((d : ℝ) - s) / 2) * ∫ u in Set.Ioi 0, integrand d s ε x u := by
  filter_upwards [ae_ne_zero (d := d) (by omega)] with x hx
  exact kernel_eq_integral d s a hd hs hsd ha ε (fun h => hx h.2)

/-! ### Joint integrability -/

theorem continuousOn_integrand_prod (s : ℝ) (ε : ℝ≥0) :
    ContinuousOn (fun q : Torus d × ℝ => integrand d s ε q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) := by
  intro q hq
  have hq2 : 0 < q.2 := hq.2
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun q : Torus d × ℝ => q.2 ^ (((d : ℝ) - s) / 2 - 1)) q :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hq2.ne')).comp (f := Prod.snd)
      continuous_snd.continuousAt
  have h2 : ContinuousAt (fun q : Torus d × ℝ => hk d (q.2 + ε) q.1) q :=
    (continuousAt_hk (by positivity : 0 < q.2 + ε) q.1).comp
      (f := fun q : Torus d × ℝ => (q.2 + (ε : ℝ), q.1))
      (by fun_prop : Continuous fun q : Torus d × ℝ => (q.2 + (ε : ℝ), q.1)).continuousAt
  exact h1.mul (h2.sub continuousAt_const)

theorem aestronglyMeasurable_integrand_prod (s : ℝ) (ε : ℝ≥0) :
    AEStronglyMeasurable (fun q : Torus d × ℝ => integrand d s ε q.1 q.2)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) := by
  have hm := (continuousOn_integrand_prod (d := d) s ε).aestronglyMeasurable
    (μ := (torusHaar d).prod volume) (MeasurableSet.univ.prod measurableSet_Ioi)
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm

theorem integrable_integrand_prod (d : ℕ) {s : ℝ} (hsd : s < d) (ε : ℝ≥0) :
    Integrable (fun q : Torus d × ℝ => integrand d s ε q.1 q.2)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) := by
  have hA := aestronglyMeasurable_integrand_prod (d := d) s ε
  rw [integrable_prod_iff' hA]
  have hβ : -1 < ((d : ℝ) - s) / 2 - 1 := by linarith
  have hc : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  constructor
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    show Integrable (fun x => u ^ (((d : ℝ) - s) / 2 - 1) * (hk d (u + ε) x - 1)) (torusHaar d)
    exact ((integrable_hk (d := d) (by positivity : 0 < u + ε)).sub
      (integrable_const 1)).const_mul _
  · obtain ⟨C, hC⟩ := exists_integral_abs_hk_sub_one_le d
    have hint := (integrableOn_rpow_mul_exp hβ hc).const_mul C
    refine Integrable.mono' hint hA.norm.prod_swap.integral_prod_right' ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    have hpos : 0 < u ^ (((d : ℝ) - s) / 2 - 1) := Real.rpow_pos_of_pos hu' _
    have heq : ∫ x, ‖integrand d s ε x u‖ ∂torusHaar d =
        u ^ (((d : ℝ) - s) / 2 - 1) * ∫ x, |hk d (u + ε) x - 1| ∂torusHaar d := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [integrand, norm_mul, Real.norm_eq_abs, abs_of_pos hpos]
    show ‖∫ x, ‖integrand d s ε x u‖ ∂torusHaar d‖ ≤
      C * (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(4 * Real.pi ^ 2 * u)))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq]
    calc u ^ (((d : ℝ) - s) / 2 - 1) * ∫ x, |hk d (u + ε) x - 1| ∂torusHaar d
        ≤ u ^ (((d : ℝ) - s) / 2 - 1) * (C * Real.exp (-(4 * Real.pi ^ 2 * u))) :=
          mul_le_mul_of_nonneg_left (hC ε u hu') hpos.le
      _ = C * (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(4 * Real.pi ^ 2 * u))) := by ring

/-- `g_ε ∈ L¹(m)`. -/
theorem integrable_kernel (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) : Integrable (kernel d s a hd hs hsd ha ε) (torusHaar d) := by
  have h := ((integrable_integrand_prod d hsd ε).integral_prod_left).const_mul
    (a / Real.Gamma (((d : ℝ) - s) / 2))
  exact h.congr (kernel_ae_eq d s a hd hs hsd ha ε).symm

end UniformLSI.Lib.Kernel
