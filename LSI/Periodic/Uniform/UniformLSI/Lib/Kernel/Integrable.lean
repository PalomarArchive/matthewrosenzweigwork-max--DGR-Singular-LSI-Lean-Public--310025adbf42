module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Lib.Kernel.HeatBounds

/-!
# Integrability of the time integrand of the heat representation (2.1)

Off the collision point (`ε ≠ 0 ∨ x ≠ 0`), `t ↦ t^{α/2-1} (p_{t+ε}(x) - 1)` is integrable on
`(0, ∞)`: it is continuous there and bounded by `C t^{α/2-1} e^{-4π²t}`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Kernel

open UniformLSI

variable {d : ℕ}

/-- The time integrand of (2.1) as a function of real time. -/
noncomputable def integrand (d : ℕ) (s : ℝ) (ε : ℝ≥0) (x : Torus d) (u : ℝ) : ℝ :=
  u ^ (((d : ℝ) - s) / 2 - 1) * (hk d (u + ε) x - 1)

theorem continuousAt_hk_shift (ε : ℝ≥0) (x : Torus d) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun u : ℝ => hk d (u + ε) x) u :=
  (continuousAt_hk (by positivity : 0 < u + ε) x).comp (f := fun u : ℝ => (u + (ε : ℝ), x))
    (by fun_prop : Continuous fun u : ℝ => (u + (ε : ℝ), x)).continuousAt

theorem continuousAt_integrand (s : ℝ) (ε : ℝ≥0) (x : Torus d) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (integrand d s ε x) u :=
  (Real.continuousAt_rpow_const _ _ (Or.inl hu.ne')).mul
    ((continuousAt_hk_shift ε x hu).sub continuousAt_const)

theorem integrableOn_integrand (d : ℕ) {s : ℝ} (hsd : s < d) (ε : ℝ≥0) (x : Torus d)
    (hx : ε ≠ 0 ∨ x ≠ 0) : IntegrableOn (integrand d s ε x) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := exists_abs_hk_sub_one_le d ε x hx
  have hβ : -1 < ((d : ℝ) - s) / 2 - 1 := by linarith
  have hc : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hint := (integrableOn_rpow_mul_exp hβ hc).const_mul C
  refine Integrable.mono' hint ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable
      (fun u hu => (continuousAt_integrand s ε x hu).continuousWithinAt) measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    rw [integrand, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hu' _)]
    calc u ^ (((d : ℝ) - s) / 2 - 1) * |hk d (u + ε) x - 1|
        ≤ u ^ (((d : ℝ) - s) / 2 - 1) * (C * Real.exp (-(4 * Real.pi ^ 2 * u))) :=
          mul_le_mul_of_nonneg_left (hC u hu') (Real.rpow_pos_of_pos hu' _).le
      _ = C * (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(4 * Real.pi ^ 2 * u))) := by ring

/-- The frozen form (time integral over the subtype `(0, ∞)` with the comap measure). -/
theorem kernel_integrand_integrable' (d : ℕ) (s a : ℝ) (_hd : 2 ≤ d) (_hs : 0 ≤ s) (hsd : s < d)
    (_ha : 0 < a) (ε : ℝ≥0) (x : Torus d) (hx : ε ≠ 0 ∨ x ≠ 0) :
    Integrable (fun t : Set.Ioi (0 : ℝ) => (t : ℝ) ^ (((d : ℝ) - s) / 2 - 1) *
        (heatKernel d ⟨(t : ℝ) + ε, add_pos_of_pos_of_nonneg t.2 ε.2⟩ x - 1))
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp (integrableOn_integrand d hsd ε x hx)

end UniformLSI.Lib.Kernel
