module

public import RieszPoincare.Providers.SmoothCase.Interfaces
public import RieszPoincare.Providers.SmoothCase.Centering
public import RieszPoincare.Providers.SmoothCase.DensityBounds
public import RieszPoincare.Providers.SmoothCase.Symmetrize
public import RieszPoincare.Providers.PeriodicBulk.Assembly.FixedN

@[expose] public section

set_option autoImplicit false

/-!
# `eq:bad` from the centered assertion of `prop:periodic-bulk` (source L290–L336)

`eqBad_of_bulk : PeriodicBulkCentered → EqBadStmt`, following the source:

* `sec:reduction#smooth-density-bounds` (DensityBounds.lean): common bounds `q₋ = e^{-D}`,
  `q₊ = e^{D}`;
* `sec:reduction#fixed-N-gap` (L296): the audited `periodic_bulk_fixedN`;
* `eq:labeled-failing-tests` (L296–L301): failure of a uniform gap forces `N → ∞` and gives
  normalized centered tests `v_N` with `E_P(v_N) → 0` (`normalizedTest`);
* `eq:bulk` (L290–L296): the interface `PeriodicBulkCentered` at `u = (d+s)/2`;
* `eq:mass-on-overcrowding` (L303–L312), via `sec:reduction#centering-calculation`
  (Centering.lean);
* `eq:bad#square-symmetrization` (L314–L330, Symmetrize.lean) with `ε = N^{-2}`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase

open RieszPoincare.Providers.PeriodicBulk

variable {d N : ℕ}

/-! ### Normalization of a failing test (`eq:labeled-failing-tests`) -/

/-- `v = (f - E f)/√Var f`. -/
noncomputable def normalizedTest (f : Configuration d N → ℝ) (m V : ℝ) (X : Configuration d N) :
    ℝ := (Real.sqrt V)⁻¹ * (f X - m)

theorem normalizedTest_mem_smoothCore {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (m V : ℝ) : normalizedTest f m V ∈ SmoothCore d N := by
  have hF : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  show ContDiff ℝ ∞ (fun y => (Real.sqrt V)⁻¹ * (f (ConfigurationLift d N y) - m))
  exact contDiff_const.mul (hF.sub contDiff_const)

theorem norm_coordinateGradient_normalizedTest {f : Configuration d N → ℝ}
    (hf : f ∈ SmoothCore d N) (m V : ℝ) (X : Configuration d N) :
    ‖CoordinateGradient (normalizedTest f m V) X‖ ^ 2 =
      (Real.sqrt V)⁻¹ ^ 2 * ‖CoordinateGradient f X‖ ^ 2 := by
  have hF : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  rw [norm_coordinateGradient_sq, norm_coordinateGradient_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  have e : (fun z => normalizedTest f m V (ConfigurationLift d N z)) =
      fun z => (Real.sqrt V)⁻¹ * (f (ConfigurationLift d N z) - m) := rfl
  rw [e, fderiv_const_mul ((hF.sub contDiff_const).differentiable (by simp) _),
    fderiv_sub_const]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem normalizedTest_props {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsProbabilityMeasure P] (hV : 0 < variance f P) :
    ∫ X, normalizedTest f (∫ Y, f Y ∂P) (variance f P) X ∂P = 0 ∧
    ∫ X, normalizedTest f (∫ Y, f Y ∂P) (variance f P) X ^ 2 ∂P = 1 ∧
    energy (normalizedTest f (∫ Y, f Y ∂P) (variance f P)) P = energy f P / variance f P := by
  obtain ⟨hfm, C, hC⟩ := Mollify.smoothCore_bounded hf
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable C
    (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hC X)
  set m := ∫ Y, f Y ∂P
  set V := variance f P
  have hVeq : V = ∫ X, (f X - m) ^ 2 ∂P := by
    exact variance_eq_integral hfm.aemeasurable
  have hsV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  have hsV0 : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  refine ⟨?_, ?_, ?_⟩
  · simp only [normalizedTest]
    rw [integral_const_mul, integral_sub hfi (integrable_const _), integral_const]
    simp [m]
  · simp only [normalizedTest, mul_pow]
    rw [integral_const_mul, ← hVeq, inv_pow, hsV, inv_mul_cancel₀ hV.ne']
  · unfold energy
    simp_rw [norm_coordinateGradient_normalizedTest hf]
    rw [integral_const_mul, inv_pow, hsV]
    ring

/-! ### Permutation invariance and measurability of `𝒢_N` -/

theorem measurableSet_goodSet (s K : ℝ) (M : ℕ) (u : ℝ) (N : ℕ) :
    MeasurableSet (goodSet d s K M u N) :=
  measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) (hLevel s N) (torusCap K M N u) N

theorem goodSet_relabel (s K : ℝ) (M : ℕ) (u : ℝ) (σ : Equiv.Perm (Fin N))
    (X : Configuration d N) : X ∘ σ ∈ goodSet d s K M u N ↔ X ∈ goodSet d s K M u N :=
  occAdm_perm (torusIdx d) (hLevel s N) (torusCap K M N u) N X σ

theorem compl_goodSet_relabel (s K : ℝ) (M : ℕ) (u : ℝ) (σ : Equiv.Perm (Fin N))
    (X : Configuration d N) : X ∘ σ ∈ (goodSet d s K M u N)ᶜ ↔ X ∈ (goodSet d s K M u N)ᶜ :=
  not_congr (goodSet_relabel s K M u σ X)

end RieszPoincare.Providers.SmoothCase
