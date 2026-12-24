module

public import Mathlib
public import UniformLSI.Lib.Mobile.Chart

/-!
# Two derivatives under the integral sign and under a series
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem hasFDerivAt_integral_c2 {d : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {U : Set (Eucl d)} (hU : IsOpen U) (f : α → Eucl d → ℝ)
    (f1 : α → Eucl d → (Eucl d →L[ℝ] ℝ))
    (f2 : α → Eucl d → (Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ)) (M : α → ℝ) (hM : Integrable M μ)
    (h1 : ∀ᵐ a ∂μ, ∀ z ∈ U, HasFDerivAt (f a) (f1 a z) z)
    (h2 : ∀ᵐ a ∂μ, ∀ z ∈ U, HasFDerivAt (f1 a) (f2 a z) z)
    (b0 : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖f a z‖ ≤ M a)
    (b1 : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖f1 a z‖ ≤ M a)
    (b2 : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖f2 a z‖ ≤ M a)
    (m0 : ∀ z ∈ U, AEStronglyMeasurable (fun a => f a z) μ)
    (m1 : ∀ z ∈ U, AEStronglyMeasurable (fun a => f1 a z) μ)
    (m2 : ∀ z ∈ U, AEStronglyMeasurable (fun a => f2 a z) μ) :
    ∀ z ∈ U, HasFDerivAt (fun z => ∫ a, f a z ∂μ) (∫ a, f1 a z ∂μ) z ∧
      HasFDerivAt (fun z => ∫ a, f1 a z ∂μ) (∫ a, f2 a z ∂μ) z := by
  intro z0 hz0
  have hUn : U ∈ 𝓝 z0 := hU.mem_nhds hz0
  have hev0 : ∀ᶠ x in 𝓝 z0, AEStronglyMeasurable (fun a => f a x) μ :=
    Filter.eventually_of_mem hUn fun x hx => m0 x hx
  have hev1 : ∀ᶠ x in 𝓝 z0, AEStronglyMeasurable (fun a => f1 a x) μ :=
    Filter.eventually_of_mem hUn fun x hx => m1 x hx
  have hi0 : Integrable (fun a => f a z0) μ :=
    Integrable.mono' hM (m0 z0 hz0) (b0.mono fun a ha => ha z0 hz0)
  have hi1 : Integrable (fun a => f1 a z0) μ :=
    Integrable.mono' hM (m1 z0 hz0) (b1.mono fun a ha => ha z0 hz0)
  refine ⟨?_, ?_⟩
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x a => f a x)
      (F' := fun x a => f1 a x) (bound := M) hUn hev0 hi0 (m1 z0 hz0)
      (b1.mono fun a ha x hx => ha x hx) hM (h1.mono fun a ha x hx => ha x hx)
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x a => f1 a x)
      (F' := fun x a => f2 a x) (bound := M) hUn hev1 hi1 (m2 z0 hz0)
      (b2.mono fun a ha x hx => ha x hx) hM (h2.mono fun a ha x hx => ha x hx)

theorem hasFDerivAt_tsum_c2 {d : ℕ} {ι : Type*} {U : Set (Eucl d)} (hU : IsOpen U)
    (hU' : IsPreconnected U) (g : ι → Eucl d → ℝ) (g1 : ι → Eucl d → (Eucl d →L[ℝ] ℝ))
    (g2 : ι → Eucl d → (Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ)) (u0 u1 u2 : ι → ℝ)
    (s0 : Summable u0) (s1 : Summable u1) (s2 : Summable u2)
    (h1 : ∀ n, ∀ z ∈ U, HasFDerivAt (g n) (g1 n z) z)
    (h2 : ∀ n, ∀ z ∈ U, HasFDerivAt (g1 n) (g2 n z) z)
    (b0 : ∀ n, ∀ z ∈ U, ‖g n z‖ ≤ u0 n) (b1 : ∀ n, ∀ z ∈ U, ‖g1 n z‖ ≤ u1 n)
    (b2 : ∀ n, ∀ z ∈ U, ‖g2 n z‖ ≤ u2 n) {z0 : Eucl d} (hz0 : z0 ∈ U) :
    ∀ z ∈ U, HasFDerivAt (fun z => ∑' n, g n z) (∑' n, g1 n z) z ∧
      HasFDerivAt (fun z => ∑' n, g1 n z) (∑' n, g2 n z) z := by
  intro z hz
  have hg0 : Summable fun n => g n z0 :=
    Summable.of_norm_bounded s0 fun n => b0 n z0 hz0
  have hg1 : Summable fun n => g1 n z0 :=
    Summable.of_norm_bounded s1 fun n => b1 n z0 hz0
  exact ⟨hasFDerivAt_tsum_of_isPreconnected s1 hU hU' h1 b1 hz0 hg0 hz,
    hasFDerivAt_tsum_of_isPreconnected s2 hU hU' h2 b2 hz0 hg1 hz⟩

end

end UniformLSI.Lib.Mobile
