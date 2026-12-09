module

public import Mathlib
public import UniformLSI.Lib.Mobile.IntC2
public import UniformLSI.Lib.Mobile.MeasParam

/-!
# Parametrised `C²` integrals with abstract derivatives
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem c2_param_integral {d : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {U : Set (Eucl d)} (hU : IsOpen U) (f : α → Eucl d → ℝ) (M : α → ℝ) (hM : Integrable M μ)
    (H1 : ∀ᵐ a ∂μ, ∀ z ∈ U, DifferentiableAt ℝ (f a) z)
    (H2 : ∀ᵐ a ∂μ, ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ (f a)) z)
    (b0 : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖f a z‖ ≤ M a)
    (b1 : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖fderiv ℝ (f a) z‖ ≤ M a)
    (b2 : ∀ᵐ a ∂μ, ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ (f a)) z‖ ≤ M a)
    (hm : ∀ w ∈ U, AEMeasurable (fun a => f a w) μ) :
    ∀ z ∈ U, HasFDerivAt (fun z => ∫ a, f a z ∂μ) (∫ a, fderiv ℝ (f a) z ∂μ) z ∧
      HasFDerivAt (fun z => ∫ a, fderiv ℝ (f a) z ∂μ) (∫ a, fderiv ℝ (fderiv ℝ (f a)) z ∂μ) z ∧
      ‖∫ a, f a z ∂μ‖ ≤ ∫ a, M a ∂μ ∧ ‖∫ a, fderiv ℝ (f a) z ∂μ‖ ≤ ∫ a, M a ∂μ ∧
      ‖∫ a, fderiv ℝ (fderiv ℝ (f a)) z ∂μ‖ ≤ ∫ a, M a ∂μ := by
  have m1 : ∀ z ∈ U, AEMeasurable (fun a => fderiv ℝ (f a) z) μ := fun z hz =>
    aemeasurable_fderiv_param hU f hm hz (H1.mono fun a ha => ha z hz)
  have m2 : ∀ z ∈ U, AEMeasurable (fun a => fderiv ℝ (fderiv ℝ (f a)) z) μ := fun z hz =>
    aemeasurable_fderiv_param hU (fun a => fderiv ℝ (f a)) m1 hz (H2.mono fun a ha => ha z hz)
  have key := hasFDerivAt_integral_c2 μ hU f (fun a z => fderiv ℝ (f a) z)
    (fun a z => fderiv ℝ (fderiv ℝ (f a)) z) M hM
    (H1.mono fun a ha z hz => (ha z hz).hasFDerivAt)
    (H2.mono fun a ha z hz => (ha z hz).hasFDerivAt) b0 b1 b2
    (fun z hz => (hm z hz).aestronglyMeasurable) (fun z hz => (m1 z hz).aestronglyMeasurable)
    (fun z hz => (m2 z hz).aestronglyMeasurable)
  intro z hz
  refine ⟨(key z hz).1, (key z hz).2, ?_, ?_, ?_⟩
  · exact norm_integral_le_of_norm_le hM (b0.mono fun a ha => ha z hz)
  · exact norm_integral_le_of_norm_le hM (b1.mono fun a ha => ha z hz)
  · exact norm_integral_le_of_norm_le hM (b2.mono fun a ha => ha z hz)

theorem tsum_c2 {d : ℕ} {ι : Type*} {U : Set (Eucl d)} (hU : IsOpen U) (hU' : IsPreconnected U)
    {z0 : Eucl d} (hz0 : z0 ∈ U) (g : ι → Eucl d → ℝ) (u0 u1 u2 : ι → ℝ)
    (s0 : Summable u0) (s1 : Summable u1) (s2 : Summable u2)
    (hg : ∀ n, ContDiff ℝ 2 (g n))
    (b0 : ∀ n, ∀ z ∈ U, ‖g n z‖ ≤ u0 n)
    (b1 : ∀ n, ∀ z ∈ U, ‖fderiv ℝ (g n) z‖ ≤ u1 n)
    (b2 : ∀ n, ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ (g n)) z‖ ≤ u2 n) :
    ∀ z ∈ U, DifferentiableAt ℝ (fun z => ∑' n, g n z) z ∧
      DifferentiableAt ℝ (fderiv ℝ (fun z => ∑' n, g n z)) z ∧
      ‖∑' n, g n z‖ ≤ ∑' n, u0 n ∧ ‖fderiv ℝ (fun z => ∑' n, g n z) z‖ ≤ ∑' n, u1 n ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => ∑' n, g n z)) z‖ ≤ ∑' n, u2 n := by
  have hd1 : ∀ n z, DifferentiableAt ℝ (g n) z := fun n z => ((hg n).differentiable (by norm_num)) z
  have hd2 : ∀ n z, DifferentiableAt ℝ (fderiv ℝ (g n)) z := fun n z =>
    (((hg n).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have key := hasFDerivAt_tsum_c2 hU hU' g (fun n z => fderiv ℝ (g n) z)
    (fun n z => fderiv ℝ (fderiv ℝ (g n)) z) u0 u1 u2 s0 s1 s2
    (fun n z _ => (hd1 n z).hasFDerivAt) (fun n z _ => (hd2 n z).hasFDerivAt) b0 b1 b2 hz0
  intro z hz
  obtain ⟨k1, k2⟩ := key z hz
  have hF' : fderiv ℝ (fun z => ∑' n, g n z) =ᶠ[𝓝 z] fun z => ∑' n, fderiv ℝ (g n) z := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (key y hy).1.fderiv
  have k3 : HasFDerivAt (fderiv ℝ (fun z => ∑' n, g n z)) (∑' n, fderiv ℝ (fderiv ℝ (g n)) z) z :=
    k2.congr_of_eventuallyEq hF'
  have e1 : fderiv ℝ (fun z => ∑' n, g n z) z = ∑' n, fderiv ℝ (g n) z := k1.fderiv
  have e2 : fderiv ℝ (fderiv ℝ (fun z => ∑' n, g n z)) z = ∑' n, fderiv ℝ (fderiv ℝ (g n)) z :=
    k3.fderiv
  refine ⟨k1.differentiableAt, k3.differentiableAt, ?_, ?_, ?_⟩
  · exact tsum_of_norm_bounded s0.hasSum fun n => b0 n z hz
  · rw [e1]
    exact tsum_of_norm_bounded s1.hasSum fun n => b1 n z hz
  · rw [e2]
    exact tsum_of_norm_bounded (f := fun n => fderiv ℝ (fderiv ℝ (g n)) z) s2.hasSum fun n => b2 n z hz

end

end UniformLSI.Lib.Mobile
