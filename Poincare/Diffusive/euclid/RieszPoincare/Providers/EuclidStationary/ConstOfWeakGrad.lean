import Tablet.OneParticle
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# A locally integrable function with vanishing weak gradient is a.e. constant

Generic ingredient of `pr:macroeu#log-density-fixed-point` (source L2853–L2857, "exhausting
space by balls proves `∇(log ρ + V + β g*ρ) = 0`", i.e. a function with zero distributional
gradient on `ℝ^d` is constant).

Proof: mollify by normalised bumps `φₙ`; `φₙ * f` is smooth with derivative
`w ↦ ∫ ∂_w φₙ(x−t) f(t) dt = −∫ ∂_w[φₙ(x−·)] f = 0`, hence constant; by the Lebesgue
differentiation form `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`,
`φₙ * f → f` a.e., so `f` is a.e. equal to the common limit of the constants.
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff

namespace RieszPoincare.EuclidStationary

variable {d : ℕ}

/-- The bump of radii `1/(n+2) < 2/(n+2)` centred at `0`. -/
noncomputable def stdBump (n : ℕ) : ContDiffBump (0 : OneParticle d) where
  rIn := 1 / ((n : ℝ) + 2)
  rOut := 2 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact div_lt_div_of_pos_right (by norm_num) this

lemma stdBump_rOut_tendsto :
    Tendsto (fun n : ℕ => (stdBump (d := d) n).rOut) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa [stdBump] using h.const_div_atTop 2

lemma stdBump_rOut_le (n : ℕ) :
    (stdBump (d := d) n).rOut ≤ 2 * (stdBump (d := d) n).rIn := by
  simp only [stdBump]
  rw [mul_one_div]

/-- The mollified function `φₙ * f` (bump on the right). -/
noncomputable def mollify (n : ℕ) (f : OneParticle d → ℝ) : OneParticle d → ℝ :=
  f ⋆[(lsmul ℝ ℝ).flip, volume] ((stdBump (d := d) n).normed volume)

lemma mollify_eq (n : ℕ) (f : OneParticle d → ℝ) :
    mollify n f = (stdBump (d := d) n).normed volume ⋆[lsmul ℝ ℝ, volume] f := by
  unfold mollify
  exact (convolution_flip _).symm

/-- **Zero weak gradient ⇒ a.e. constant.** -/
theorem ae_eq_const_of_weakFDeriv_eq_zero {f : OneParticle d → ℝ}
    (hf : LocallyIntegrable f volume)
    (h : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * f x = 0) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  -- each mollification is constant
  have hconst : ∀ n x, mollify n f x = mollify n f 0 := by
    intro n
    set φ := (stdBump (d := d) n).normed volume with hφdef
    have hφc : ContDiff ℝ ∞ φ := (stdBump n).contDiff_normed
    have hφs : HasCompactSupport φ := (stdBump n).hasCompactSupport_normed
    have hφ1 : ContDiff ℝ 1 φ := hφc.of_le (by simp)
    have hder : ∀ x₀, HasFDerivAt (mollify n f) (0 : OneParticle d →L[ℝ] ℝ) x₀ := by
      intro x₀
      have H := hφs.hasFDerivAt_convolution_right ((lsmul ℝ ℝ).flip) hf hφ1 x₀
      suffices hz0 : (f ⋆[((lsmul ℝ ℝ).flip).precompR (OneParticle d), volume]
          fderiv ℝ φ) x₀ = 0 by
        rw [hz0] at H; exact H
      apply ContinuousLinearMap.ext
      intro w
      rw [convolution_precompR_apply _ hf (hφs.fderiv ℝ)
        (hφc.continuous_fderiv (by simp)) x₀ w, convolution_def]
      -- the test function `ψ t = φ (x₀ - t)`
      set ψ : OneParticle d → ℝ := fun t => φ (x₀ - t) with hψ
      have hψc : ContDiff ℝ ∞ ψ := hφc.comp (contDiff_const.sub contDiff_id)
      have hψs : HasCompactSupport ψ := by
        have : ψ = φ ∘ (Homeomorph.subLeft x₀) := rfl
        rw [this]
        exact hφs.comp_homeomorph _
      have hψd : ∀ t, fderiv ℝ ψ t w = -(fderiv ℝ φ (x₀ - t) w) := by
        intro t
        have hd : HasFDerivAt ψ ((fderiv ℝ φ (x₀ - t)).comp (-(ContinuousLinearMap.id ℝ _))) t := by
          have h1 : HasFDerivAt (fun t : OneParticle d => x₀ - t)
              (-(ContinuousLinearMap.id ℝ (OneParticle d))) t := by
            simpa using (hasFDerivAt_id t).const_sub x₀
          exact ((hφc.differentiable (by simp)).differentiableAt.hasFDerivAt).comp t h1
        rw [hd.fderiv]
        simp
      have hz := h ψ hψc hψs w
      simp only [hψd, neg_mul, integral_neg, neg_eq_zero] at hz
      simp only [zero_apply, flip_apply, lsmul_apply, smul_eq_mul]
      rw [← hz]
    have hdiff : Differentiable ℝ (mollify n f) := fun x => (hder x).differentiableAt
    exact fun x => is_const_of_fderiv_eq_zero hdiff (fun x => (hder x).fderiv) x 0
  -- a.e. convergence of the mollifications
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun n : ℕ => stdBump (d := d) n) (l := atTop) (K := 2) stdBump_rOut_tendsto
    (Eventually.of_forall stdBump_rOut_le) hf
  have hae' : ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      Tendsto (fun n => mollify n f 0) atTop (𝓝 (f x)) := by
    filter_upwards [hae] with x hx
    refine hx.congr fun n => ?_
    rw [← mollify_eq, hconst n x]
  obtain ⟨x₀, hx₀⟩ := hae'.exists
  refine ⟨f x₀, ?_⟩
  filter_upwards [hae'] with x hx
  exact tendsto_nhds_unique hx hx₀

end RieszPoincare.EuclidStationary
