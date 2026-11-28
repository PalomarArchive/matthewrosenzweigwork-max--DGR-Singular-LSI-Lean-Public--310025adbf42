import RieszPoincare.Providers.EuclidPosCore.Mollify

set_option autoImplicit false

/-!
# Lipschitz representative of a function with bounded weak gradient (sub-lane 4c)


has weak gradient `F` with `‖F‖ ≤ L` everywhere, then `u` agrees a.e. with an `L`-Lipschitz
function.

Route: the mollifications `u_n = φₙ * u` are smooth with `∂_w u_n = φₙ * ⟪F, w⟫`
(`EuclidPosCore.fderiv_mollify_apply`), so `‖D u_n‖ ≤ L` and `u_n` is `L`-Lipschitz; `u_n → u` on
a full-measure set `S` (Lebesgue differentiation, `mollify_tendsto_ae`), where `u|_S` is therefore
`L`-Lipschitz; McShane (`LipschitzOnWith.extend_real`) extends it to `ℝ^d`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.MarkLog

open RieszPoincare.EuclidPosCore RieszPoincare.EuclidStationary

variable {d : ℕ}

/-- `|φₙ * h| ≤ M` when `|h| ≤ M` everywhere. -/
lemma abs_mollify_le_of_abs_le {h : OneParticle d → ℝ} {M : ℝ} (hM : ∀ t, |h t| ≤ M)
    (n : ℕ) (x : OneParticle d) : |mollify n h x| ≤ M := by
  rw [mollify_apply]
  have i0 : Integrable fun t => eta (d := d) n (x - t) :=
    (eta_sub_continuous n x).integrable_of_hasCompactSupport (eta_sub_hasCompactSupport n x)
  calc |∫ t, eta n (x - t) * h t| ≤ ∫ t, eta n (x - t) * M := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (i0.mul_const M) (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eta_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hM t) (eta_nonneg _ _)
    _ = M := by rw [integral_mul_const, integral_eta_sub, one_mul]

/-- **Lipschitz representative (generic, sub-lane 4c).** A locally integrable `u` whose weak
gradient `F` satisfies `‖F‖ ≤ L` everywhere agrees a.e. with an `L`-Lipschitz function. -/
theorem exists_lipschitzWith_ae_eq_of_weakGrad {u : OneParticle d → ℝ}
    {F : OneParticle d → OneParticle d} {L : ℝ} (hu : LocallyIntegrable u volume)
    (hFL : ∀ x, ‖F x‖ ≤ L)
    (hweak : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * u x = -∫ x, ψ x * ⟪F x, w⟫) :
    ∃ Ψ : OneParticle d → ℝ, LipschitzWith (Real.toNNReal L) Ψ ∧ u =ᵐ[volume] Ψ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hFL 0)
  set K : NNReal := Real.toNNReal L with hK
  have hKL : (K : ℝ) = L := Real.coe_toNNReal _ hL0
  -- each mollification is `L`-Lipschitz
  have hlip : ∀ n, LipschitzWith K (mollify n u) := by
    intro n
    have hdiff : Differentiable ℝ (mollify n u) :=
      (contDiff_mollify n hu).differentiable (by simp)
    refine lipschitzWith_of_nnnorm_fderiv_le hdiff fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, hKL]
    refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun w => ?_
    have hwk : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, fderiv ℝ ψ x w * u x = -∫ x, ψ x * ⟪F x, w⟫ :=
      fun ψ hψ hψs => hweak ψ hψ hψs w
    rw [fderiv_mollify_apply hu w hwk n x, Real.norm_eq_abs]
    refine abs_mollify_le_of_abs_le (fun t => ?_) n x
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hFL t) (norm_nonneg _))
  -- the good set
  set S : Set (OneParticle d) := {x | Tendsto (fun n => mollify n u x) atTop (𝓝 (u x))}
    with hS
  have hae : ∀ᵐ x ∂(volume : Measure (OneParticle d)), x ∈ S := mollify_tendsto_ae hu
  have hlipS : LipschitzOnWith K u S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hxy : Tendsto (fun n => dist (mollify n u x) (mollify n u y)) atTop
        (𝓝 (dist (u x) (u y))) := (hx : _).dist hy
    exact le_of_tendsto' hxy fun n => (hlip n).dist_le_mul x y
  obtain ⟨Ψ, hΨ, hEq⟩ := hlipS.extend_real
  refine ⟨Ψ, hΨ, ?_⟩
  filter_upwards [hae] with x hx
  exact hEq hx

end RieszPoincare.Providers.MarkLog
