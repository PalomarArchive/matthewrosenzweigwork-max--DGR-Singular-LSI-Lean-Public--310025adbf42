/-
`app:periodicbulk#abstract-replacement-gap` (App. A, L4562–L4644, interface L2402–L2412),
end-to-end on `L²(P*)` for the operator `-L = -∑ L_i` (`Tgen`).

Interface data: the remainder kernel `T_X(z,v)` (`Tk`, `0 ≤ T_X ≤ 1`) with
`b(X,z) b(X,v) = b(X,z) b(X,v)(1 - T_X(z,v)) + b(X,z) b(X,v) T_X(z,v)`, where the joint weight
`w₂ = ρ(X) b(X,z) b(X,v)(1 - T_X(z,v))` (the Gibbs weight on `N+2` points restricted to
admissibility) is invariant under `x_i ↔ z` and `x_j ↔ v`; the kernel bounds
`T_X ≥ -ε I`, `⟨G, T_X G⟩ ≤ D ‖G‖²` on `L²(σ)`; the diagonal bound
`∑ ‖L_i f‖² ≥ (z₀/2) J(f)`.

Conclusion: `‖L f‖² ≥ (z₀/2 - 2(Nε + D)) J(f)`.
-/
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.AdjointFormula
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.KernelCross
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.MixedIncrement
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.ReplacementGap
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.Ergodicity

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

section Model

variable (σ : Measure Ω) [IsProbabilityMeasure σ] (ρ : (Fin N → Ω) → ℝ)
  (b : (Fin N → Ω) × Ω → ℝ)
  (hρm : Measurable ρ) (hbm : Measurable b) (hρ0 : ∀ X, 0 ≤ ρ X) (hb1 : ∀ p, b p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p)

/-- `-L = -∑_i L_i`. -/
noncomputable def Tgen : Lp ℝ 2 (Pstar σ ρ) →L[ℝ] Lp ℝ 2 (Pstar σ ρ) :=
  -∑ i, Lop σ ρ b hρm hbm hρ0 hb1 hbal i

/-- Increment `F(X^{i→z}) - F(X)`. -/
def incr (F : (Fin N → Ω) → ℝ) (i : Fin N) (p : (Fin N → Ω) × Ω) : ℝ := F (exch i p).1 - F p.1

lemma measurable_incr (F : (Fin N → Ω) → ℝ) (hFm : Measurable F) (i : Fin N) :
    Measurable (incr F i) :=
  (hFm.comp (measurable_exch i).fst).sub (hFm.comp measurable_fst)

lemma Tgen_isSymmetric :
    ((Tgen σ ρ b hρm hbm hρ0 hb1 hbal : _ →L[ℝ] _) :
      Lp ℝ 2 (Pstar σ ρ) →ₗ[ℝ] Lp ℝ 2 (Pstar σ ρ)).IsSymmetric := by
  intro f h
  simp only [Tgen, ContinuousLinearMap.coe_coe, neg_apply,
    _root_.sum_apply, inner_neg_left, inner_neg_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Lop_isSymmetric σ ρ b hρm hbm hρ0 hb1 hbal i f h

/-- `J(f) = ⟪f, -L f⟫ = ∑_i ½ ∫ ρ b (F(X^{i→z}) - F(X))²`. -/
theorem inner_Tgen_formula (hb0 : ∀ p, 0 ≤ b p) (f : Lp ℝ 2 (Pstar σ ρ))
    (F : (Fin N → Ω) → ℝ) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    ⟪f, Tgen σ ρ b hρm hbm hρ0 hb1 hbal f⟫_ℝ =
      ∑ i, (1 / 2) * ∫ p, ρ p.1 * b p * incr F i p ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod σ) := by
  simp only [Tgen, neg_apply, _root_.sum_apply,
    ← Finset.sum_neg_distrib, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact inner_neg_Lop_formula σ ρ b hρm hbm hρ0 hb1 hbal hb0 i f F hF

theorem inner_Tgen_nonneg (hb0 : ∀ p, 0 ≤ b p) (f : Lp ℝ 2 (Pstar σ ρ)) :
    0 ≤ ⟪f, Tgen σ ρ b hρm hbm hρ0 hb1 hbal f⟫_ℝ := by
  set F := (Lp.aestronglyMeasurable f).mk
  rw [inner_Tgen_formula σ ρ b hρm hbm hρ0 hb1 hbal hb0 f F (Lp.aestronglyMeasurable f).ae_eq_mk]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (integral_nonneg fun p =>
    mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (sq_nonneg _))

include hρm hbm hρ0 hb1 hbal in
lemma integrable_rho_b_incr_sq (hb0 : ∀ p, 0 ≤ b p) (i : Fin N) (f : Lp ℝ 2 (Pstar σ ρ))
    (F : (Fin N → Ω) → ℝ) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    Integrable (fun p => ρ p.1 * b p * incr F i p ^ 2)
      ((Measure.pi fun _ : Fin N => σ).prod σ) := by
  have hsub : (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f) -
      liftA σ ρ b hρm hbm hρ0 hb1 f : _ → ℝ) =ᵐ[Wmeas σ ρ b] incr F i := by
    filter_upwards [Lp.coeFn_sub (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f))
        (liftA σ ρ b hρm hbm hρ0 hb1 f),
      coeFn_exchU_liftA_rep σ ρ b hρm hbm hρ0 hb1 hbal i f F hF,
      coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 f F hF] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; rfl
  have h1 := ((Lp.memLp _).ae_eq hsub).integrable_sq
  rw [Wmeas, integrable_withDensity_ofReal (d := fun p => ρ p.1 * b p) _
    ((hρm.comp measurable_fst).mul hbm) (fun p => mul_nonneg (hρ0 _) (hb0 _))] at h1
  simpa [mul_assoc] using h1

end Model

end RieszPoincare.Providers.PeriodicBulk
