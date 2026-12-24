module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Consts

@[expose] public section

set_option autoImplicit false

/-!
# Summed test-derivative terms (`#background-test-derivative-terms`, source L1205–L1216)

`test_sum`: for cube fields `v_Q` with `|v_Q| ≤ K χ_Q`,
`∑_Q |E_P[h_Q D_{v_Q} h_Q]| ≤ K √(C m_r) (E f²)^{1/2} E(f)^{1/2} + (3/2) K₁ K J³ 2^j E f²`.
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.SmoothCase.MidTestCost
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d N : ℕ}

theorem test_sum {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) {j : ℕ} {Csh K : ℝ}
    (hCsh : 0 ≤ Csh) (hK : 0 ≤ K)
    (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d u j X * mr N u j)
    (v : (Fin d → ℤ) → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ∀ κ x, ‖v κ x‖ ≤ K * chiP d j (cellCenter d j κ) x)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P]
    (hint : ∀ κ, Integrable (fun X => hQ d u j κ f X * commonDeriv (v κ) (hQ d u j κ f) X) P) :
    ∑ κ ∈ cellBox d j, |∫ X, hQ d u j κ f X * commonDeriv (v κ) (hQ d u j κ f) X ∂P| ≤
      K * √(Csh * mr N u j) * (√(∫ X, f X ^ 2 ∂P) * √(energy f P)) +
        K * (3 / 2 * K1 d u) * (1 + (j : ℝ)) ^ 3 * 2 ^ j * ∫ X, f X ^ 2 ∂P := by
  have hf1 := contDiff_one_of_smoothCore hf
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hf1.continuous
  obtain ⟨Cg, hCg⟩ := exists_norm_coordinateGradient_le hf1
  have hfm : Measurable f := measurable_of_lift hf1.continuous
  have hgm := (measurable_coordinateGradient hf1).norm
  have iFG : Integrable (fun X => |f X| * ‖CoordinateGradient f X‖) P :=
    integrable_of_abs_le (hfm.abs.mul hgm) (C := Cf * Cg) fun X => by
      rw [abs_mul, abs_abs, abs_norm]
      exact mul_le_mul (hCf X) (hCg X) (norm_nonneg _) ((abs_nonneg _).trans (hCf X))
  have iF2 : Integrable (fun X => f X ^ 2) P := integrable_sq_of_smoothCore hf P
  set α₁ := K * √(Csh * mr N u j)
  set α₂ := K * (3 / 2 * K1 d u) * (1 + (j : ℝ)) ^ 3 * 2 ^ j
  have iDom : Integrable (fun X => α₁ * (|f X| * ‖CoordinateGradient f X‖) + α₂ * f X ^ 2) P :=
    (iFG.const_mul α₁).add (iF2.const_mul α₂)
  have hpt : ∀ X, ∑ κ ∈ cellBox d j, |hQ d u j κ f X * commonDeriv (v κ) (hQ d u j κ f) X| ≤
      α₁ * (|f X| * ‖CoordinateGradient f X‖) + α₂ * f X ^ 2 := by
    intro X
    calc ∑ κ ∈ cellBox d j, |hQ d u j κ f X * commonDeriv (v κ) (hQ d u j κ f) X|
        ≤ ∑ κ ∈ cellBox d j, pQ d u j X κ *
            (α₁ * (|f X| * ‖CoordinateGradient f X‖) + α₂ * f X ^ 2) :=
          sum_le_sum fun κ _ => point_test hu hN hCsh hK hsh (hv κ) hf X
      _ = α₁ * (|f X| * ‖CoordinateGradient f X‖) + α₂ * f X ^ 2 := by
          rw [← sum_mul, sum_pQ, one_mul]
  calc ∑ κ ∈ cellBox d j, |∫ X, hQ d u j κ f X * commonDeriv (v κ) (hQ d u j κ f) X ∂P|
      ≤ ∑ κ ∈ cellBox d j, ∫ X, |hQ d u j κ f X * commonDeriv (v κ) (hQ d u j κ f) X| ∂P :=
        sum_le_sum fun κ _ => abs_integral_le_integral_abs
    _ = ∫ X, ∑ κ ∈ cellBox d j, |hQ d u j κ f X * commonDeriv (v κ) (hQ d u j κ f) X| ∂P :=
        (integral_finsetSum _ fun κ _ => (hint κ).abs).symm
    _ ≤ ∫ X, (α₁ * (|f X| * ‖CoordinateGradient f X‖) + α₂ * f X ^ 2) ∂P :=
        integral_mono (integrable_finsetSum _ fun κ _ => (hint κ).abs) iDom hpt
    _ = α₁ * ∫ X, |f X| * ‖CoordinateGradient f X‖ ∂P + α₂ * ∫ X, f X ^ 2 ∂P := by
        rw [integral_add (iFG.const_mul α₁) (iF2.const_mul α₂), integral_const_mul,
          integral_const_mul]
    _ ≤ α₁ * (√(∫ X, f X ^ 2 ∂P) * √(energy f P)) + α₂ * ∫ X, f X ^ 2 ∂P := by
        gcongr
        exact integral_abs_mul_grad_le hf

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
