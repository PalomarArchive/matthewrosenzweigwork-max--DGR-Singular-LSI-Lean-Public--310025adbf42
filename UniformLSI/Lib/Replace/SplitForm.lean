module

public import Mathlib
public import UniformLSI.Lib.Replace.Defs
public import UniformLSI.Lib.Replace.Ground
public import UniformLSI.Lib.Regular.Translate
public import UniformLSI.Lib.SelSeeds.KLap
public import UniformLSI.Lib.SelSeeds.Branch
public import UniformLSI.Lib.Seeds.Source

/-!
# The split form bound for point charges

For a smooth kernel `G = G₁ + G₂` and point charges `η`, the potential `V = G * η` satisfies
`∫ V ψ² ≤ Γ A ∫|∇ψ|² + θ ∫ (Γ M - ΔV) ψ² + Γ C₀ ∫ ψ² + ∫ (G₂ * η) ψ²`, `Γ = η(𝕋^d)`, when `G₁`
satisfies (4.1) against `-ΔG + M m`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap
  UniformLSI.Lib.Regular UniformLSI.Lib.Seeds

noncomputable section

variable {d : ℕ}

section PointPot

variable {ι : Type} [Fintype ι]

theorem isSmoothTest_pointPot {G : Torus d → ℝ} (hG : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
    (γ : ι → ℝ≥0) (pin : ι → Torus d) :
    IsSmoothTest (fun Y : Config d 1 => pointPot G γ pin (Y 0)) := by
  show ContDiff ℝ ∞ (fun y => ∑ l, (γ l : ℝ) *
    (fun Y : Config d 1 => G (Y 0 - pin l)) (coverProj y))
  exact ContDiff.sum fun l _ => contDiff_const.mul (SelSeeds.isSmoothTest_translate hG (pin l))

theorem covLap_pointPot {G : Torus d → ℝ} (hG : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
    (γ : ι → ℝ≥0) (pin : ι → Torus d) (X : Config d 1) :
    covLap (fun Y : Config d 1 => pointPot G γ pin (Y 0)) X =
      ∑ l, (γ l : ℝ) * covLap (fun Y : Config d 1 => G (Y 0 - pin l)) X := by
  have h := SelSeeds.covLap_finset_sum Finset.univ
    (f := fun l (Y : Config d 1) => (γ l : ℝ) * G (Y 0 - pin l))
    (fun l _ => by
      show ContDiff ℝ ∞ (fun y => (γ l : ℝ) *
        (fun Y : Config d 1 => G (Y 0 - pin l)) (coverProj y))
      exact contDiff_const.mul (SelSeeds.isSmoothTest_translate hG (pin l))) X
  refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact covLap_const_mul (SelSeeds.isSmoothTest_translate hG (pin l)) _ X

theorem covLap_pointPot_le {G : Torus d → ℝ} (hG : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
    {M : ℝ}
    (hμ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ M * ∫ X, φ X ∂configHaar d 1)
    (γ : ι → ℝ≥0) (pin : ι → Torus d) (X : Config d 1) :
    covLap (fun Y : Config d 1 => pointPot G γ pin (Y 0)) X ≤ (∑ l, (γ l : ℝ)) * M := by
  have hL : LapBound G 0 M 0 := fun φ hφ hφ0 => by
    simp only [zero_mul, sub_zero]; exact hμ φ hφ hφ0
  rw [covLap_pointPot hG, Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (SelSeeds.covLap_translate_le hG le_rfl hL (pin l) X) (NNReal.coe_nonneg _)

theorem pointPot_nonneg {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) (γ : ι → ℝ≥0)
    (pin : ι → Torus d) (x : Torus d) : 0 ≤ pointPot G γ pin x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (NNReal.coe_nonneg _) (hG0 _)

theorem measurable_pointPot {G : Torus d → ℝ} (hGm : Measurable G) (γ : ι → ℝ≥0)
    (pin : ι → Torus d) : Measurable (pointPot G γ pin) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul (hGm.comp (measurable_id.sub_const _))

theorem pointPot_add {G G₁ G₂ : Torus d → ℝ} (h : ∀ x, G x = G₁ x + G₂ x) (γ : ι → ℝ≥0)
    (pin : ι → Torus d) (x : Torus d) :
    pointPot G γ pin x = pointPot G₁ γ pin x + pointPot G₂ γ pin x := by
  unfold pointPot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [h]; ring

theorem integral_pointPot {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) (γ : ι → ℝ≥0)
    (pin : ι → Torus d) :
    ∫ X, pointPot G γ pin (X 0) ∂configHaar d 1 =
      (∑ l, (γ l : ℝ)) * ∫ x, G x ∂torusHaar d := by
  have : (torusHaar d).IsAddRightInvariant := by unfold torusHaar; infer_instance
  rw [integral_config_one (pointPot G γ pin)]
  unfold pointPot
  rw [integral_finsetSum _ fun l _ => (hGi.comp_sub_right (pin l)).const_mul _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => G x) (pin l)]

end PointPot

/-- Bounded measurable translates. -/
theorem bddMeas_translate {G : Torus d → ℝ} (hGm : Measurable G) {C : ℝ} (hC : ∀ x, |G x| ≤ C)
    (t : Torus d) : BddMeas (fun X : Config d 1 => G (X 0 - t)) :=
  ⟨hGm.comp ((measurable_pi_apply (0 : Fin 1) : Measurable fun X : Config d 1 => X 0).sub_const t),
    C, fun _ => hC _⟩

/-- The translated split form bound. -/
theorem splitForm_translate {G₁ G : Torus d → ℝ} {M A θ C₀ : ℝ}
    (hF : SplitSourceForm G₁ G M A θ C₀) {ψ : Config d 1 → ℝ} (hψ : IsSmoothTest ψ)
    (t : Torus d) :
    ∫ X, G₁ (X 0 - t) * ψ X ^ 2 ∂configHaar d 1 ≤
      A * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
      θ * (M * ∫ X, ψ X ^ 2 ∂configHaar d 1 -
        ∫ X, G (X 0 - t) * covLap (fun X => ψ X ^ 2) X ∂configHaar d 1) +
      C₀ * ∫ X, ψ X ^ 2 ∂configHaar d 1 := by
  have h := hF (ψ ∘ shiftC t) (isSmoothTest_shift hψ t)
  rw [integral_translate_mul, integral_translate_mul]
  have e1 : ∫ X, ‖labeledGradient (ψ ∘ shiftC t) (isSmoothTest_shift hψ t) X‖ ^ 2
      ∂configHaar d 1 = ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 := by
    simp_rw [labeledGradient_shift hψ t]
    exact integral_shift (fun X => ‖labeledGradient ψ hψ X‖ ^ 2) t
  have e2 : ∫ X, (ψ ∘ shiftC t) X ^ 2 ∂configHaar d 1 = ∫ X, ψ X ^ 2 ∂configHaar d 1 :=
    integral_shift (fun X => ψ X ^ 2) t
  have e3 : ∀ Y, covLap (fun Y => (ψ ∘ shiftC t) Y ^ 2) Y =
      covLap (fun X => ψ X ^ 2) (shiftC t Y) := fun Y =>
    covLap_shift (fun X => ψ X ^ 2) t Y
  simp_rw [e3] at h
  rw [e1, e2] at h
  exact h

/-- **The split form bound** for the potential of point charges. -/
theorem split_fb {G G₁ G₂ : Torus d → ℝ} (hG : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
    (hG₁m : Measurable G₁) (hG₂m : Measurable G₂) (hG₁0 : ∀ x, 0 ≤ G₁ x)
    (hG₂0 : ∀ x, 0 ≤ G₂ x) (hsum : ∀ x, G x = G₁ x + G₂ x) {M A θ C₀ : ℝ}
    (hF : SplitSourceForm G₁ G M A θ C₀) {ι : Type} [Fintype ι] (γ : ι → ℝ≥0)
    (pin : ι → Torus d) (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ) :
    ∫ X, pointPot G γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 ≤
      (∑ l, (γ l : ℝ)) * A * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
      θ * ∫ X, ((∑ l, (γ l : ℝ)) * M -
        covLap (fun Y : Config d 1 => pointPot G γ pin (Y 0)) X) * ψ X ^ 2 ∂configHaar d 1 +
      (∑ l, (γ l : ℝ)) * C₀ * ∫ X, ψ X ^ 2 ∂configHaar d 1 +
      ∫ X, pointPot G₂ γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 := by
  set Γ := ∑ l, (γ l : ℝ) with hΓ
  set V : Config d 1 → ℝ := fun Y => pointPot G γ pin (Y 0) with hV
  have hVs : IsSmoothTest V := isSmoothTest_pointPot hG γ pin
  have hGm : Measurable G := (measurable_of_isSmoothTest hG).comp
    (measurable_pi_iff.2 fun _ => measurable_id : Measurable fun x : Torus d => fun _ : Fin 1 => x)
  obtain ⟨CG, hCG⟩ := exists_bound_of_isSmoothTest hG
  have hCG' : ∀ x, |G x| ≤ CG := fun x => hCG (fun _ => x)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by rw [hsum]; exact add_nonneg (hG₁0 x) (hG₂0 x)
  have hC1 : ∀ x, |G₁ x| ≤ CG := fun x => by
    rw [abs_of_nonneg (hG₁0 x)]
    have := hsum x; have := hG₂0 x; have := (abs_le.1 (hCG' x)).2; linarith
  have hC2 : ∀ x, |G₂ x| ≤ CG := fun x => by
    rw [abs_of_nonneg (hG₂0 x)]
    have := hsum x; have := hG₁0 x; have := (abs_le.1 (hCG' x)).2; linarith
  have hψ2 := Seeds.isSmoothTest_sq hψ
  have b2 : BddMeas (fun X => ψ X ^ 2) := bddMeas_of_isSmoothTest hψ2
  have bL : BddMeas (covLap (fun X => ψ X ^ 2)) := BddMeas.of_liftCont (liftCont_covLap hψ2)
  set E := ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 with hE
  set Q := ∫ X, ψ X ^ 2 ∂configHaar d 1 with hQ
  -- `∫ V ψ² = ∫ V₁ ψ² + ∫ V₂ ψ²`
  have bV1 : BddMeas (fun X : Config d 1 => pointPot G₁ γ pin (X 0) * ψ X ^ 2) := by
    have : BddMeas (fun X : Config d 1 => pointPot G₁ γ pin (X 0)) := by
      refine ⟨(measurable_pointPot hG₁m γ pin).comp (measurable_pi_apply 0),
        Γ * CG, fun X => ?_⟩
      rw [abs_of_nonneg (pointPot_nonneg hG₁0 γ pin _)]
      unfold pointPot
      rw [hΓ, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hC1 _)) (NNReal.coe_nonneg _)
    exact this.mul b2
  have bV2 : BddMeas (fun X : Config d 1 => pointPot G₂ γ pin (X 0) * ψ X ^ 2) := by
    have : BddMeas (fun X : Config d 1 => pointPot G₂ γ pin (X 0)) := by
      refine ⟨(measurable_pointPot hG₂m γ pin).comp (measurable_pi_apply 0),
        Γ * CG, fun X => ?_⟩
      rw [abs_of_nonneg (pointPot_nonneg hG₂0 γ pin _)]
      unfold pointPot
      rw [hΓ, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hC2 _)) (NNReal.coe_nonneg _)
    exact this.mul b2
  have hsplit : ∫ X, pointPot G γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 =
      ∫ X, pointPot G₁ γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 +
        ∫ X, pointPot G₂ γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 := by
    rw [← integral_add bV1.integrable bV2.integrable]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    rw [pointPot_add hsum]
    ring
  -- the `V₁` part, charge by charge
  have hV1 : ∫ X, pointPot G₁ γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 =
      ∑ l, (γ l : ℝ) * ∫ X, G₁ (X 0 - pin l) * ψ X ^ 2 ∂configHaar d 1 := by
    unfold pointPot
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ =>
      (((bddMeas_translate hG₁m hC1 (pin l)).mul b2).integrable.const_mul (γ l : ℝ)).congr
        (Eventually.of_forall fun X => by simp only; ring)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only; ring
  have hVL : ∫ X, V X * covLap (fun X => ψ X ^ 2) X ∂configHaar d 1 =
      ∑ l, (γ l : ℝ) * ∫ X, G (X 0 - pin l) * covLap (fun X => ψ X ^ 2) X ∂configHaar d 1 := by
    simp only [hV]
    unfold pointPot
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ =>
      (((bddMeas_translate hGm hCG' (pin l)).mul bL).integrable.const_mul (γ l : ℝ)).congr
        (Eventually.of_forall fun X => by simp only; ring)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only; ring
  have hkey : ∫ X, pointPot G₁ γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 ≤
      Γ * A * E + θ * (Γ * M * Q - ∫ X, V X * covLap (fun X => ψ X ^ 2) X ∂configHaar d 1) +
        Γ * C₀ * Q := by
    rw [hV1, hVL]
    calc ∑ l, (γ l : ℝ) * ∫ X, G₁ (X 0 - pin l) * ψ X ^ 2 ∂configHaar d 1
        ≤ ∑ l, ((γ l : ℝ) * (A * E + θ * M * Q + C₀ * Q) - θ * ((γ l : ℝ) *
            ∫ X, G (X 0 - pin l) * covLap (fun X => ψ X ^ 2) X ∂configHaar d 1)) :=
          Finset.sum_le_sum fun l _ =>
            (mul_le_mul_of_nonneg_left (splitForm_translate hF hψ (pin l))
              (NNReal.coe_nonneg (γ l))).trans_eq (by rw [← hE, ← hQ]; ring)
      _ = Γ * (A * E + θ * M * Q + C₀ * Q) - θ * ∑ l, (γ l : ℝ) *
            ∫ X, G (X 0 - pin l) * covLap (fun X => ψ X ^ 2) X ∂configHaar d 1 := by
          rw [Finset.sum_sub_distrib, hΓ, Finset.sum_mul, Finset.mul_sum]
      _ = _ := by ring
  -- the swap `∫ V Δ(ψ²) = ∫ ΔV ψ²`
  have hswap : ∫ X, V X * covLap (fun Y => ψ Y ^ 2) X ∂configHaar d 1 =
      ∫ X, covLap V X * ψ X ^ 2 ∂configHaar d 1 := by
    rw [integral_mul_covLap hVs hψ2]
    have := integral_mul_covLap hψ2 hVs
    rw [show (∫ X, covLap V X * ψ X ^ 2 ∂configHaar d 1) =
      ∫ X, ψ X ^ 2 * covLap V X ∂configHaar d 1 from
        integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _), this]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have bLV : BddMeas (covLap V) := BddMeas.of_liftCont (liftCont_covLap hVs)
  have hsplit2 : ∫ X, (Γ * M - covLap V X) * ψ X ^ 2 ∂configHaar d 1 =
      Γ * M * Q - ∫ X, covLap V X * ψ X ^ 2 ∂configHaar d 1 := by
    have I1 : Integrable (fun X => Γ * M * ψ X ^ 2) (configHaar d 1) :=
      b2.integrable.const_mul _
    have I2 : Integrable (fun X => covLap V X * ψ X ^ 2) (configHaar d 1) :=
      (bLV.mul b2).integrable
    rw [hQ, ← integral_const_mul, ← integral_sub I1 I2]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
  rw [hsplit, hsplit2, ← hswap]
  linarith

end

end UniformLSI.Lib.Replace

end
