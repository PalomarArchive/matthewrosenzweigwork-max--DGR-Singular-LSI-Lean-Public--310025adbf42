module

public import Mathlib
public import UniformLSI.Lib.HighRow.Assemble

/-!
# The high-row bound at fixed parameters

Summing the internal form over the product weights at level `δ > 0` and letting `δ → 0`:
`∫ f² ∑ᵢ 1{tᵢ > H}(1 + tᵢ) ≤ 16 C ∫ ‖∇f‖² + 4 C ∫ f² ∑ᵢ ‖∇pᵢ‖²/(pᵢ(1-pᵢ)) + 8 C β ∫ f² ∑ᵢ pᵢ`.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.HighRow

open UniformLSI UniformLSI.Lib.Seeds UniformLSI.Lib.GroundState

noncomputable section

variable {d N : ℕ}

/-- **Fixed `δ > 0`.** -/
theorem core_delta {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hP : P ≪ configHaar d N)
    {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGs : ∀ x, G (-x) = G x)
    {MG : ℝ} (hGb : ∀ x, G x ≤ MG) {D : ℝ} (hD0 : 0 ≤ D) (hD : Doubling G D)
    {lam β Ci : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hCi : 0 ≤ Ci) (k : ℕ)
    (hInt : ∀ (S : Finset (Fin N)) (v : Config d N → ℝ) (hv : IsSmoothTest v),
      ∫ X, (lam * ∑ i ∈ S, ∑ j ∈ S with i < j, G (X i - X j)) * v X ^ 2 ∂P ≤
        Ci * ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient v hv X (i, c) ^ 2 ∂P +
          Ci * β * S.card * ∫ X, v X ^ 2 ∂P)
    {p : Fin N → Config d N → ℝ} (hpm : ∀ i, Measurable (p i))
    (h01 : ∀ i X, 0 ≤ p i X ∧ p i X ≤ 1)
    (hpl : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (p i ∘ coverProj))
    {T H : ℝ} (hT : 1 ≤ T) (hH : (4 * D + 5) * T ≤ H)
    (hone : ∀ i X, 2 * T ≤ rowTail G lam k univ X i → p i X = 1)
    {f : Config d N → ℝ} (hf : IsSmoothTest f)
    (hFish : Integrable (fun X => f X ^ 2 * fishD p X) P) {δ : ℝ} (hδ : 0 < δ) :
    ∫ X, f X ^ 2 * highW G lam k H X ∂P ≤
      8 * (Ci * (2 * (1 + 2 ^ N * δ) * ∫ X, ‖covGrad f X‖ ^ 2 ∂P +
          1 / 2 * ∫ X, f X ^ 2 * fishD p X ∂P) +
        Ci * β * (∫ X, f X ^ 2 * ∑ i, p i X ∂P + δ * N * 2 ^ N * ∫ X, f X ^ 2 ∂P)) := by
  classical
  obtain ⟨Mf, hMf⟩ := exists_bound_of_isSmoothTest hf
  obtain ⟨Kf, hKf⟩ := SelSeeds.lipschitz_of_isSmoothTest hf
  have hgf : ∀ X, ‖covGrad f X‖ ≤ Kf := fun X => norm_gradient_le_of_lipschitz hKf _
  have hfm : Measurable f := measurable_of_isSmoothTest hf
  have hgfm : Measurable fun X => ‖covGrad f X‖ ^ 2 :=
    (continuous_norm.measurable.comp (SelSeeds.measurable_covGrad f)).pow_const 2
  have hpwm : ∀ ω, Measurable (pw p ω) := fun ω => measurable_pw hpm ω
  have htwm : ∀ ω, Measurable (tw p ω δ f) := fun ω =>
    hfm.mul (Real.continuous_sqrt.measurable.comp ((hpwm ω).add_const δ))
  have htw : ∀ ω X, tw p ω δ f X ^ 2 = f X ^ 2 * (pw p ω X + δ) := fun ω X => by
    unfold tw
    rw [mul_pow, Real.sq_sqrt (by linarith [pw_nonneg (fun i => h01 i X) ω])]
  have hf2 : ∀ X, f X ^ 2 ≤ Mf ^ 2 := fun X => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf X) 2
  have htwb : ∀ ω X, tw p ω δ f X ^ 2 ≤ Mf ^ 2 * (1 + δ) := fun ω X => by
    rw [htw]
    have h1 := pw_le_one (fun i => h01 i X) ω
    have h2 := pw_nonneg (fun i => h01 i X) ω
    exact mul_le_mul (hf2 X) (by linarith) (by linarith) (sq_nonneg _)
  -- the good set
  have hgood : ∀ᵐ X ∂P, ∀ i, DifferentiableAt ℝ (p i ∘ coverProj) (coverRep X) := by
    have h : ∀ᵐ y ∂(volume : Measure (Cover d N)),
        ∀ i, DifferentiableAt ℝ (p i ∘ coverProj) y := by
      rw [ae_all_iff]
      intro i
      obtain ⟨K, hK⟩ := hpl i
      exact hK.ae_differentiableAt
    exact ae_coverRep hP h
  -- integrability
  set R1 : (Fin N → Bool) → Config d N → ℝ := fun ω X =>
    ∑ i ∈ incl ω, ∑ c : Fin d, covGrad (tw p ω δ f) X (i, c) ^ 2 with hR1
  have hR10 : ∀ ω X, 0 ≤ R1 ω X := fun ω X =>
    sum_nonneg fun i _ => sum_nonneg fun c _ => sq_nonneg _
  have hR1m : ∀ ω, Measurable (R1 ω) := fun ω =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
      ((PiLp.continuous_apply 2 _ (i, c)).measurable.comp
        (SelSeeds.measurable_covGrad _)).pow_const 2
  set Bnd : Config d N → ℝ := fun X =>
    2 * (1 + 2 ^ N * δ) * ‖covGrad f X‖ ^ 2 + 1 / 2 * (f X ^ 2 * fishD p X) with hBnd
  have iE : Integrable (fun X => ‖covGrad f X‖ ^ 2) P :=
    Integrable.of_bound hgfm.aestronglyMeasurable ((Kf : ℝ) ^ 2)
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgf X) 2)
  have iBnd : Integrable Bnd P := (iE.const_mul _).add (hFish.const_mul _)
  have iR1 : ∀ ω, Integrable (R1 ω) P := fun ω =>
    Integrable.mono' iBnd (hR1m ω).aestronglyMeasurable (by
      filter_upwards [hgood] with X hX
      rw [Real.norm_eq_abs, abs_of_nonneg (hR10 ω X)]
      exact (single_le_sum (f := fun ω => R1 ω X) (fun ω' _ => hR10 ω' X) (mem_univ ω)).trans
        (sum_grad_le f hf h01 hδ X hX))
  have iR2 : ∀ ω, Integrable (fun X => tw p ω δ f X ^ 2) P := fun ω =>
    Integrable.of_bound ((htwm ω).pow_const 2).aestronglyMeasurable (Mf ^ 2 * (1 + δ))
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact htwb ω X)
  have iL : ∀ ω, Integrable (fun X => pairPot G lam (incl ω) X * tw p ω δ f X ^ 2) P := fun ω =>
    Integrable.of_bound (((measurable_pairPot hGm lam _).mul
      ((htwm ω).pow_const 2)).aestronglyMeasurable)
      ((lam * ∑ i ∈ incl ω, ∑ j ∈ incl ω with i < j, MG) * (Mf ^ 2 * (1 + δ)))
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pairPot_nonneg hG0 hlam _ X)
          (sq_nonneg _))]
        exact mul_le_mul (pairPot_le hGb hlam _ X) (htwb ω X) (sq_nonneg _)
          ((pairPot_nonneg hG0 hlam _ X).trans (pairPot_le hGb hlam _ X)))
  have iM : Integrable (fun X => f X ^ 2 * ∑ i, p i X) P :=
    Integrable.of_bound ((hfm.pow_const 2).mul
      (Finset.measurable_sum _ fun i _ => hpm i)).aestronglyMeasurable (Mf ^ 2 * N)
      (Eventually.of_forall fun X => by
        have h1 : 0 ≤ ∑ i, p i X := sum_nonneg fun i _ => (h01 i X).1
        have h2 : ∑ i, p i X ≤ N := by
          calc ∑ i, p i X ≤ ∑ _i : Fin N, (1 : ℝ) := sum_le_sum fun i _ => (h01 i X).2
            _ = N := by simp
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h1)]
        exact mul_le_mul (hf2 X) h2 h1 (sq_nonneg _))
  have iM2 : Integrable (fun X => f X ^ 2) P :=
    Integrable.of_bound (hfm.pow_const 2).aestronglyMeasurable (Mf ^ 2)
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hf2 X)
  -- the internal form at each `ω`
  have hkey : ∀ ω : Fin N → Bool,
      ∫ X, pairPot G lam (incl ω) X * tw p ω δ f X ^ 2 ∂P ≤
        Ci * ∫ X, R1 ω X ∂P + Ci * β * (incl ω).card * ∫ X, tw p ω δ f X ^ 2 ∂P := by
    intro ω
    obtain ⟨K, hK⟩ := lipschitz_tw hf hpl h01 ω hδ
    have hpb : ∀ X, |pairPot G lam (incl ω) X| ≤
        lam * ∑ i ∈ incl ω, ∑ j ∈ incl ω with i < j, MG := fun X => by
      rw [abs_of_nonneg (pairPot_nonneg hG0 hlam _ X)]; exact pairPot_le hGb hlam _ X
    exact extend_lipschitz hP (measurable_pairPot hGm lam _) hpb (incl ω) Ci
      (Ci * β * (incl ω).card) (fun v hv => hInt (incl ω) v hv) hK
  -- summing over `ω`
  have hsum : ∑ ω : Fin N → Bool, ∫ X, pairPot G lam (incl ω) X * tw p ω δ f X ^ 2 ∂P ≤
      Ci * ∫ X, Bnd X ∂P +
        Ci * β * ∫ X, (f X ^ 2 * ∑ i, p i X + δ * N * 2 ^ N * f X ^ 2) ∂P := by
    refine (sum_le_sum fun ω _ => hkey ω).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← integral_finsetSum _ fun ω _ => iR1 ω]
    have e2 : ∑ ω : Fin N → Bool, Ci * β * ((incl ω).card : ℝ) * ∫ X, tw p ω δ f X ^ 2 ∂P =
        Ci * β * ∫ X, ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) * tw p ω δ f X ^ 2 ∂P := by
      rw [integral_finsetSum _ fun ω _ => (iR2 ω).const_mul _, mul_sum]
      refine sum_congr rfl fun ω _ => ?_
      rw [integral_const_mul]; ring
    rw [e2]
    have hi1 : Integrable (fun X => ∑ ω : Fin N → Bool, R1 ω X) P :=
      integrable_finsetSum _ fun ω _ => iR1 ω
    have hi2 : Integrable (fun X => ∑ ω : Fin N → Bool,
        ((incl ω).card : ℝ) * tw p ω δ f X ^ 2) P :=
      integrable_finsetSum _ fun ω _ => (iR2 ω).const_mul _
    have hi3 : Integrable (fun X => f X ^ 2 * ∑ i, p i X + δ * N * 2 ^ N * f X ^ 2) P :=
      iM.add (iM2.const_mul _)
    have h1 : ∫ X, ∑ ω : Fin N → Bool, R1 ω X ∂P ≤ ∫ X, Bnd X ∂P :=
      integral_mono_ae hi1 iBnd (by
        filter_upwards [hgood] with X hX
        exact sum_grad_le f hf h01 hδ X hX)
    have h2 : ∫ X, ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) * tw p ω δ f X ^ 2 ∂P ≤
        ∫ X, (f X ^ 2 * ∑ i, p i X + δ * N * 2 ^ N * f X ^ 2) ∂P :=
      integral_mono hi2 hi3 fun X => sum_mass_le f h01 hδ X
    have hCb : 0 ≤ Ci * β := mul_nonneg hCi hβ
    have := mul_le_mul_of_nonneg_left h1 hCi
    have := mul_le_mul_of_nonneg_left h2 hCb
    linarith
  -- the left side
  have hleft : ∫ X, f X ^ 2 * highW G lam k H X ∂P ≤
      8 * ∑ ω : Fin N → Bool, ∫ X, pairPot G lam (incl ω) X * tw p ω δ f X ^ 2 ∂P := by
    rw [← integral_finsetSum _ fun ω _ => iL ω, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun X =>
      mul_nonneg (sq_nonneg _) (highW_nonneg hG0 hlam k H X))
      ((integrable_finsetSum _ fun ω _ => iL ω).const_mul _) (Eventually.of_forall fun X => ?_)
    have h1 := highW_le_sum hG0 hGs hD0 hD hlam k h01 hT hH hone X
    calc f X ^ 2 * highW G lam k H X
        ≤ f X ^ 2 * (8 * ∑ ω : Fin N → Bool, pairPot G lam (incl ω) X * pw p ω X) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 8 * ∑ ω : Fin N → Bool, pairPot G lam (incl ω) X * (f X ^ 2 * pw p ω X) := by
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          ring
      _ ≤ 8 * ∑ ω : Fin N → Bool, pairPot G lam (incl ω) X * tw p ω δ f X ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => ?_) (by norm_num)
          rw [htw]
          refine mul_le_mul_of_nonneg_left ?_ (pairPot_nonneg hG0 hlam _ X)
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hB : ∫ X, Bnd X ∂P = 2 * (1 + 2 ^ N * δ) * ∫ X, ‖covGrad f X‖ ^ 2 ∂P +
      1 / 2 * ∫ X, f X ^ 2 * fishD p X ∂P := by
    rw [hBnd, integral_add (iE.const_mul _) (hFish.const_mul _), integral_const_mul,
      integral_const_mul]
  have hM : ∫ X, (f X ^ 2 * ∑ i, p i X + δ * N * 2 ^ N * f X ^ 2) ∂P =
      ∫ X, f X ^ 2 * ∑ i, p i X ∂P + δ * N * 2 ^ N * ∫ X, f X ^ 2 ∂P := by
    rw [integral_add iM (iM2.const_mul _), integral_const_mul]
  rw [hB, hM] at hsum
  linarith

/-- **Fixed parameters, `δ → 0`.** -/
theorem high_row_fixed {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hP : P ≪ configHaar d N)
    {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGs : ∀ x, G (-x) = G x)
    {MG : ℝ} (hGb : ∀ x, G x ≤ MG) {D : ℝ} (hD0 : 0 ≤ D) (hD : Doubling G D)
    {lam β Ci : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hCi : 0 ≤ Ci) (k : ℕ)
    (hInt : ∀ (S : Finset (Fin N)) (v : Config d N → ℝ) (hv : IsSmoothTest v),
      ∫ X, (lam * ∑ i ∈ S, ∑ j ∈ S with i < j, G (X i - X j)) * v X ^ 2 ∂P ≤
        Ci * ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient v hv X (i, c) ^ 2 ∂P +
          Ci * β * S.card * ∫ X, v X ^ 2 ∂P)
    {p : Fin N → Config d N → ℝ} (hpm : ∀ i, Measurable (p i))
    (h01 : ∀ i X, 0 ≤ p i X ∧ p i X ≤ 1)
    (hpl : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (p i ∘ coverProj))
    {T H : ℝ} (hT : 1 ≤ T) (hH : (4 * D + 5) * T ≤ H)
    (hone : ∀ i X, 2 * T ≤ rowTail G lam k univ X i → p i X = 1)
    {f : Config d N → ℝ} (hf : IsSmoothTest f)
    (hFish : Integrable (fun X => f X ^ 2 * fishD p X) P) :
    ∫ X, f X ^ 2 * highW G lam k H X ∂P ≤
      16 * Ci * ∫ X, ‖covGrad f X‖ ^ 2 ∂P + 4 * Ci * ∫ X, f X ^ 2 * fishD p X ∂P +
        8 * Ci * β * ∫ X, f X ^ 2 * ∑ i, p i X ∂P := by
  set E := ∫ X, ‖covGrad f X‖ ^ 2 ∂P
  set M2 := ∫ X, f X ^ 2 ∂P
  have hE : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  have hM2 : 0 ≤ M2 := integral_nonneg fun X => sq_nonneg _
  set K0 := 16 * Ci * 2 ^ N * E + 8 * Ci * β * N * 2 ^ N * M2 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (K0 + 1) := by positivity
  have h := core_delta hP hGm hG0 hGs hGb hD0 hD hlam hβ hCi k hInt hpm h01 hpl hT hH hone hf
    hFish hδ
  have hδK : ε / (K0 + 1) * K0 ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e : 8 * (Ci * (2 * (1 + 2 ^ N * (ε / (K0 + 1))) * E +
        1 / 2 * ∫ X, f X ^ 2 * fishD p X ∂P) +
      Ci * β * (∫ X, f X ^ 2 * ∑ i, p i X ∂P + ε / (K0 + 1) * N * 2 ^ N * M2)) =
      16 * Ci * E + 4 * Ci * ∫ X, f X ^ 2 * fishD p X ∂P +
        8 * Ci * β * ∫ X, f X ^ 2 * ∑ i, p i X ∂P + ε / (K0 + 1) * K0 := by
    rw [hK0]; ring
  linarith

end

end UniformLSI.Lib.HighRow
