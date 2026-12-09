module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Main
public import UniformLSI.Lib.SelSeeds.Lipschitz
public import UniformLSI.Lib.Seeds.Profile
public import UniformLSI.Lib.Replace.Main
public import UniformLSI.Lib.HighRow.Limit

/-!
# `prop:unified-high-row`

Conditional on the internal form `eq:main-internal-form` (premise `hInt`, for every label set
`S` and every smooth test), the high-row weight `∑ᵢ 1{tᵢ > H}(1 + tᵢ)` of the deleted rows
`tᵢ = t_i^{(k)}` is bounded by `C 𝓔_P(f) + C e^{-cT} P(M₀ f²)` at the positive Coulomb core,
uniformly in `N`, `β ≤ B`, `0 < ε ≤ R²` and the references `q`, for `D₀T₀ ≤ T` and `D₁T ≤ H`.

The proof includes vertex `i` independently with the seed probability `pᵢ` of `lem:sel-seeds`
(cap `L = 2T`), applies the internal form to `f √(π_I + δ)` (`Limit`), and closes with the seed
mass and Fisher bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.HighRow

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds

noncomputable section

/-- **`prop:unified-high-row`**, conditional on `eq:main-internal-form`. -/
theorem unified_high_row_of_internal (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ)
    (hp : 1 < p) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B qlo qhi : ℝ) (hqlo : 0 < qlo)
    (k : ℕ) (hk : 1 ≤ k)
    (hInt : ∃ Ci : ℝ, ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε →
      (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (S : Finset (Fin N)) (v : Config d N → ℝ) (hv : IsSmoothTest v),
        ∫ X, (β / N * ∑ i ∈ S, ∑ j ∈ S with i < j,
              shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j)) * v X ^ 2
            ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ≤
          Ci * ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient v hv X (i, c) ^ 2
              ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
            Ci * β * S.card * ∫ X, v X ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q) :
    ∃ D₀ D₁ C c : ℝ, 0 < D₀ ∧ 0 < D₁ ∧ 0 ≤ C ∧ 0 < c ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ T T₀ H : ℝ, 1 ≤ T → 0 ≤ T₀ → D₀ * T₀ ≤ T → D₁ * T ≤ H →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        ∫ X, f X ^ 2 * ∑ i,
            (if H < rowTail (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k Finset.univ X i
              then 1 + rowTail (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k Finset.univ X i
              else 0)
            ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
              ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
            C * Real.exp (-(c * T)) *
              ∫ X, (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ) * f X ^ 2
                ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q := by
  obtain ⟨Ci, hCi⟩ := hInt
  obtain ⟨θ, Cθ, -, hθ⟩ := SelSeeds.exists_isSelCutoff
  obtain ⟨D, hD0, hDd⟩ := hs_doubling d hd a ha p hp hR hR1
  obtain ⟨Cs, hCs0, hCs⟩ :=
    SelSeeds.sel_seeds d hd a ha p hp hR hR1 B qlo qhi hqlo k hk θ Cθ hθ D hD0 hDd
  obtain ⟨Ci', hCi'def⟩ : ∃ x : ℝ, x = max Ci 0 := ⟨_, rfl⟩
  have hCi'0 : 0 ≤ Ci' := hCi'def ▸ le_max_right _ _
  have hCiCi' : Ci ≤ Ci' := hCi'def ▸ le_max_left _ _
  obtain ⟨B', hB'def⟩ : ∃ x : ℝ, x = max B 0 := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := hB'def ▸ le_max_right _ _
  have hBB' : B ≤ B' := hB'def ▸ le_max_left _ _
  obtain ⟨K1, hK1⟩ : ∃ x : ℝ, x = 16 * Ci' + 4 * Ci' * Cs + 8 * Ci' * B' * Cs := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ x : ℝ, x = 8 * Ci' * Cs * B' + 16 * Ci' * B' * B' * Cs := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  refine ⟨2 * D + 1, 4 * D + 5, K1 + K2, 1 / 2, by positivity, by positivity, by positivity,
    by norm_num, ?_⟩
  intro N β hβ0 hβB ε hε hεR q hqm hqb hq1 T T₀ H hT hT₀ hDT₀ hDH f hf
  have hE0 : 0 ≤ ∫ X, ‖labeledGradient f hf X‖ ^ 2
      ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q :=
    integral_nonneg fun _ => sq_nonneg _
  have hM0 : 0 ≤ ∫ X, (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ) *
      f X ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q :=
    integral_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hex0 : 0 ≤ Real.exp (-(1 / 2 * T)) := (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, integral_zero]
    have h1 := mul_nonneg (add_nonneg hK10 hK20) hE0
    have h2 := mul_nonneg (mul_nonneg (add_nonneg hK10 hK20) hex0) hM0
    linarith
  have hd2 : 2 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  set G := shortKernel d ((d : ℝ) - 2) a p R ε with hG
  have hreg := shortKernel_regular d ((d : ℝ) - 2) a hd2 hs0 hsd ha p hpR hR ε
  have hGm : Measurable G := hreg.1
  have hG0 : ∀ x, 0 ≤ G x := hreg.2.1
  have hGs : ∀ x, G (-x) = G x := hreg.2.2.1
  have hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0)) :=
    SelSeeds.isSmoothTest_shortKernel (a := a) (by omega) hsd hpR hR hε'
  obtain ⟨MG, hMG⟩ := GroundState.exists_bound_of_isSmoothTest hG1
  have hGb : ∀ x, G x ≤ MG := fun x => (le_abs_self _).trans (hMG fun _ => x)
  -- the law
  have hlohi : qlo ≤ qhi := by
    obtain ⟨x, hx⟩ := (hqb ⟨0, hN⟩).exists
    exact hx.1.trans hx.2
  obtain ⟨q3, hq3m, hq3b, hq3ae, hq31⟩ := Replace.clamp_facts hqm hlohi hqb hq1
  have : IsProbabilityMeasure (repLaw G β q) := by
    rw [GlobalPI.repLaw_congr_ae G β hq3ae]
    exact repLaw_isProbability' hGm hG0 hβ0 hq3m
      (fun i z => hqlo.le.trans (hq3b i z).1) (fun i z => (hq3b i z).2) hq31
  have hP : repLaw G β q ≪ configHaar d N := withDensity_absolutelyContinuous _ _
  -- the seeds
  have hlam : 0 ≤ β / N := div_nonneg hβ0 (Nat.cast_nonneg _)
  have hT0 : 0 < T := by linarith
  set sp : Fin N → Config d N → ℝ := fun i X => SelSeeds.seedProb θ G (β / N) (2 * T) T k X i
    with hsp
  have hpm : ∀ i, Measurable (sp i) := fun i =>
    SelSeeds.measurable_seedProb hGm hθ.1.continuous (β / N) (2 * T) hT0 k i
  have h01 : ∀ i X, 0 ≤ sp i X ∧ sp i X ≤ 1 := fun i X =>
    ⟨hθ.nonneg _, hθ.le_one _⟩
  have hpl : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (sp i ∘ coverProj) := fun i =>
    SelSeeds.lipschitz_seedProb d hd a ha p hp hR hR1 hθ β ε hε (2 * T) T hT0 k i
  have hone : ∀ i X, 2 * T ≤ rowTail G (β / N) k Finset.univ X i → sp i X = 1 :=
    fun i X h => SelSeeds.seedProb_eq_one hθ hG0 hlam hT0 le_rfl X i h
  -- the internal form with a nonnegative constant
  have hInt' : ∀ (S : Finset (Fin N)) (v : Config d N → ℝ) (hv : IsSmoothTest v),
      ∫ X, (β / N * ∑ i ∈ S, ∑ j ∈ S with i < j, G (X i - X j)) * v X ^ 2 ∂repLaw G β q ≤
        Ci' * ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient v hv X (i, c) ^ 2 ∂repLaw G β q +
          Ci' * β * S.card * ∫ X, v X ^ 2 ∂repLaw G β q := by
    intro S v hv
    have h := hCi N β hβ0 hβB ε hε hεR q hqm hqb hq1 S v hv
    have a1 := mul_le_mul_of_nonneg_right hCiCi' (integral_nonneg fun X =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ =>
        sq_nonneg (labeledGradient v hv X (i, c)) : (0 : ℝ) ≤
          ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient v hv X (i, c) ^ 2 ∂repLaw G β q)
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCiCi' hβ0) (Nat.cast_nonneg S.card))
      (integral_nonneg fun X => sq_nonneg (v X) : (0 : ℝ) ≤ ∫ X, v X ^ 2 ∂repLaw G β q)
    linarith
  -- the seed bounds
  have hDT : D * T₀ ≤ T / 2 := by
    have e : (2 * D + 1) * T₀ = 2 * (D * T₀) + T₀ := by ring
    linarith
  have hTD : T₀ < T / D := by
    rw [lt_div_iff₀ hD0]; linarith
  have hA : T / 2 ≤ T - D * T₀ := by linarith
  have hA0 : 0 < T - D * T₀ := by linarith
  obtain ⟨hmass, hfish⟩ := hCs N β hβ0 hβB ε hε hεR q hqm hqb hq1 T T₀ (2 * T) hT hT₀ hTD le_rfl
    f hf
  set E := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q with hE
  set M := ∫ X, (bigRows G (β / N) k T₀ X : ℝ) * f X ^ 2 ∂repLaw G β q with hM
  set ex := Real.exp (-(T / 2)) with hex
  set R0 := Cs * E + Cs * β * ex / (T - D * T₀) * M with hR0
  have hR00 : 0 ≤ R0 := by
    have : 0 ≤ Cs * β * ex / (T - D * T₀) * M :=
      mul_nonneg (div_nonneg (by positivity) hA0.le) hM0
    have := mul_nonneg hCs0 hE0
    linarith
  set Ψ : Config d N → ℝ := fun X => f X ^ 2 * fishD sp X with hΨ
  have hfm : Measurable f := measurable_of_isSmoothTest hf
  have hΨm : Measurable Ψ :=
    (hfm.pow_const 2).mul (Finset.measurable_sum _ fun i _ =>
      ((continuous_norm.measurable.comp (SelSeeds.measurable_covGrad _)).pow_const 2).div
        ((hpm i).mul (measurable_const.sub (hpm i))))
  have hΨ0 : ∀ X, 0 ≤ Ψ X := fun X =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
      (mul_nonneg (h01 i X).1 (by linarith [(h01 i X).2])))
  have hfish' : ∫⁻ X, ENNReal.ofReal (Ψ X) ∂repLaw G β q ≤ ENNReal.ofReal R0 := hfish
  have hFishI : Integrable Ψ (repLaw G β q) :=
    ⟨hΨm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hΨ0)).2
      (hfish'.trans_lt ENNReal.ofReal_lt_top)⟩
  have hΦ : ∫ X, Ψ X ∂repLaw G β q ≤ R0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hΨ0) hΨm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hR00 hfish'
  have hmass' : ∫ X, f X ^ 2 * ∑ i, sp i X ∂repLaw G β q ≤ R0 := hmass
  -- the fixed-parameter bound
  have hcore := high_row_fixed hP hGm hG0 hGs hGb hD0.le (hDd ε hε hεR) hlam hβ0 hCi'0 k hInt'
    hpm h01 hpl hT hDH hone hf hFishI
  have hcore' : ∫ X, f X ^ 2 * ∑ i,
      (if H < rowTail G (β / N) k Finset.univ X i
        then 1 + rowTail G (β / N) k Finset.univ X i else 0) ∂repLaw G β q ≤
      16 * Ci' * E + 4 * Ci' * ∫ X, Ψ X ∂repLaw G β q +
        8 * Ci' * β * ∫ X, f X ^ 2 * ∑ i, sp i X ∂repLaw G β q := hcore
  -- constants
  have hQ : ex / (T - D * T₀) ≤ 2 * ex := by
    rw [div_le_iff₀ hA0]
    have hex0' : 0 < ex := Real.exp_pos _
    nlinarith
  set R1 := Cs * E + Cs * B' * (2 * ex) * M with hR1
  have hRR : R0 ≤ R1 := by
    have h1 : Cs * β * ex / (T - D * T₀) ≤ Cs * B' * (2 * ex) := by
      rw [mul_div_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hβB.trans hBB') hCs0) hQ
        (div_nonneg (Real.exp_pos _).le hA0.le) (mul_nonneg hCs0 hB'0)
    have := mul_le_mul_of_nonneg_right h1 hM0
    rw [hR0, hR1]; linarith
  have hMp0 : 0 ≤ ∫ X, f X ^ 2 * ∑ i, sp i X ∂repLaw G β q :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => (h01 i X).1)
  have s1 : 4 * Ci' * ∫ X, Ψ X ∂repLaw G β q ≤ 4 * Ci' * R1 :=
    mul_le_mul_of_nonneg_left (hΦ.trans hRR) (by positivity)
  have s2 : 8 * Ci' * β * ∫ X, f X ^ 2 * ∑ i, sp i X ∂repLaw G β q ≤ 8 * Ci' * B' * R1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hβB.trans hBB') (by positivity))
      (hmass'.trans hRR) hMp0 (by positivity)
  have e1 : 16 * Ci' * E + 4 * Ci' * R1 + 8 * Ci' * B' * R1 = K1 * E + K2 * ex * M := by
    rw [hK1, hK2, hR1]; ring
  have hexc : Real.exp (-(1 / 2 * T)) = ex := by
    rw [hex]; congr 1; ring
  rw [hexc]
  have t1 := mul_nonneg hK20 hE0
  have t2 := mul_nonneg (mul_nonneg hK10 (Real.exp_pos (-(T / 2))).le) hM0
  have e2 : (K1 + K2) * E + (K1 + K2) * ex * M = K1 * E + K2 * ex * M + (K2 * E + K1 * ex * M) := by
    ring
  rw [e2]
  linarith

end

end UniformLSI.Lib.HighRow
