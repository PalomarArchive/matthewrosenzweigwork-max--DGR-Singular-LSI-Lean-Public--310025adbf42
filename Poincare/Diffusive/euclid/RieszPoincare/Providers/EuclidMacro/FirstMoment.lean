import RieszPoincare.Providers.EuclidMacro.Statement
import RieszPoincare.Providers.EuclidMacro.WellBounds
import RieszPoincare.Providers.WholeTail.WeightedForceProof
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# `pr:macroeu#first-moment-bound` and the Markov part of `pr:macroeu#tightness`

Source L2541–L2562.

* `mean_le_softmaxMean`: `N^{-1}∑ Rᵢ ≤ ∑ pᵢ Rᵢ` (L2543–L2552; Chebyshev's sum inequality,
  which is exactly the expansion `∑_{i,j}(Rᵢ−Rⱼ)(e^{aRᵢ}−e^{aRⱼ}) ≥ 0` of the source).
* `firstMoment_bound`: `E_{f²P}[∫⟨x⟩ dμ_N] ≤ C(E f² + 𝓔(f))` with `C` depending only on
  `d,s,b,B,λ,Λ,C₀` (L2553–L2557), from `prop:whole-tail` (`wholeTailCore`, conditional on its
  audit) and the smooth `eq:wellbounds` (`smoothWell_of_wellAssumptions`).
* `empiricalBracket_tail`: Markov's inequality `ν_N(∫⟨x⟩dμ_N > M) ≤ C(E f² + 𝓔(f))/M`
  (L2558–L2561).  The weak-compactness half of `#tightness` (Prokhorov) is not formalised here.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidMacro

open RieszPoincare.WholeTail

variable {d : ℕ}

/-- The rearrangement inequality of L2543–L2552: `N^{-1}∑ᵢ Rᵢ ≤ ∑ᵢ pᵢ Rᵢ` for `a ≥ 0`. -/
lemma mean_le_softmaxMean {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a) (R : Fin N → ℝ) :
    (N : ℝ)⁻¹ * ∑ i, R i ≤ softmaxMean a R := by
  have hmono : Monovary R (fun i => Real.exp (a * R i)) := by
    intro i j h
    have h' := Real.exp_lt_exp.1 h
    by_contra hc
    push Not at hc
    have : a * R j ≤ a * R i := mul_le_mul_of_nonneg_left hc.le ha
    linarith
  have hc := hmono.sum_mul_sum_le_card_mul_sum
  simp only [Fintype.card_fin] at hc
  have hW := softmaxNorm_pos hN a R
  unfold softmaxMean softmaxWeight
  have e : ∑ i, Real.exp (a * R i) / softmaxNorm a R * R i
      = (∑ i, R i * Real.exp (a * R i)) / softmaxNorm a R := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [e, le_div_iff₀ hW]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_assoc, inv_mul_le_iff₀ hNpos]
  unfold softmaxNorm
  linarith

lemma empiricalPairing_bracket_eq {N : ℕ} (X : ParticleConfig d N) :
    empiricalPairing X bracket = (N : ℝ)⁻¹ * ∑ i, radii X i := rfl

lemma continuous_empiricalPairing_bracket {N : ℕ} :
    Continuous fun X : ParticleConfig d N => empiricalPairing X bracket := by
  simp_rw [empiricalPairing_bracket_eq]
  exact continuous_const.mul
    (continuous_finsetSum _ fun i _ => (contDiff_radius i).continuous)

/-- **`pr:macroeu#first-moment-bound`** (L2553–L2557), for one particle number:
`E_{P}[f² ∫⟨x⟩dμ_N] ≤ C (E_P f² + 𝓔_P(f))` with `C` depending only on `d,s,b,B,λ,Λ,C₀`. -/
theorem firstMoment_bound (d : ℕ) (s b B lam Lam C₀ : ℝ) (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s)
    (hsd : s < d) (hb : 0 < b) (hB : 0 ≤ B) (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, ContDiff ℝ ∞ V →
      (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) →
      (∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) → V 0 = 0 →
      ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫⁻ X, ENNReal.ofReal (f X ^ 2 * empiricalPairing X bracket) ∂(macroLaw d N s b β V)
        ≤ ENNReal.ofReal (C * (∫ X, f X ^ 2 ∂(macroLaw d N s b β V)
            + PhysicalEnergy (macroLaw d N s b β V) f)) := by
  obtain ⟨a, C, ha, hcore⟩ :=
    wholeTailCore d s b B lam (lam + C₀) (max Lam (wellGradConst lam Lam C₀))
      ⟨hd, hs, hsd, hb, hB, hlam⟩
  refine ⟨C, fun N hN β hβ0 hβB V hV hH hrad h0 f hf hfc => ?_⟩
  obtain ⟨h1, -, -⟩ := hcore N hN β hβ0 hβB V
    (smoothWell_of_wellAssumptions hV hlam hLam hC₀ hH hrad h0) f hf hfc
  refine le_trans (lintegral_mono fun X => ?_) h1
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [empiricalPairing_bracket_eq]
  exact mean_le_softmaxMean (by omega) ha.le _

/-- Markov's inequality for a weight given as a lower integral bound. -/
lemma withDensity_sq_tail_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hM : 0 < M) {c : ℝ≥0∞}
    (hle : ∫⁻ X, ENNReal.ofReal (f X ^ 2 * g X) ∂P ≤ c) :
    (P.withDensity (fun X => ENNReal.ofReal (f X ^ 2))) {X | M < g X}
      ≤ c / ENNReal.ofReal M := by
  have hfm : Measurable fun X => ENNReal.ofReal (f X ^ 2) := (hf.pow_const 2).ennreal_ofReal
  have hgm : Measurable fun X => ENNReal.ofReal (g X) := hg.ennreal_ofReal
  have hmk := mul_meas_ge_le_lintegral₀
    (μ := P.withDensity (fun X => ENNReal.ofReal (f X ^ 2))) hgm.aemeasurable (ENNReal.ofReal M)
  have hsub : {X | M < g X} ⊆ {X | ENNReal.ofReal M ≤ ENNReal.ofReal (g X)} := by
    intro X hX
    exact ENNReal.ofReal_le_ofReal (le_of_lt hX)
  have hint : ∫⁻ X, ENNReal.ofReal (g X) ∂(P.withDensity (fun X => ENNReal.ofReal (f X ^ 2)))
      = ∫⁻ X, ENNReal.ofReal (f X ^ 2 * g X) ∂P := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hfm.aemeasurable hgm.aemeasurable]
    refine lintegral_congr fun X => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hM)) (Or.inl ENNReal.ofReal_ne_top)]
  calc (P.withDensity (fun X => ENNReal.ofReal (f X ^ 2))) {X | M < g X} * ENNReal.ofReal M
      ≤ (P.withDensity (fun X => ENNReal.ofReal (f X ^ 2)))
          {X | ENNReal.ofReal M ≤ ENNReal.ofReal (g X)} * ENNReal.ofReal M := by
        gcongr
    _ ≤ ∫⁻ X, ENNReal.ofReal (g X) ∂(P.withDensity (fun X => ENNReal.ofReal (f X ^ 2))) := by
        rw [mul_comm]; exact hmk
    _ = _ := hint
    _ ≤ c := hle

/-- **Markov part of `pr:macroeu#tightness`** (L2558–L2561): under `ν_N = f_N² P_N`,
`ν_N(∫⟨x⟩dμ_N > M) ≤ C(E f² + 𝓔(f))/M`, with `C` depending only on `d,s,b,B,λ,Λ,C₀`. -/
theorem empiricalBracket_tail (d : ℕ) (s b B lam Lam C₀ : ℝ) (hd : 2 ≤ d)
    (hs : (d : ℝ) - 2 < s) (hsd : s < d) (hb : 0 < b) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, ContDiff ℝ ∞ V →
      (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) →
      (∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) → V 0 = 0 →
      ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ M : ℝ, 0 < M →
      ((macroLaw d N s b β V).withDensity (fun X => ENNReal.ofReal (f X ^ 2)))
          {X | M < empiricalPairing X bracket}
        ≤ ENNReal.ofReal (C * (∫ X, f X ^ 2 ∂(macroLaw d N s b β V)
            + PhysicalEnergy (macroLaw d N s b β V) f)) / ENNReal.ofReal M := by
  obtain ⟨C, hC⟩ := firstMoment_bound d s b B lam Lam C₀ hd hs hsd hb hB hlam hLam hC₀
  refine ⟨C, fun N hN β hβ0 hβB V hV hH hrad h0 f hf hfc M hM => ?_⟩
  exact withDensity_sq_tail_le hf.continuous.measurable
    continuous_empiricalPairing_bracket.measurable hM
    (hC N hN β hβ0 hβB V hV hH hrad h0 f hf hfc)

end RieszPoincare.EuclidMacro
