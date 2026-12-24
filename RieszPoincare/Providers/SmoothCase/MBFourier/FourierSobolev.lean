module

public import RieszPoincare.Providers.SmoothCase.MBFourier.TorusMollifier

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#fourier-sobolev-bound` (L704–L722)

* `truncSob_le` — for one `μ`: if the mollified `T_R`-energies converge to the `T_R`-energy of
  `μ` (`eq:macrobnd#mollified-energy-convergence`, here for the explicit torus mollifiers
  `molT`), then Parseval for the smooth measures, `(η * μ)^ = η̂ μ̂`, `η̂ → 1`, `eq:fourier`
  (`-T̂_R(ℓ) ≥ c min(|ℓ|², R²) ĝ(ℓ)`, `T̂_R(0) = 0`), `ĝ(ℓ) = a (2π)^{s-d} |ℓ|^{-p}` and Fatou on
  finite partial sums give `c a (2π)^{s-d} ∑_{ℓ≠0} min(|ℓ|², R²)|ℓ|^{-p}|μ̂(ℓ)|² ≤ -∬ T_R dμ dμ`.
* `fourierSobolev_of_parts` — CONDITIONAL HELPER (distinct name): `LimitTREnergyStmt`,
  `MollifiedEnergyConvergenceStmt` and `MacroBnd.AnnStmt` give `FourierSobolevStmt`
  (integration in `Π`, then monotone convergence `R → ∞` on finite partial sums).
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.MBFourier

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "𝕋" d => UnitAddTorus (Fin d)

lemma exists_abs_le_of_continuous {f : (𝕋 d) → ℝ} (hf : Continuous f) : ∃ M, ∀ z, |f z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := 𝕋 d)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun z => (Real.norm_eq_abs _ ▸ hM z (mem_univ _))⟩

lemma measurable_mollify {η : (𝕋 d) → ℝ} (hη : Continuous η) (μ : EmpSpace d) :
    Measurable (mollify η μ) := by
  have hf : StronglyMeasurable (Function.uncurry fun (x y : 𝕋 d) => η (x - y)) :=
    (show Continuous fun p : (𝕋 d) × (𝕋 d) => η (p.1 - p.2) from
      hη.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  exact (hf.integral_prod_right (ν := μ.toMeasure)).measurable

lemma abs_mollify_le {η : (𝕋 d) → ℝ} {M : ℝ} (hM : ∀ z, |η z| ≤ M) (μ : EmpSpace d)
    (x : 𝕋 d) : |mollify η μ x| ≤ M := by
  unfold mollify
  have := norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := fun y => η (x - y))
    (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hM (x - y)))
  simpa using this

lemma integrable_macroAnnT (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (R : ℕ) : Integrable (MacroBnd.annT d s a R) := by
  obtain ⟨C, -, hC⟩ := macroAnnT_abs_le hd hs hsd ha R
  have hd1 : 1 ≤ d := by omega
  have hI := ((integrable_const (1 : ℝ)).add (Ann.integrable_shortLift_rpow hd1 hsd)).const_mul C
  refine hI.mono' (measurable_of_continuousOn_compl (continuousOn_macroAnnT hsd a R)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have := hC z
  rw [torusDist_eq, sub_zero] at this
  simp only [Pi.add_apply]
  exact this

lemma tendsto_mFourierCoeff_molT (ℓ : Fin d → ℤ) :
    Tendsto (fun n => UnitAddTorus.mFourierCoeff (fun z => (molT d (rSeq n) z : ℂ)) ℓ) atTop
      (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_mFourierCoeff_sub_one_le
    (continuous_molT _) (isMollifier_molT (rSeq_pos n)) ℓ) ?_
  have := tendsto_rSeq.const_mul (2 * Real.pi * ‖freqVec ℓ‖)
  simpa using this

/-- `Re ĝ(ℓ) = a (2π)^{s-d} |ℓ|^{-p}` for `ℓ ≠ 0`. -/
lemma gHat_re (hd : 2 ≤ d) {s : ℝ} (hsd : s < (d : ℝ)) (a : ℝ) {ℓ : Fin d → ℤ} (hℓ : ℓ ≠ 0) :
    (UnitAddTorus.mFourierCoeff (fun z => (RieszKernel d s a 0 z : ℂ)) ℓ).re =
      a * (2 * Real.pi) ^ (s - d) * ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)) := by
  have h := Ann.gHat_eq_latPow hd hsd a ℓ
  unfold Ann.gHat at h
  rw [h, Complex.ofReal_re]
  unfold Ann.latPow
  rw [if_neg hℓ]

/-- **The Fourier step for one measure** (L704–L714). -/
theorem truncSob_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {R : ℕ} {c : ℝ} (hc : 0 < c)
    (hA0 : UnitAddTorus.mFourierCoeff (fun z => (MacroBnd.annT d s a R z : ℂ)) 0 = 0)
    (hAF : ∀ ℓ : Fin d → ℤ, ℓ ≠ 0 → c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) *
        (UnitAddTorus.mFourierCoeff (fun z => (RieszKernel d s a 0 z : ℂ)) ℓ).re ≤
          -(UnitAddTorus.mFourierCoeff (fun z => (MacroBnd.annT d s a R z : ℂ)) ℓ).re)
    {μ : EmpSpace d}
    (hconv : Tendsto (fun n => ∫ x, ∫ y, MacroBnd.annT d s a R (x - y) *
        mollify (molT d (rSeq n)) μ x * mollify (molT d (rSeq n)) μ y) atTop
      (𝓝 (∫ x, ∫ y, MacroBnd.annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure))) :
    0 ≤ -(∫ x, ∫ y, MacroBnd.annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure) ∧
    truncSob d s R μ ≤ ENNReal.ofReal
      (-(∫ x, ∫ y, MacroBnd.annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure) /
        (c * (a * (2 * Real.pi) ^ (s - d)))) := by
  set Ψ := ∫ x, ∫ y, MacroBnd.annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure with hΨ
  set T := MacroBnd.annT d s a R with hT
  set w : (Fin d → ℤ) → ℝ :=
    fun ℓ => -(UnitAddTorus.mFourierCoeff (fun z => (T z : ℂ)) ℓ).re with hw_def
  set c₁ := c * (a * (2 * Real.pi) ^ (s - d)) with hc₁_def
  have hc₁ : 0 < c₁ := by positivity
  have hw : ∀ ℓ, 0 ≤ w ℓ := by
    intro ℓ
    by_cases h : ℓ = 0
    · subst h; simp only [hw_def, hA0, Complex.zero_re, neg_zero, le_refl]
    · have := hAF ℓ h
      rw [gHat_re hd hsd a h] at this
      refine le_trans ?_ this
      have : 0 ≤ min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) := le_min (by positivity) (by positivity)
      positivity
  have hTm : Measurable T := measurable_of_continuousOn_compl (continuousOn_macroAnnT hsd a R)
  have hTi : Integrable T := integrable_macroAnnT hd hs hsd ha R
  have hTe : ∀ z, T (-z) = T z := macroAnnT_neg hd hs hsd ha R
  -- Parseval for the mollified measures
  have hS : ∀ n (S : Finset (Fin d → ℤ)), ∑ ℓ ∈ S, w ℓ *
      ‖UnitAddTorus.mFourierCoeff (fun x => (mollify (molT d (rSeq n)) μ x : ℂ)) ℓ‖ ^ 2 ≤
      -(∫ x, ∫ y, T (x - y) * mollify (molT d (rSeq n)) μ x *
        mollify (molT d (rSeq n)) μ y) := by
    intro n S
    obtain ⟨M, hM⟩ := exists_abs_le_of_continuous (continuous_molT (d := d) (rSeq n))
    have hP := (hasSum_pairEnergy hTm hTi hTe (measurable_mollify (continuous_molT _) μ)
      (abs_mollify_le hM μ)).neg
    have hP' : HasSum (fun ℓ => w ℓ *
        ‖UnitAddTorus.mFourierCoeff (fun x => (mollify (molT d (rSeq n)) μ x : ℂ)) ℓ‖ ^ 2)
        (-(∫ x, ∫ y, T (x - y) * mollify (molT d (rSeq n)) μ x *
          mollify (molT d (rSeq n)) μ y)) := by
      exact hP.congr_fun fun ℓ => by simp only [hw_def]; ring
    exact sum_le_hasSum S (fun ℓ _ => mul_nonneg (hw ℓ) (sq_nonneg _)) hP'
  -- coefficient convergence
  have hcoef : ∀ ℓ, Tendsto (fun n =>
      ‖UnitAddTorus.mFourierCoeff (fun x => (mollify (molT d (rSeq n)) μ x : ℂ)) ℓ‖ ^ 2) atTop
      (𝓝 (‖measFourier μ.toMeasure ℓ‖ ^ 2)) := by
    intro ℓ
    have h1 := (tendsto_mFourierCoeff_molT (d := d) ℓ).mul_const (measFourier μ.toMeasure ℓ)
    rw [one_mul] at h1
    refine Tendsto.congr (fun n => ?_) ((h1.norm).pow 2)
    rw [mFourierCoeff_mollify (continuous_molT _)]
  have hfin : ∀ S : Finset (Fin d → ℤ),
      ∑ ℓ ∈ S, w ℓ * ‖measFourier μ.toMeasure ℓ‖ ^ 2 ≤ -Ψ := fun S =>
    le_of_tendsto_of_tendsto' (tendsto_finsetSum S fun ℓ _ => (hcoef ℓ).const_mul (w ℓ))
      hconv.neg (fun n => hS n S)
  refine ⟨by simpa using hfin ∅, ?_⟩
  unfold truncSob
  refine Summable.tsum_le_of_sum_le ENNReal.summable fun S => ?_
  calc ∑ ℓ ∈ S, (if ℓ = 0 then 0 else ENNReal.ofReal (min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) *
          ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)) * ‖measFourier μ.toMeasure ℓ‖ ^ 2))
      ≤ ∑ ℓ ∈ S, ENNReal.ofReal (w ℓ * ‖measFourier μ.toMeasure ℓ‖ ^ 2 / c₁) := by
        refine sum_le_sum fun ℓ _ => ?_
        split_ifs with h
        · exact zero_le
        · refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hc₁]
          have := hAF ℓ h
          rw [gHat_re hd hsd a h] at this
          calc min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)) *
                ‖measFourier μ.toMeasure ℓ‖ ^ 2 * c₁
              = (c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) *
                  (a * (2 * Real.pi) ^ (s - d) * ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)))) *
                ‖measFourier μ.toMeasure ℓ‖ ^ 2 := by rw [hc₁_def]; ring
            _ ≤ w ℓ * ‖measFourier μ.toMeasure ℓ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = ENNReal.ofReal (∑ ℓ ∈ S, w ℓ * ‖measFourier μ.toMeasure ℓ‖ ^ 2 / c₁) :=
        (ENNReal.ofReal_sum_of_nonneg fun ℓ _ =>
          div_nonneg (mul_nonneg (hw ℓ) (sq_nonneg _)) hc₁.le).symm
    _ ≤ ENNReal.ofReal (-Ψ / c₁) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hfin S) hc₁.le

/-! ### Measurability in `μ` -/

lemma continuous_normSq_measFourier (ℓ : Fin d → ℤ) :
    Continuous (fun μ : EmpSpace d => ‖measFourier μ.toMeasure ℓ‖ ^ 2) := by
  set e := UnitAddTorus.mFourier (d := Fin d) (-ℓ)
  have hie : ∀ μ : ProbabilityMeasure (𝕋 d), Integrable (fun x => e x) (μ : Measure (𝕋 d)) :=
    fun μ => e.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set fr : (𝕋 d) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (e x).re, Complex.continuous_re.comp e.continuous⟩
  set fi : (𝕋 d) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (e x).im, Complex.continuous_im.comp e.continuous⟩
  have hr : Continuous (fun μ : EmpSpace d => (measFourier μ.toMeasure ℓ).re) := by
    refine (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fr).congr
      fun μ => ?_
    show ∫ x, _ ∂(μ : Measure (𝕋 d)) = (∫ x, e x ∂(μ : Measure (𝕋 d))).re
    exact integral_re (hie μ)
  have hi : Continuous (fun μ : EmpSpace d => (measFourier μ.toMeasure ℓ).im) := by
    refine (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fi).congr
      fun μ => ?_
    show ∫ x, _ ∂(μ : Measure (𝕋 d)) = (∫ x, e x ∂(μ : Measure (𝕋 d))).im
    exact integral_im (hie μ)
  refine ((hr.pow 2).add (hi.pow 2)).congr fun μ => ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The `ℓ`-th summand of `hSob`. -/
noncomputable def hTerm (d : ℕ) (s : ℝ) (ℓ : Fin d → ℤ) (μ : EmpSpace d) : ℝ≥0∞ :=
  if ℓ = 0 then 0 else
    ENNReal.ofReal (‖freqVec ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖measFourier μ.toMeasure ℓ‖ ^ 2)

lemma measurable_hTerm (s : ℝ) (ℓ : Fin d → ℤ) : Measurable (hTerm d s ℓ) := by
  unfold hTerm
  by_cases h : ℓ = 0
  · simp only [h, if_true]; exact measurable_const
  · simp only [h, if_false]
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (continuous_normSq_measFourier ℓ).measurable)

lemma hSob_eq (s : ℝ) (μ : EmpSpace d) : hSob d s μ = ∑' ℓ, hTerm d s ℓ μ := rfl

lemma measurable_hSob (s : ℝ) : Measurable (hSob d s) := by
  have : hSob d s = fun μ => ∑' ℓ, hTerm d s ℓ μ := funext (hSob_eq s)
  rw [this]
  exact Measurable.ennreal_tsum fun ℓ => measurable_hTerm s ℓ

/-- For `|ℓ| ≤ R` the summands of `hSob` and `truncSob R` agree. -/
lemma hTerm_eq {s : ℝ} (hp : (d : ℝ) - s ≠ 2) {R : ℕ} {ℓ : Fin d → ℤ} (hℓ : ‖freqVec ℓ‖ ≤ R)
    (μ : EmpSpace d) :
    hTerm d s ℓ μ = if ℓ = 0 then 0 else
      ENNReal.ofReal (min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)) *
        ‖measFourier μ.toMeasure ℓ‖ ^ 2) := by
  unfold hTerm
  split_ifs with h
  · rfl
  · congr 2
    rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hℓ 2), sub_eq_add_neg,
      Real.rpow_add' (norm_nonneg _) (by intro h'; apply hp; linarith), Real.rpow_two]

/-- HELPER (distinct name; NOT the source node): `eq:macrobnd#mollified-energy-convergence` for
the explicit torus mollifiers `molT d (rSeq n)` only (the instance used by the Fourier step). -/
def MolTEnergyConvergence : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ μ : EmpSpace d, uEnergy (((d : ℝ) + s) / 2) μ ≠ ⊤ →
      Tendsto (fun n => ∫ x, ∫ y, MacroBnd.annT d s a R (x - y) *
          mollify (molT d (rSeq n)) μ x * mollify (molT d (rSeq n)) μ y) atTop
        (𝓝 (∫ x, ∫ y, MacroBnd.annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure))

/-- The source node implies its explicit-mollifier instance. -/
theorem molT_of_mollified (hM : MollifiedEnergyConvergenceStmt) : MolTEnergyConvergence := by
  intro d hd s a hs hsd ha
  obtain ⟨R₀, h⟩ := hM d hd s a hs hsd ha
  exact ⟨R₀, fun R hR μ hμ => h R hR μ hμ (fun n => molT d (rSeq n)) rSeq
    tendsto_rSeq_nhdsWithin (fun n => isMollifier_molT (rSeq_pos n))⟩

/-- **`eq:macrobnd#fourier-sobolev-bound`** from `limit-TR-energy`, the explicit-mollifier
energy convergence and `lem:ann` (CONDITIONAL HELPER, L704–L722). -/
theorem fourierSobolev_of_molT (hT : LimitTREnergyStmt) (hM : MolTEnergyConvergence)
    (hA : MacroBnd.AnnStmt) : FourierSobolevStmt := by
  intro d hd s a B L κ α hs hsd ha hL
  obtain ⟨CT, RT, hCT⟩ := hT d hd s a B L κ α hs hsd ha hL
  obtain ⟨RM, hRM⟩ := hM d hd s a hs hsd ha
  obtain ⟨RA, c, hc, hRA⟩ := hA d hd s a hs hsd ha
  set c₁ := c * (a * (2 * Real.pi) ^ (s - d)) with hc₁_def
  have hc₁ : 0 < c₁ := by positivity
  set R₀ := max RT (max RM RA) with hR₀
  set C := 2 * max CT 0 / c₁ with hC
  refine ⟨C, R₀, fun N β b b₁ b₂ b₃ c₀ f φ Q βlim hML hβ => ?_⟩
  obtain ⟨CU, hCU⟩ := limitUEnergy d hd s a B L κ α hs hsd ha hL βlim hβ
  obtain ⟨-, -, hfinU, -⟩ := hCU N β b b₁ b₂ b₃ c₀ f φ Q hML
  have htrunc : ∀ R : ℕ, R₀ ≤ R →
      ∫⁻ μ, truncSob d s R μ ∂(Q : Measure (EmpSpace d)) ≤ ENNReal.ofReal (C / βlim) := by
    intro R hR
    have hRT : RT ≤ R := le_trans (le_max_left _ _) hR
    have hRM' : RM ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
    have hRA' : RA ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    obtain ⟨hint, hle⟩ := hCT N β b b₁ b₂ b₃ c₀ f φ Q βlim hML hβ R hRT
    obtain ⟨hA0, -, hAF⟩ := hRA R hRA'
    set Ψ : EmpSpace d → ℝ :=
      fun μ => ∫ x, ∫ y, MacroBnd.annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure with hΨ
    have hpt : ∀ᵐ μ ∂(Q : Measure (EmpSpace d)),
        0 ≤ -Ψ μ ∧ truncSob d s R μ ≤ ENNReal.ofReal (-Ψ μ / c₁) := by
      filter_upwards [hfinU] with μ hμ
      exact truncSob_le hd hs hsd ha hc hA0 hAF (hRM R hRM' μ hμ)
    have hI : ∫ μ, -Ψ μ / c₁ ∂(Q : Measure (EmpSpace d)) ≤ C / βlim := by
      rw [integral_div, integral_neg]
      have h1 : -(∫ μ, Ψ μ ∂(Q : Measure (EmpSpace d))) ≤ 2 * max CT 0 / βlim := by
        rw [le_div_iff₀ hβ]
        have := le_max_left CT 0
        nlinarith
      calc -(∫ μ, Ψ μ ∂(Q : Measure (EmpSpace d))) / c₁ ≤ (2 * max CT 0 / βlim) / c₁ :=
            div_le_div_of_nonneg_right h1 hc₁.le
        _ = C / βlim := by rw [hC]; field_simp
    calc ∫⁻ μ, truncSob d s R μ ∂(Q : Measure (EmpSpace d))
        ≤ ∫⁻ μ, ENNReal.ofReal (-Ψ μ / c₁) ∂(Q : Measure (EmpSpace d)) :=
          lintegral_mono_ae (hpt.mono fun μ h => h.2)
      _ = ENNReal.ofReal (∫ μ, -Ψ μ / c₁ ∂(Q : Measure (EmpSpace d))) :=
          (ofReal_integral_eq_lintegral_ofReal (hint.neg.div_const c₁)
            (hpt.mono fun μ h => div_nonneg h.1 hc₁.le)).symm
      _ ≤ ENNReal.ofReal (C / βlim) := ENNReal.ofReal_le_ofReal hI
  have hp2 : (d : ℝ) - s ≠ 2 := by intro h; linarith
  have hH : ∫⁻ μ, hSob d s μ ∂(Q : Measure (EmpSpace d)) ≤ ENNReal.ofReal (C / βlim) := by
    simp only [hSob_eq]
    rw [lintegral_tsum (fun ℓ => (measurable_hTerm s ℓ).aemeasurable)]
    refine Summable.tsum_le_of_sum_le ENNReal.summable fun S => ?_
    set R : ℕ := R₀ + ∑ ℓ ∈ S, ⌈‖freqVec ℓ‖⌉₊ with hRdef
    have hRℓ : ∀ ℓ ∈ S, ‖freqVec ℓ‖ ≤ R := fun ℓ hℓ => by
      refine (Nat.le_ceil _).trans ?_
      have h1 : ⌈‖freqVec ℓ‖⌉₊ ≤ ∑ ℓ ∈ S, ⌈‖freqVec ℓ‖⌉₊ :=
        Finset.single_le_sum (f := fun ℓ => ⌈‖freqVec ℓ‖⌉₊) (fun _ _ => Nat.zero_le _) hℓ
      have h2 : ⌈‖freqVec ℓ‖⌉₊ ≤ R := h1.trans (Nat.le_add_left _ _)
      exact_mod_cast h2
    rw [← lintegral_finset_sum' S (fun ℓ _ => (measurable_hTerm s ℓ).aemeasurable)]
    refine le_trans (lintegral_mono fun μ => ?_) (htrunc R (Nat.le_add_right _ _))
    calc ∑ ℓ ∈ S, hTerm d s ℓ μ
        = ∑ ℓ ∈ S, (if ℓ = 0 then 0 else
            ENNReal.ofReal (min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) *
              ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)) * ‖measFourier μ.toMeasure ℓ‖ ^ 2)) :=
          sum_congr rfl fun ℓ hℓ => hTerm_eq hp2 (hRℓ ℓ hℓ) μ
      _ ≤ truncSob d s R μ := ENNReal.sum_le_tsum S
  refine ⟨htrunc, hH.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have := ae_lt_top (measurable_hSob (d := d) s) (hH.trans_lt ENNReal.ofReal_lt_top).ne
  exact this.mono fun μ h => h.ne

/-- **`eq:macrobnd#fourier-sobolev-bound` from its graph parts** (CONDITIONAL HELPER). -/
theorem fourierSobolev_of_parts (hT : LimitTREnergyStmt) (hM : MollifiedEnergyConvergenceStmt)
    (hA : MacroBnd.AnnStmt) : FourierSobolevStmt :=
  fourierSobolev_of_molT hT (molT_of_mollified hM) hA

end RieszPoincare.Providers.SmoothCase.MBFourier
