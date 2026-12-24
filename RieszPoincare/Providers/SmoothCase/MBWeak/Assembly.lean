module

public import RieszPoincare.Providers.SmoothCase.MBWeak.TorusField

@[expose] public section

set_option autoImplicit false

/-!
# `eq:weak` from `eq:weak#cylinder-ibp` and `eq:weak#localization` (L735–L779)

`weak_of_parts : CylinderIbpStmt → LocalizationStmt → WeakStmt` — CONDITIONAL HELPER (distinct
name, not the source node).  For a smooth field `v` and a nonnegative smooth cylinder weight `Φ`
the finite-`N` inequality of `CylinderIbpStmt` passes to the empirical limit:

* the one-body terms `∫ f² Φ(μ_N) μ_N[div v]`, `∫ f² Φ(μ_N) μ_N[|v|]` by weak convergence;
* the pair term by `diagonalCutoff2` (`β > 0`, L759) or by `smallBetaSingular` (`β_N → 0`,
  L759–L767), using the kernel size `|pairK| ≤ C_v (1 + |x-y|^{-s})` of `CylinderIbpStmt`;
* the error terms `2‖Φ‖‖v‖ N^{-1/2} E_P(f_N)^{1/2}` and `C/N` vanish.

`LocalizationStmt` (with the `u`-energy bound of `limitUEnergy` for `β > 0`) then gives `eq:weak`.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBWeak

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MacroBnd

variable {d : ℕ}

/-! ### Linear functionals of measures and cylinder functions -/

theorem continuous_integral_emp {ψ : UnitAddTorus (Fin d) → ℝ} (hψ : Continuous ψ) :
    Continuous (fun μ : EmpSpace d => ∫ x, ψ x ∂μ.toMeasure) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨ψ, hψ⟩)

theorem integral_emp {n : ℕ} (hn : n ≠ 0) {ψ : UnitAddTorus (Fin d) → ℝ} (hψ : Continuous ψ)
    (X : Fin n → UnitAddTorus (Fin d)) :
    ∫ x, ψ x ∂(emp X).toMeasure = (n : ℝ)⁻¹ * ∑ i, ψ (X i) := by
  rw [emp_toMeasure hn X]
  simpa using integral_empMeasure X (BoundedContinuousFunction.mkOfCompact ⟨ψ, hψ⟩)

theorem continuous_of_smoothLift {ψ : UnitAddTorus (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ (fun z => ψ (torusProj d z))) : Continuous ψ :=
  continuous_of_lift (F := fun z => ψ (torusProj d z)) (fun _ => rfl) hψ.continuous

theorem isCylinder_continuous {Φ : EmpSpace d → ℝ} (h : IsCylinder Φ) : Continuous Φ := by
  obtain ⟨m, φ, ψ, hφ, hψ, hΦ⟩ := h
  have e : Φ = fun μ => φ (fun i => ∫ x, ψ i x ∂μ.toMeasure) := funext hΦ
  rw [e]
  exact hφ.continuous.comp (continuous_pi fun i =>
    continuous_integral_emp (continuous_of_smoothLift (hψ i)))

/-! ### The assembly -/

/-- **`eq:weak` from its sub-nodes** (CONDITIONAL HELPER; L735–L779). -/
theorem weak_of_parts (hCyl : CylinderIbpStmt) (hLoc : LocalizationStmt) : WeakStmt := by
  intro d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f φ Q βlim hML
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hsu : s < ((d : ℝ) + s) / 2 := by linarith
  obtain ⟨hbad, hφ, hconv, hβconv⟩ := id hML
  obtain ⟨hNt, hN2, hβk, href, hcore, -, -, hnorm, hE⟩ := id hbad
  have hβ0 : 0 ≤ βlim := ge_of_tendsto' hβconv fun k => (hβk (φ k)).1
  have hLb : 0 ≤ 3 * L := by positivity
  have hUfin : 0 < βlim →
      ∫⁻ μ, uEnergy (((d : ℝ) + s) / 2) μ ∂(Q : Measure (EmpSpace d)) < ⊤ := by
    intro hpos
    obtain ⟨CU, hCU⟩ := limitUEnergy d hd s a B L κ α hs hsd ha hL βlim hpos
    obtain ⟨-, hlint, -, -⟩ := hCU N β b b₁ b₂ b₃ c₀ f φ Q hML
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine hLoc d hd s a hs hsd ha Q βlim (3 * L) hβ0 hLb hUfin ?_
  intro v hv Φ hΦ hΦ0
  have hΦc := isCylinder_continuous hΦ
  set ΦB : EmpSpace d →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Φ, hΦc⟩ with hΦB
  have hΦB : ∀ μ, ΦB μ = Φ μ := fun μ => rfl
  have hΦabs : ∀ μ, |Φ μ| ≤ ‖ΦB‖ := fun μ =>
    (Real.norm_eq_abs _).symm.le.trans (ΦB.norm_coe_le_norm μ)
  have hΦle : ∀ μ, Φ μ ≤ ‖ΦB‖ := fun μ => (le_abs_self _).trans (hΦabs μ)
  obtain ⟨Mv, hMv0, hMv⟩ := smoothField_exists_norm_le hv
  obtain ⟨⟨Cv, hCv⟩, hrest⟩ := hCyl d hd s a B L κ α hs hsd ha hL v hv
  obtain ⟨C, hC⟩ := hrest Φ hΦ hΦ0 ‖ΦB‖ Mv hΦle hMv
  have hCv0 : 0 ≤ Cv := ck2_nonneg hCv hs0
  have hvc := smoothField_continuous hv
  have hdivc := smoothField_continuous_torusDiv hv
  set FD : EmpSpace d →ᵇ ℝ := ΦB * BoundedContinuousFunction.mkOfCompact
    ⟨fun μ => ∫ x, torusDiv v x ∂μ.toMeasure, continuous_integral_emp hdivc⟩ with hFD
  set FM : EmpSpace d →ᵇ ℝ := ΦB * BoundedContinuousFunction.mkOfCompact
    ⟨fun μ => ∫ x, ‖v x‖ ∂μ.toMeasure, continuous_integral_emp hvc.norm⟩ with hFM
  have hFDa : ∀ μ, FD μ = Φ μ * ∫ x, torusDiv v x ∂μ.toMeasure := fun μ => rfl
  have hFMa : ∀ μ, FM μ = Φ μ * ∫ x, ‖v x‖ ∂μ.toMeasure := fun μ => rfl
  have hNφ : Tendsto (fun k => (N (φ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hNt.comp hφ.tendsto_atTop)
  -- the finite-`N` inequality
  have hk := fun k => hC (N (φ k)) (hN2 (φ k)) (β (φ k)) (hβk (φ k)).1 (hβk (φ k)).2 _ _ _ _ _
    (href (φ k)) (f (φ k)) (hcore (φ k)) (hnorm (φ k))
  -- one-body limits
  have hBlim : Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * Φ (emp X) *
      ((N (φ k) : ℝ)⁻¹ * ∑ i, ‖v (X i)‖) ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
      atTop (𝓝 (∫ μ, FM μ ∂(Q : Measure (EmpSpace d)))) := by
    refine (hconv FM).congr fun k => integral_congr_ae (ae_of_all _ fun X => ?_)
    have hn0 : N (φ k) ≠ 0 := by have := hN2 (φ k); omega
    simp only [hFMa, integral_emp hn0 hvc.norm]
    ring
  have hDlim : Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * FD (emp X)
      ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
      atTop (𝓝 (∫ μ, FD μ ∂(Q : Measure (EmpSpace d)))) := hconv FD
  -- splitting the left side
  have hsplit : ∀ k, ∫ X, f (φ k) X ^ 2 * Φ (emp X) * ((N (φ k) : ℝ)⁻¹ * ∑ i, torusDiv v (X i) -
      β (φ k) / (2 * (N (φ k) : ℝ) ^ 2) *
        ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0))
      ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) =
      ∫ X, f (φ k) X ^ 2 * FD (emp X) ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) -
        β (φ k) / 2 * ∫ X, f (φ k) X ^ 2 * Φ (emp X) * (((N (φ k) : ℝ) ^ 2)⁻¹ *
          ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0))
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) := fun k => by
    have hn0 : N (φ k) ≠ 0 := by have := hN2 (φ k); omega
    have hI2 := integrable_sq_smoothCore hd hs hsd ha (hβk (φ k)).1 (href (φ k)) (hcore (φ k))
    have i1 : Integrable (fun X => f (φ k) X ^ 2 * FD (emp X))
        (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) :=
      hI2.mul_bdd (c := ‖FD‖) (FD.continuous.measurable.comp measurable_emp).aestronglyMeasurable
        (ae_of_all _ fun X => FD.norm_coe_le_norm _)
    have i2 := integrable_pairSum2 hd hs hsd ha (hβk (φ k)).1 (href (φ k)) (hcore (φ k))
      (measurable_pairK s a hvc) hCv hΦc.measurable hΦabs (((N (φ k) : ℝ) ^ 2)⁻¹)
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [hFDa, integral_emp hn0 hdivc]
    have : (N (φ k) : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  -- the energy and `C/N` terms
  have hEφ := hE.comp hφ.tendsto_atTop
  have hsqE : Tendsto (fun k => Real.sqrt (energy (f (φ k))
      (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hEφ
    rw [Real.sqrt_zero] at h
    exact h
  have h1 : Tendsto (fun k => 2 * ‖ΦB‖ * Mv / Real.sqrt (N (φ k)) *
        Real.sqrt (energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        (by simpa using hsqE.const_mul (2 * ‖ΦB‖ * Mv))
      have hN1 : (1 : ℝ) ≤ N (φ k) := by exact_mod_cast (show 1 ≤ N (φ k) by have := hN2 (φ k); omega)
      have hs1 : 1 ≤ Real.sqrt (N (φ k)) := Real.one_le_sqrt.2 hN1
      have h0 : 0 ≤ 2 * ‖ΦB‖ * Mv := by positivity
      have h2 : 2 * ‖ΦB‖ * Mv / Real.sqrt (N (φ k)) ≤ 2 * ‖ΦB‖ * Mv :=
        div_le_self h0 hs1
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have h2 : Tendsto (fun k => C / (N (φ k) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNφ
  have hRlim := ((hBlim.const_mul (3 * L)).add h1).add h2
  rw [add_zero, add_zero] at hRlim
  -- the pair term
  have hPint : 0 < βlim → Integrable (fun μ : EmpSpace d => Φ μ * pairInt s a v μ)
      (Q : Measure (EmpSpace d)) := fun hpos =>
    (integrable_pairInt2 (measurable_pairK s a hvc) (continuousOn_pairK hsd hvc) hCv hs0 hsu
      (Q : Measure (EmpSpace d)) (hUfin hpos).ne).bdd_mul (c := ‖ΦB‖)
      hΦc.aestronglyMeasurable (ae_of_all _ fun μ => (Real.norm_eq_abs _).trans_le (hΦabs μ))
  have hlimit : Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * Φ (emp X) *
      ((N (φ k) : ℝ)⁻¹ * ∑ i, torusDiv v (X i) - β (φ k) / (2 * (N (φ k) : ℝ) ^ 2) *
        ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0))
      ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
      atTop (𝓝 (∫ μ, Φ μ * weakDefect s a βlim v μ ∂(Q : Measure (EmpSpace d)))) := by
    simp only [hsplit]
    rcases hβ0.eq_or_lt with h0 | hpos
    · -- `β_N → 0` (L759–L767)
      subst h0
      have hwd : ∫ μ, Φ μ * weakDefect s a 0 v μ ∂(Q : Measure (EmpSpace d)) =
          ∫ μ, FD μ ∂(Q : Measure (EmpSpace d)) :=
        integral_congr_ae (ae_of_all _ fun μ => by simp [weakDefect, hFDa])
      rw [hwd, ← sub_zero (∫ μ, FD μ ∂(Q : Measure (EmpSpace d)))]
      refine hDlim.sub ?_
      have hsb := smallBetaSingular d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f
        hbad φ hφ hβconv
      have hbnd : Tendsto (fun k => ‖ΦB‖ * Cv / 2 * (β (φ k) + β (φ k) / (N (φ k) : ℝ) ^ 2 *
          ∫ X, f (φ k) X ^ 2 *
            ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)
            ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))) atTop (𝓝 0) := by
        simpa using (hβconv.add hsb).const_mul (‖ΦB‖ * Cv / 2)
      refine squeeze_zero_norm (fun k => ?_) hbnd
      have hn0 : N (φ k) ≠ 0 := by have := hN2 (φ k); omega
      have hNpos : (0 : ℝ) < (N (φ k) : ℝ) ^ 2 := by
        have : (0 : ℝ) < N (φ k) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        positivity
      have hI2 := integrable_sq_smoothCore hd hs hsd ha (hβk (φ k)).1 (href (φ k)) (hcore (φ k))
      have hIs := integrable_sq_offDiag (p := s) hd hs hsd ha (hβk (φ k)).1 (href (φ k))
        (hcore (φ k)) hsd
      have hle : |∫ X, f (φ k) X ^ 2 * Φ (emp X) * (((N (φ k) : ℝ) ^ 2)⁻¹ *
          ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0))
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))| ≤
          ∫ X, ‖ΦB‖ * Cv * f (φ k) X ^ 2 + ‖ΦB‖ * Cv * ((N (φ k) : ℝ) ^ 2)⁻¹ *
            (f (φ k) X ^ 2 * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0))
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (ae_of_all _ fun X => abs_nonneg _) ((hI2.const_mul _).add (hIs.const_mul _))
          (ae_of_all _ fun X => ?_))
        have h1 := abs_offSum2_le hCv hs0 X
        dsimp only
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N (φ k) : ℝ) ^ 2)⁻¹)]
        calc f (φ k) X ^ 2 * |Φ (emp X)| * (((N (φ k) : ℝ) ^ 2)⁻¹ *
              |∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0)|)
            ≤ f (φ k) X ^ 2 * ‖ΦB‖ * (((N (φ k) : ℝ) ^ 2)⁻¹ * (Cv * (N (φ k) : ℝ) ^ 2 +
              Cv * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0))) := by
              gcongr; exact hΦabs _
          _ = _ := by field_simp
      rw [integral_add (hI2.const_mul _) (hIs.const_mul _), integral_const_mul,
        integral_const_mul, hnorm (φ k)] at hle
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [(hβk (φ k)).1] :
        (0 : ℝ) ≤ β (φ k) / 2)]
      calc β (φ k) / 2 * |_| ≤ β (φ k) / 2 * (‖ΦB‖ * Cv * 1 + ‖ΦB‖ * Cv *
            ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
              ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)
              ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) :=
            mul_le_mul_of_nonneg_left hle (by linarith [(hβk (φ k)).1])
        _ = _ := by field_simp
    · -- `β > 0`: the two-variable diagonal cutoff (L759)
      have hP := diagonalCutoff2 d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f φ Q βlim
        hML hpos
        (pairK s a v) Cv (continuousOn_pairK hsd hvc) hCv ΦB
      have hwd : ∫ μ, Φ μ * weakDefect s a βlim v μ ∂(Q : Measure (EmpSpace d)) =
          ∫ μ, FD μ ∂(Q : Measure (EmpSpace d)) - βlim / 2 *
            ∫ μ, ΦB μ * ∫ x, ∫ y, pairK s a v x y ∂μ.toMeasure ∂μ.toMeasure
              ∂(Q : Measure (EmpSpace d)) := by
        have hPi : Integrable (fun μ : EmpSpace d => βlim / 2 *
            (ΦB μ * ∫ x, ∫ y, pairK s a v x y ∂μ.toMeasure ∂μ.toMeasure))
            (Q : Measure (EmpSpace d)) := (hPint hpos).const_mul (βlim / 2)
        rw [← integral_const_mul, ← integral_sub (FD.integrable _) hPi]
        refine integral_congr_ae (ae_of_all _ fun μ => ?_)
        simp only [weakDefect, hFDa, hΦB, pairInt]
        ring
      rw [hwd]
      exact hDlim.sub ((hβconv.div_const 2).mul hP)
  have hfinal := le_of_tendsto_of_tendsto' hlimit.abs hRlim hk
  have hFMint : ∫ μ, FM μ ∂(Q : Measure (EmpSpace d)) =
      ∫ μ, Φ μ * ∫ x, ‖v x‖ ∂μ.toMeasure ∂(Q : Measure (EmpSpace d)) := rfl
  rwa [hFMint] at hfinal

end RieszPoincare.Providers.SmoothCase.MBWeak
