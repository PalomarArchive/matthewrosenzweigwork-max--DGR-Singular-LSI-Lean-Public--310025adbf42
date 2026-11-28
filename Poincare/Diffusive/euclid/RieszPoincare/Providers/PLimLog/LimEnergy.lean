import RieszPoincare.Providers.PLimLog.LimSetting

set_option autoImplicit false

/-!
# Expected finite pair energy of the law limit (lane (c), `β > 0`)

`expected_pairEnergy_lt_top_lim`: under `LimData` with `β > 0`, every law limit `Θ` has
`E_Θ[∬|x−y|^{-t₀} dμdμ] < ∞`.

Provenance (copy-adapt, same root): body of `RieszPoincare.EuclidLimFirst.expected_pairEnergy_lt_top`,
file `RieszPoincare/Providers/EuclidLimFirst/Energy.lean`, sha256
`dd85204066cfecb62948846ae850004fa7e5f2d05412c48f75400e0b3aa07119`, copied by script.  Substitutions:
`MacroSetting … Vs V f` + `hst htd` → `LimData d s b B N βs β Vs f t₀ C` (its destructuring);
`MacroSetting.{s_pos,b_pos,isProb_ν,energy_nonneg}` → `LimData.*`; the `euMoment` call
`hC n hN2 …` → the sequence moment premise `hmom k` (right side `C(E f² + ℰ)` instead of
`C(ℰ + (Λ+β)E f²)`), hence `Q = 2 max C 0` (using `ℰ ≤ 1` eventually) and `A = 2Q/β`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.PLimLog

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail
  RieszPoincare.EuclidIBP RieszPoincare.EuclidLimFirst

variable {d : ℕ}

section Limit

variable {s b B : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
  {Vs : ℕ → OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ} {t₀ C : ℝ}

/-- **Expected finite `t₀`-energy of the law limit** (lane (c) copy of the audited
`pr:macroeu#finite-pair-energy`), at `β > 0`. -/
theorem expected_pairEnergy_lt_top_lim (hset : LimData d s b B N βs β Vs f t₀ C)
    (hβ : 0 < β)
    (Θ : Measure (ProbabilityMeasure (OneParticle d))) [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N k) s b (βs k) (Vs k) (f k)) Θ) :
    ∫⁻ μ, pairEnergy t₀ (μ : Measure (OneParticle d)) ∂Θ < ⊤ := by
  have hs := LimData.s_pos hset
  have hb := LimData.b_pos hset
  have hset' := hset
  obtain ⟨hKR, hN, hβs, hβlim, hVs, hPr, hf, hfc, hf1, hE, hst, htd, hmom⟩ := hset'
  have ht₀ : 0 < t₀ := hs.trans hst
  set A : ℝ := 2 * max C 0 * 2 / β with hA
  have hA0 : 0 ≤ A := by positivity
  -- eventual facts
  have hNtop : Tendsto (fun k => N k) atTop atTop := hN.tendsto_atTop
  have hev : ∀ᶠ k in atTop, 2 ≤ N k ∧ β / 2 ≤ βs k ∧
      PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k) ≤ 1 := by
    filter_upwards [hNtop.eventually_ge_atTop 2,
      hβlim.eventually (eventually_ge_nhds (by linarith : β / 2 < β)),
      hE.eventually (eventually_le_nhds one_pos)] with k h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the functionals `F_M`
  set F : ℕ → ProbabilityMeasure (OneParticle d) → ℝ := fun M μ =>
    ∫ p, kapBCF ht₀.le M p ∂((μ : Measure (OneParticle d)).prod μ) with hFdef
  have hF0 : ∀ M μ, 0 ≤ F M μ := fun M μ =>
    integral_nonneg fun p => (kapM_pos t₀ M _).le
  have hFle : ∀ M μ, F M μ ≤ ((M : ℝ) + 1) ^ t₀ := fun M μ => by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun p => (kapM_pos t₀ M _).le)
      (integrable_const (((M : ℝ) + 1) ^ t₀))
      (Eventually.of_forall fun p => kapM_le_bound ht₀.le M _)).trans (by simp)
  have hFc : ∀ M, Continuous (F M) := fun M => continuous_pairIntegral _
  set FB : ℕ → ProbabilityMeasure (OneParticle d) →ᵇ ℝ := fun M =>
    BoundedContinuousFunction.ofNormedAddCommGroup (F M) (hFc M) (((M : ℝ) + 1) ^ t₀)
      fun μ => by rw [Real.norm_of_nonneg (hF0 M μ)]; exact hFle M μ
  -- `ν_N`-level bound
  have hk : ∀ M : ℕ, ∀ᶠ k in atTop,
      ∫ X, F M (empiricalProb X) ∂(testLaw d (N k) s b (βs k) (Vs k) (f k)) ≤
        A + ((M : ℝ) + 1) ^ t₀ / N k := by
    intro M
    filter_upwards [hev] with k ⟨hN2, hβk, hEk⟩
    set n := N k
    have hn : 0 < n := by omega
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hβkpos : 0 < βs k := by linarith
    set P := macroLaw d n s b (βs k) (Vs k)
    set ν := testLaw d n s b (βs k) (Vs k) (f k)
    have hν : ν = P.withDensity fun X => ENNReal.ofReal (f k X ^ 2) := rfl
    have hPg : P = GibbsLaw (N := n) (ReferenceLaw (Vs k) (fun _ => 1)) s (βs k * b * s) 0 := rfl
    have hcol : P (CollisionSet d n) = 0 := by
      rw [hPg]; exact gibbsLaw_collisionSet_eq_zero hn hs (by positivity) (Vs k) (hVs k).continuous
    have haeP : ∀ᵐ X ∂P, X ∉ CollisionSet d n := measure_eq_zero_iff_ae_notMem.1 hcol
    have haeν : ∀ᵐ X ∂ν, X ∉ CollisionSet d n := by
      rw [hν]; exact (withDensity_absolutelyContinuous _ _).ae_le haeP
    have hfm : Measurable (f k) := (hf k).continuous.measurable
    have hDm := measurable_distinctPairSum (d := d) (n := n) t₀
    -- the sequence moment premise (replaces `euMoment`)
    have hEM := hmom k
    rw [hf1 k] at hEM
    set I := ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X) ∂P
    set Q : ℝ := max C 0 * 2 with hQdef
    have hQ : C * (1 + PhysicalEnergy P (f k)) ≤ Q := by
      have h1 : C ≤ max C 0 := le_max_left _ _
      have h2 : 1 + PhysicalEnergy P (f k) ≤ 2 := by linarith
      have h3 : 0 ≤ 1 + PhysicalEnergy P (f k) := by
        have := hset.energy_nonneg k
        linarith
      calc C * (1 + PhysicalEnergy P (f k))
          ≤ max C 0 * (1 + PhysicalEnergy P (f k)) :=
            mul_le_mul_of_nonneg_right h1 h3
        _ ≤ Q := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    have hY : ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) * I ≤ ENNReal.ofReal A := by
      have hpos : ENNReal.ofReal (βs k) ≠ 0 := by simpa using hβkpos
      refine (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).1 ?_
      calc ENNReal.ofReal (βs k) * (ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) * I)
          = ENNReal.ofReal (βs k / (n : ℝ) ^ 2) * I := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hβkpos.le, div_eq_mul_inv, inv_pow]
        _ ≤ ENNReal.ofReal Q := hEM.trans (ENNReal.ofReal_le_ofReal hQ)
        _ ≤ ENNReal.ofReal (βs k) * ENNReal.ofReal A := by
            rw [← ENNReal.ofReal_mul hβkpos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hA]
            have hQ0 : 0 ≤ Q := by positivity
            calc Q = β / 2 * (2 * max C 0 * 2 / β) := by rw [hQdef]; field_simp
              _ ≤ βs k * (2 * max C 0 * 2 / β) :=
                  mul_le_mul_of_nonneg_right hβk (by positivity)
    have hlint : ∫⁻ X, ENNReal.ofReal (F M (empiricalProb X)) ∂ν ≤
        ENNReal.ofReal (A + ((M : ℝ) + 1) ^ t₀ / n) := by
      calc ∫⁻ X, ENNReal.ofReal (F M (empiricalProb X)) ∂ν
          ≤ ∫⁻ X, (ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) * ENNReal.ofReal (distinctPairSum t₀ X) +
              ENNReal.ofReal (((M : ℝ) + 1) ^ t₀ / n)) ∂ν := by
            refine lintegral_mono_ae (haeν.mono fun X hX => ?_)
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
              (mul_nonneg (by positivity) (distinctPairSum_nonneg _ _)) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (integral_kap_empirical_le hn ht₀ M hX)
        _ = ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) * I + ENNReal.ofReal (((M : ℝ) + 1) ^ t₀ / n) := by
            haveI := hset.isProb_ν k
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ hDm.ennreal_ofReal]
            congr 2
            rw [hν, lintegral_withDensity_eq_lintegral_mul _ (hfm.pow_const 2).ennreal_ofReal
              hDm.ennreal_ofReal]
            refine lintegral_congr fun X => ?_
            simp only [Pi.mul_apply]
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        _ ≤ ENNReal.ofReal A + ENNReal.ofReal (((M : ℝ) + 1) ^ t₀ / n) := by gcongr
        _ = ENNReal.ofReal (A + ((M : ℝ) + 1) ^ t₀ / n) :=
            (ENNReal.ofReal_add hA0 (by positivity)).symm
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => hF0 M _)
      ((hFc M).comp continuous_empiricalProb).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
  have hM : ∀ M : ℕ, ∫ μ, F M μ ∂Θ ≤ A := by
    intro M
    have hlim := hlaw (FB M)
    have hNt : Tendsto (fun k => A + ((M : ℝ) + 1) ^ t₀ / N k) atTop (𝓝 (A + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNtop))
    rw [add_zero] at hNt
    exact le_of_tendsto_of_tendsto hlim hNt (hk M)
  -- monotone convergence
  have hmono : Monotone fun (M : ℕ) (μ : ProbabilityMeasure (OneParticle d)) =>
      ENNReal.ofReal (F M μ) := by
    intro M M' h μ
    refine ENNReal.ofReal_le_ofReal (integral_mono ((kapBCF ht₀.le M).integrable _)
      ((kapBCF ht₀.le M').integrable _) fun p => kapM_mono ht₀.le _ h)
  calc ∫⁻ μ, pairEnergy t₀ (μ : Measure (OneParticle d)) ∂Θ
      = ∫⁻ μ, ⨆ M : ℕ, ENNReal.ofReal (F M μ) ∂Θ := by
        refine lintegral_congr fun μ => ?_
        exact pairEnergy_eq_iSup ht₀ (μ : Measure (OneParticle d))
    _ = ⨆ M : ℕ, ∫⁻ μ, ENNReal.ofReal (F M μ) ∂Θ :=
        lintegral_iSup (fun M => (hFc M).measurable.ennreal_ofReal) hmono
    _ ≤ ENNReal.ofReal A := by
        refine iSup_le fun M => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (f := F M)
          ((FB M).integrable Θ) (Eventually.of_forall fun μ => hF0 M μ)]
        exact ENNReal.ofReal_le_ofReal (hM M)
    _ < ⊤ := ENNReal.ofReal_lt_top

end Limit

end RieszPoincare.Providers.PLimLog
