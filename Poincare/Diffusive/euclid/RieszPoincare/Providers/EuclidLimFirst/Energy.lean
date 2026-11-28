import RieszPoincare.Providers.EuclidLimFirst.NuPair

/-!
# `pr:macroeu#finite-pair-energy` (source L2658–L2669), re-derived at `β > 0`

`expected_pairEnergy_lt_top`: for every subsequential limit `Θ` of the laws of `μ_N` under
`ν_N`, `E_Θ[∬ |x−y|^{-t₀} dμ dμ] < ∞` when `β > 0` (`s < t₀ < d`).  Route as the source:
the truncated kernels `κ_M` are bounded continuous, `eq:eumoment` bounds their `ν_N`-expectation
by `C/β + M/N`, weak convergence passes this to `Θ`, and monotone convergence in `M` concludes.


`integrable_PF`: under such a `Θ`, the pair functional `μ ↦ ∬ q_v dμdμ` is `Θ`-integrable and
`E_Θ|PF − PFr| ≤ b s L r^{t₀−s} E_Θ[energy]`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail
  RieszPoincare.EuclidIBP

variable {d : ℕ}

/-- `κ_M(x−y)` as a bounded continuous function on `ℝ^d × ℝ^d`. -/
noncomputable def kapBCF {t : ℝ} (ht : 0 ≤ t) (M : ℕ) : OneParticle d × OneParticle d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => kapM t M (p.1 - p.2))
    ((continuous_kapM t M).comp (continuous_fst.sub continuous_snd)) (((M : ℝ) + 1) ^ t)
    fun p => by
      rw [Real.norm_of_nonneg (kapM_pos t M _).le]; exact kapM_le_bound ht M _

/-- `pairEnergy t μ = ⨆_M ∫ κ_M d(μ⊗μ)`. -/
lemma pairEnergy_eq_iSup {t : ℝ} (ht : 0 < t) (μ : Measure (OneParticle d))
    [IsProbabilityMeasure μ] :
    pairEnergy t μ = ⨆ M : ℕ, ENNReal.ofReal (∫ p, kapBCF ht.le M p ∂(μ.prod μ)) := by
  have hm : ∀ M : ℕ, Measurable fun p : OneParticle d × OneParticle d =>
      ENNReal.ofReal (kapM t M (p.1 - p.2)) := fun M =>
    ((continuous_kapM t M).comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  have hmono : Monotone fun (M : ℕ) (p : OneParticle d × OneParticle d) =>
      ENNReal.ofReal (kapM t M (p.1 - p.2)) := fun M M' h p =>
    ENNReal.ofReal_le_ofReal (kapM_mono ht.le _ h)
  rw [← lintegral_prod_edist]
  have hsup : ∀ p : OneParticle d × OneParticle d,
      edist p.1 p.2 ^ (-t) = ⨆ M : ℕ, ENNReal.ofReal (kapM t M (p.1 - p.2)) := fun p =>
    (iSup_eq_of_tendsto (fun M M' h => hmono h p) (tendsto_kapM ht p.1 p.2)).symm
  simp_rw [hsup]
  rw [lintegral_iSup hm hmono]
  congr 1; funext M
  rw [ofReal_integral_eq_lintegral_ofReal ((kapBCF ht.le M).integrable _)
    (Eventually.of_forall fun p => (kapM_pos t M _).le)]
  rfl

/-- Empirical bound `∬ κ_M dμ_X dμ_X ≤ N⁻² ∑_{i≠j}|xᵢ−xⱼ|^{-t} + (M+1)^t/N` off collisions. -/
lemma integral_kap_empirical_le {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (M : ℕ)
    {X : ParticleConfig d n} (hX : X ∉ CollisionSet d n) :
    ∫ p, kapBCF ht.le M p ∂((empiricalProb X : Measure (OneParticle d)).prod
        (empiricalProb X : Measure (OneParticle d))) ≤
      (n : ℝ)⁻¹ ^ 2 * distinctPairSum t X + ((M : ℝ) + 1) ^ t / n := by
  rw [integral_prod_empirical hn]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i j : Fin n, kapBCF ht.le M (ParticlePosition X i, ParticlePosition X j) ≤
      (if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) +
        (if i = j then ((M : ℝ) + 1) ^ t else 0) := by
    intro i j
    show kapM t M (ParticlePosition X i - ParticlePosition X j) ≤ _
    by_cases hij : i = j
    · subst hij; simp [kapM_zero]
    · have hne : ParticlePosition X i - ParticlePosition X j ≠ 0 := by
        intro h
        rcases lt_or_gt_of_ne hij with h' | h'
        · exact hX ⟨i, j, h', sub_eq_zero.1 h⟩
        · exact hX ⟨j, i, h', (sub_eq_zero.1 h).symm⟩
      simp only [ne_eq, hij, not_false_eq_true, if_true, if_false, add_zero]
      exact kapM_le_of_ne ht.le M hne
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        kapBCF ht.le M (ParticlePosition X i, ParticlePosition X j)
      ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ((if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) +
            (if i = j then ((M : ℝ) + 1) ^ t else 0)) := by
        gcongr with i _ j _; exact hterm i j
    _ = (n : ℝ)⁻¹ ^ 2 * distinctPairSum t X + ((M : ℝ) + 1) ^ t / n := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold distinctPairSum
        field_simp

section Limit

variable {s b B lam Lam C₀ : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
  {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}

/-- **`pr:macroeu#finite-pair-energy`** (expected form): at `β > 0`,
`E_Θ[pairEnergy t₀ μ] < ∞`. -/
theorem expected_pairEnergy_lt_top (hset : MacroSetting d s b B lam Lam C₀ N βs β Vs V f)
    (hβ : 0 < β) {t₀ : ℝ} (hst : s < t₀) (htd : t₀ < d)
    (Θ : Measure (ProbabilityMeasure (OneParticle d))) [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N k) s b (βs k) (Vs k) (f k)) Θ) :
    ∫⁻ μ, pairEnergy t₀ (μ : Measure (OneParticle d)) ∂Θ < ⊤ := by
  have hs := MacroSetting.s_pos hset
  have hb := MacroSetting.b_pos hset
  have hB := MacroSetting.B_nonneg hset
  have ht₀ : 0 < t₀ := hs.trans hst
  obtain ⟨hKR, hN, hβs, hβlim, ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩, hf, hfc, hf1, hE⟩ :=
    hset
  obtain ⟨C, hC⟩ := euMoment d s b B lam Lam C₀ t₀ hKR hB hlam hLam hC₀ hst htd
  set A : ℝ := 2 * max C 0 * (1 + Lam + B) / β with hA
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
    -- euMoment
    have hEM := hC n hN2 (βs k) (hβs k).1 (hβs k).2 (Vs k) (hVs k) (hH k) (hrad k) (h0 k) (f k)
      (hf k) (hfc k)
    rw [hf1 k, mul_one] at hEM
    set I := ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X) ∂P
    set Q : ℝ := max C 0 * (1 + Lam + B) with hQdef
    have hQ : C * (PhysicalEnergy P (f k) + (Lam + βs k)) ≤ Q := by
      have h1 : C ≤ max C 0 := le_max_left _ _
      have h2 : PhysicalEnergy P (f k) + (Lam + βs k) ≤ 1 + Lam + B := by
        linarith [(hβs k).2]
      have h3 : 0 ≤ PhysicalEnergy P (f k) + (Lam + βs k) := by
        have := MacroSetting.energy_nonneg ⟨hKR, hN, hβs, hβlim, ⟨hlam, hLam, hC₀, hVs, hH,
          hrad, h0, hVlim⟩, hf, hfc, hf1, hE⟩ k
        linarith [(hβs k).1]
      calc C * (PhysicalEnergy P (f k) + (Lam + βs k))
          ≤ max C 0 * (PhysicalEnergy P (f k) + (Lam + βs k)) :=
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
            calc Q = β / 2 * (2 * max C 0 * (1 + Lam + B) / β) := by rw [hQdef]; field_simp
              _ ≤ βs k * (2 * max C 0 * (1 + Lam + B) / β) :=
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
            haveI := MacroSetting.isProb_ν ⟨hKR, hN, hβs, hβlim, ⟨hlam, hLam, hC₀, hVs, hH,
              hrad, h0, hVlim⟩, hf, hfc, hf1, hE⟩ k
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

end RieszPoincare.EuclidLimFirst
