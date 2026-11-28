import RieszPoincare.Providers.EuclidLimFirst.ThetaInt

/-!
# Passage to the limit (`pr:macroeu#marked-limit`, `eq:eufirst`; source L2724–L2791)

`limit_ineq`: for a Lévy–Prokhorov-Lipschitz test `Φ ≥ 0`, a compactly supported smooth `v`
and continuous one-sided bounds `σ·v·∇V_N ≤ σ·w_N` converging uniformly to `w`,
`E_Θ[Φ(μ) · σ(∫ w dμ − ∫ div v dμ + (β/2) ∬ q_v dμdμ)] ≥ 0`.

Route deviation (recorded): the source passes to the limit with the marked empirical law
`(μ_N, x_i, ∇V_N(x_i))` and identifies the conditional mark `F_μ` (L2775–L2786, L2804–L2817).
Here the well term is instead sandwiched pointwise between semiconcavity difference quotients
of `V_N` (`loF`, `hiF`), which converge uniformly to those of `V`; no marks are needed.  The
pair term is handled with the source's diagonal cutoff (L2672–L2685, L2758–L2761), the
`ν_N`-level error being controlled by `eq:eumoment` uniformly for `β_N ∈ [0,B]` (this also
covers the source's `β_N → 0` Hölder step) and the `Θ`-level error by the re-derived finite
pair energy (`expected_pairEnergy_lt_top`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail
  RieszPoincare.EuclidIBP

variable {d : ℕ}

/-- `K(μ) = σ (∫ w dμ − (∫ div v dμ − (β/2) PF μ))`. -/
noncomputable def Kfun (s b β : ℝ) (v : OneParticle d → OneParticle d) (σ : ℝ)
    (w : OneParticle d → ℝ) (μ : Measure (OneParticle d)) : ℝ :=
  σ * (∫ x, w x ∂μ - (∫ x, divergence v x ∂μ - β / 2 * PF s b v μ))

lemma continuous_divergence {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) :
    Continuous (divergence v) := by
  unfold divergence
  exact continuous_finset_sum _ fun i _ =>
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const

lemma hasCompactSupport_divergence {v : OneParticle d → OneParticle d}
    (hvc : HasCompactSupport v) : HasCompactSupport (divergence v) := by
  refine (hvc.fderiv (𝕜 := ℝ)).mono' fun x hx => ?_
  by_contra h
  have : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport h
  exact hx (by simp [divergence, this])

lemma continuous_inner_gradient {v : OneParticle d → OneParticle d} (hv : Continuous v)
    {W : OneParticle d → ℝ} (hW : ContDiff ℝ ∞ W) :
    Continuous fun x => ⟪v x, gradient W x⟫ := by
  have hg : Continuous (gradient W) :=
    (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.comp
      (hW.continuous_fderiv (by simp))
  exact hv.inner hg

lemma hasCompactSupport_inner {v : OneParticle d → OneParticle d} (hvc : HasCompactSupport v)
    (g : OneParticle d → OneParticle d) : HasCompactSupport fun x => ⟪v x, g x⟫ := by
  refine hvc.mono' fun x hx => subset_tsupport _ fun h => hx ?_
  simp [h]

section Limit

variable {s b B lam Lam C₀ : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
  {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}

theorem limit_ineq (hset : MacroSetting d s b B lam Lam C₀ N βs β Vs V f)
    {Θ : Measure (ProbabilityMeasure (OneParticle d))} [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N k) s b (βs k) (Vs k) (f k)) Θ)
    {t₀ : ℝ} (hst : s < t₀) (htd : t₀ < d)
    {Φ : ProbabilityMeasure (OneParticle d) → ℝ} (hΦ : IsLipTest Φ)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {σ : ℝ} (hσ : |σ| = 1) {w : ℕ → OneParticle d → ℝ} {wl : OneParticle d → ℝ}
    (hwk : ∀ k x, σ * ⟪v x, gradient (Vs k) x⟫ ≤ σ * w k x)
    (hwc : ∀ k, Continuous (w k)) (hwlc : Continuous wl) {Cw : ℝ} (hwlb : ∀ x, |wl x| ≤ Cw)
    (hwconv : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, |w k x - wl x| ≤ ε) :
    0 ≤ ∫ μ, Φ μ * Kfun s b β v σ wl (μ : Measure (OneParticle d)) ∂Θ := by
  have hs := MacroSetting.s_pos hset
  have hb := MacroSetting.b_pos hset
  have hβ0 := MacroSetting.beta_nonneg hset
  have hB := MacroSetting.B_nonneg hset
  have hEfin : 0 < β → ∫⁻ μ, pairEnergy t₀ (μ : Measure (OneParticle d)) ∂Θ < ⊤ :=
    fun hβ => expected_pairEnergy_lt_top hset hβ hst htd Θ hlaw
  have hset' := hset
  obtain ⟨hKR, hN, hβs, hβlim, ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩, hf, hfc, hf1, hE⟩ :=
    hset'
  obtain ⟨hΦ0, hΦ1, LΦ, hLΦ0, hΦL⟩ := hΦ
  have hΦc : Continuous Φ := IsLipTest.continuous ⟨hΦ0, hΦ1, LΦ, hLΦ0, hΦL⟩
  -- constants for `v`
  obtain ⟨Lv0, hLv0⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hv (by simp)
  set L : ℝ := (Lv0 : ℝ) + 1 with hLdef
  have hL : 0 < L := by positivity
  have hvL : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖ := fun x y => by
    have := hLv0.norm_sub_le x y
    nlinarith [norm_nonneg (x - y)]
  have hvcont : Continuous v := hv.continuous
  obtain ⟨Mv, hMv⟩ := hvcont.bounded_above_of_compact_support hvc
  obtain ⟨Dd, hDd⟩ := (continuous_divergence hv).bounded_above_of_compact_support
    (hasCompactSupport_divergence hvc)
  set wB : OneParticle d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup wl hwlc Cw
    fun x => by rw [Real.norm_eq_abs]; exact hwlb x
  set dB : OneParticle d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (divergence v)
    (continuous_divergence hv) Dd hDd
  have hWc : Continuous fun μ : ProbabilityMeasure (OneParticle d) =>
      ∫ x, wl x ∂(μ : Measure (OneParticle d)) := continuous_oneIntegral wB
  have hDc : Continuous fun μ : ProbabilityMeasure (OneParticle d) =>
      ∫ x, divergence v x ∂(μ : Measure (OneParticle d)) := continuous_oneIntegral dB
  have hWb : ∀ μ : ProbabilityMeasure (OneParticle d),
      |∫ x, wl x ∂(μ : Measure (OneParticle d))| ≤ Cw := fun μ => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Cw)
      (Eventually.of_forall fun x => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hwlb x
  have hDb : ∀ μ : ProbabilityMeasure (OneParticle d),
      |∫ x, divergence v x ∂(μ : Measure (OneParticle d))| ≤ Dd := fun μ => by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hDd)).trans (by simp)
  -- `eq:eumoment`
  obtain ⟨C, hC⟩ := euMoment d s b B lam Lam C₀ t₀ hKR hB hlam hLam hC₀ hst htd
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set α := t₀ - s with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  set Eth := (∫⁻ μ, pairEnergy t₀ (μ : Measure (OneParticle d)) ∂Θ).toReal with hEth
  have hEth0 : 0 ≤ Eth := ENNReal.toReal_nonneg
  have hNtop : Tendsto (fun k => N k) atTop atTop := hN.tendsto_atTop
  -- the estimate for a fixed cutoff radius
  have hclaim : ∀ r : ℝ, 0 < r → -(r ^ α * ((1 / 2) * (b * s * L) * C' * (Lam + β) +
      β / 2 * (b * s * L) * Eth)) ≤
      ∫ μ, Φ μ * Kfun s b β v σ wl (μ : Measure (OneParticle d)) ∂Θ := by
    intro r hr
    set c := b * s * L * r ^ α with hcdef
    have hc0 : 0 ≤ c := by have := Real.rpow_nonneg hr.le α; positivity
    set Bp := b * s * L * (r / 2) ^ (-s) with hBp
    have hBp0 : 0 ≤ Bp := by have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r / 2) (-s); positivity
    set Gr : ProbabilityMeasure (OneParticle d) → ℝ := fun μ =>
      σ * (∫ x, wl x ∂(μ : Measure (OneParticle d)) - ∫ x, divergence v x ∂(μ : Measure (OneParticle d)) +
        β / 2 * PFr s b v r μ) with hGrdef
    have hGrc : Continuous Gr :=
      continuous_const.mul ((hWc.sub hDc).add
        (continuous_const.mul (continuous_PFr hs hb.le hvcont hvL hL.le hr)))
    have hGrb : ∀ μ, |Gr μ| ≤ Cw + Dd + β / 2 * Bp := fun μ => by
      simp only [hGrdef, abs_mul, hσ, one_mul]
      have h1 := hWb μ
      have h2 := hDb μ
      have h3 := abs_PFr_le hs hb.le hvL hL.le hr (μ : Measure (OneParticle d))
      have h4 : |β / 2 * PFr s b v r μ| ≤ β / 2 * Bp := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      calc |∫ x, wl x ∂(μ : Measure (OneParticle d)) - ∫ x, divergence v x ∂(μ : Measure (OneParticle d)) +
            β / 2 * PFr s b v r μ|
          ≤ |∫ x, wl x ∂(μ : Measure (OneParticle d))| + |∫ x, divergence v x ∂(μ : Measure (OneParticle d))| +
              |β / 2 * PFr s b v r μ| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_sub _ _
        _ ≤ _ := by linarith
    set FB : ProbabilityMeasure (OneParticle d) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun μ => Φ μ * Gr μ) (hΦc.mul hGrc)
        (Cw + Dd + β / 2 * Bp) fun μ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ0 μ)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hΦ1 μ)).trans (hGrb μ)
    have hlim := hlaw FB
    set E1 := (1 / 2) * c * C' * (Lam + β) with hE1
    -- Step 1
    have hstep1 : -E1 ≤ ∫ μ, Φ μ * Gr μ ∂Θ := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have hg : Tendsto (fun k => Mv / Real.sqrt (N k) *
          (LΦ + 1 + PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k)) +
          |β - βs k| * Bp / 2 + (1 / 2) * c * C' *
            (PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k) + |βs k - β|))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => Mv / Real.sqrt (N k)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.comp hNtop))
        have h2 : Tendsto (fun k => |β - βs k|) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := β)).sub hβlim
          simpa using this.abs
        have h3 : Tendsto (fun k => |βs k - β|) atTop (𝓝 0) := by
          have := hβlim.sub (tendsto_const_nhds (x := β))
          simpa using this.abs
        have := ((h1.mul ((tendsto_const_nhds (x := LΦ + 1)).add hE)).add
          (h2.mul_const Bp |>.div_const 2)).add ((hE.add h3).const_mul ((1 / 2) * c * C'))
        simpa using this
      have hev : ∀ᶠ k in atTop, 2 ≤ N k ∧
          Mv / Real.sqrt (N k) * (LΦ + 1 + PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k)) +
          |β - βs k| * Bp / 2 + (1 / 2) * c * C' *
            (PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k) + |βs k - β|) ≤ η / 2 ∧
          ∀ x, |w k x - wl x| ≤ η / 2 := by
        filter_upwards [hNtop.eventually_ge_atTop 2, hg.eventually (eventually_le_nhds
          (by positivity : (0 : ℝ) < η / 2)), hwconv (η / 2) (by positivity)] with k h1 h2 h3
        exact ⟨h1, h2, h3⟩
      have hak : ∀ᶠ k in atTop, -E1 - η ≤
          ∫ X, FB (empiricalProb X) ∂(testLaw d (N k) s b (βs k) (Vs k) (f k)) := by
        filter_upwards [hev] with k ⟨hN2, hgk, hwk'⟩
        set n := N k with hn_def
        have hn : 0 < n := by omega
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        set P := macroLaw d n s b (βs k) (Vs k) with hPdef
        set ν := testLaw d n s b (βs k) (Vs k) (f k) with hνdef
        haveI hPprob : IsProbabilityMeasure P := MacroSetting.isProb_P hset k
        haveI hνprob : IsProbabilityMeasure ν := MacroSetting.isProb_ν hset k
        have hβk0 := (hβs k).1
        obtain ⟨hTint, hTbd⟩ := finiteN_bound hn hs hb hβk0 (hVs k) inferInstance (hf k) (hfc k)
          (hf1 k) hΦ0 hΦ1 hLΦ0 hΦL hΦc hv hMv
        set 𝓔 := PhysicalEnergy P (f k) with h𝓔
        have h𝓔0 : 0 ≤ 𝓔 := MacroSetting.energy_nonneg hset k
        set T : ParticleConfig d n → ℝ := fun X => Tfun s b (βs k) (Vs k) v (empiricalProb X)
          with hTdef
        -- auxiliary functions of the configuration
        obtain ⟨Ik, hIk⟩ := (continuous_inner_gradient hvcont (hVs k)).bounded_above_of_compact_support
          (hasCompactSupport_inner hvc (gradient (Vs k)))
        set iB : OneParticle d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x => ⟪v x, gradient (Vs k) x⟫) (continuous_inner_gradient hvcont (hVs k)) Ik hIk
        have hemp : Continuous fun X : ParticleConfig d n => empiricalProb X :=
          continuous_empiricalProb
        have hDxi : Integrable (fun X : ParticleConfig d n =>
            ∫ x, divergence v x ∂(empiricalProb X : Measure (OneParticle d))) ν :=
          Integrable.of_bound (hDc.comp hemp).aestronglyMeasurable Dd
            (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hDb _)
        have hIxi : Integrable (fun X : ParticleConfig d n =>
            ∫ x, ⟪v x, gradient (Vs k) x⟫ ∂(empiricalProb X : Measure (OneParticle d))) ν := by
          refine Integrable.of_bound ((continuous_oneIntegral iB).comp hemp).aestronglyMeasurable Ik
            (Eventually.of_forall fun X => ?_)
          exact (norm_integral_le_of_norm_le_const (C := Ik) (Eventually.of_forall hIk)).trans
            (by simp)
        have hPFri : Integrable (fun X : ParticleConfig d n =>
            PFr s b v r (empiricalProb X : Measure (OneParticle d))) ν :=
          Integrable.of_bound ((continuous_PFr hs hb.le hvcont hvL hL.le hr).comp
            hemp).aestronglyMeasurable Bp (Eventually.of_forall fun X => by
              rw [Real.norm_eq_abs]; exact abs_PFr_le hs hb.le hvL hL.le hr _)
        have hβPF : Integrable (fun X : ParticleConfig d n =>
            βs k / 2 * PF s b v (empiricalProb X : Measure (OneParticle d))) ν := by
          refine ((hDxi.sub hIxi).sub hTint).congr (Eventually.of_forall fun X => ?_)
          simp only [Pi.sub_apply, hTdef, Tfun, PF]; ring
        have hErr : Integrable (fun X : ParticleConfig d n => βs k / 2 *
            |PFr s b v r (empiricalProb X : Measure (OneParticle d)) -
              PF s b v (empiricalProb X : Measure (OneParticle d))|) ν := by
          refine ((hPFri.const_mul (βs k / 2)).sub hβPF).abs.congr
            (Eventually.of_forall fun X => ?_)
          simp only [Pi.sub_apply]
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        have hΦT : Integrable (fun X => Φ (empiricalProb X) * T X) ν :=
          hTint.bdd_mul (c := 1) (hΦc.comp hemp).aestronglyMeasurable
            (Eventually.of_forall fun X => by
              rw [Real.norm_of_nonneg (hΦ0 _)]; exact hΦ1 _)
        -- pointwise lower bound
        have hpt : ∀ X : ParticleConfig d n,
            -(σ * (Φ (empiricalProb X) * T X)) - η / 2 - |β - βs k| * Bp / 2 -
              βs k / 2 * |PFr s b v r (empiricalProb X : Measure (OneParticle d)) -
                PF s b v (empiricalProb X : Measure (OneParticle d))| ≤ FB (empiricalProb X) := by
          intro X
          set μX := (empiricalProb X : Measure (OneParticle d))
          set Wl := ∫ x, wl x ∂μX
          set Wk := ∫ x, w k x ∂μX
          set Ix := ∫ x, ⟪v x, gradient (Vs k) x⟫ ∂μX
          set Dx := ∫ x, divergence v x ∂μX
          set Q := PF s b v μX
          set Qr := PFr s b v r μX
          have hT : T X = Dx - Ix - βs k / 2 * Q := rfl
          have hWI : 0 ≤ σ * (Wk - Ix) := by
            simp only [Wk, Ix, μX, integral_empirical hn]
            rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
            have := hwk k (ParticlePosition X i)
            linarith
          have hWW : |Wl - Wk| ≤ η / 2 := by
            simp only [Wl, Wk, μX, integral_empirical hn]
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hnr)]
            calc (n : ℝ)⁻¹ * |∑ i : Fin n, (wl (ParticlePosition X i) - w k (ParticlePosition X i))|
                ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, η / 2 := by
                  gcongr
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                  rw [abs_sub_comm]; exact hwk' _
              _ = η / 2 := by simp; field_simp
          have hQr : |Qr| ≤ Bp := abs_PFr_le hs hb.le hvL hL.le hr _
          have hFB : FB (empiricalProb X) = Φ (empiricalProb X) *
              (σ * (Wl - Dx + β / 2 * Qr)) := rfl
          rw [hFB]
          set R := σ * (Wl - Wk) + σ * ((β - βs k) / 2 * Qr + βs k / 2 * (Qr - Q))
          have hdecomp : σ * (Wl - Dx + β / 2 * Qr) = σ * (Wk - Ix) - σ * T X + R := by
            rw [hT]; ring
          have hR : -(η / 2 + |β - βs k| * Bp / 2 + βs k / 2 * |Qr - Q|) ≤ R := by
            have h1 : |σ * (Wl - Wk)| ≤ η / 2 := by rw [abs_mul, hσ, one_mul]; exact hWW
            have h2 : |σ * ((β - βs k) / 2 * Qr)| ≤ |β - βs k| * Bp / 2 := by
              rw [abs_mul, hσ, one_mul, abs_mul, abs_div, abs_two]
              have := mul_le_mul_of_nonneg_left hQr (abs_nonneg (β - βs k))
              linarith
            have h3 : |σ * (βs k / 2 * (Qr - Q))| ≤ βs k / 2 * |Qr - Q| := by
              rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (by positivity)]
            have e : R = σ * (Wl - Wk) + σ * ((β - βs k) / 2 * Qr) +
                σ * (βs k / 2 * (Qr - Q)) := by ring
            rw [e]
            linarith [neg_abs_le (σ * (Wl - Wk)), neg_abs_le (σ * ((β - βs k) / 2 * Qr)),
              neg_abs_le (σ * (βs k / 2 * (Qr - Q)))]
          rw [hdecomp]
          have hΦ0X := hΦ0 (empiricalProb X)
          have hΦ1X := hΦ1 (empiricalProb X)
          have hS : 0 ≤ η / 2 + |β - βs k| * Bp / 2 + βs k / 2 * |Qr - Q| := by positivity
          have hm1 : 0 ≤ Φ (empiricalProb X) * (σ * (Wk - Ix)) := mul_nonneg hΦ0X hWI
          have hm2 : -(η / 2 + |β - βs k| * Bp / 2 + βs k / 2 * |Qr - Q|) ≤
              Φ (empiricalProb X) * R := by
            have := mul_le_mul_of_nonneg_left hR hΦ0X
            have h' : Φ (empiricalProb X) * (η / 2 + |β - βs k| * Bp / 2 + βs k / 2 * |Qr - Q|)
                ≤ η / 2 + |β - βs k| * Bp / 2 + βs k / 2 * |Qr - Q| :=
              mul_le_of_le_one_left hS hΦ1X
            linarith
          have : Φ (empiricalProb X) * (σ * (Wk - Ix) - σ * T X + R) =
              Φ (empiricalProb X) * (σ * (Wk - Ix)) - σ * (Φ (empiricalProb X) * T X) +
                Φ (empiricalProb X) * R := by ring
          rw [this]
          linarith
        -- integrate
        have i1 : Integrable (fun X => -(σ * (Φ (empiricalProb X) * T X))) ν :=
          (hΦT.const_mul σ).neg
        have i2 : Integrable (fun X => -(σ * (Φ (empiricalProb X) * T X)) - η / 2) ν :=
          i1.sub (integrable_const _)
        have i3 : Integrable (fun X => -(σ * (Φ (empiricalProb X) * T X)) - η / 2 -
            |β - βs k| * Bp / 2) ν := i2.sub (integrable_const _)
        have hrhs : Integrable (fun X : ParticleConfig d n =>
            -(σ * (Φ (empiricalProb X) * T X)) - η / 2 - |β - βs k| * Bp / 2 -
              βs k / 2 * |PFr s b v r (empiricalProb X : Measure (OneParticle d)) -
                PF s b v (empiricalProb X : Measure (OneParticle d))|) ν := i3.sub hErr
        have hmono := integral_mono hrhs (FB.integrable _ |>.comp_measurable
          hemp.measurable |> fun h => by exact h) hpt
        -- evaluate the integral of the lower bound
        have hint_eq : ∫ X, (-(σ * (Φ (empiricalProb X) * T X)) - η / 2 - |β - βs k| * Bp / 2 -
              βs k / 2 * |PFr s b v r (empiricalProb X : Measure (OneParticle d)) -
                PF s b v (empiricalProb X : Measure (OneParticle d))|) ∂ν =
            -(σ * ∫ X, Φ (empiricalProb X) * T X ∂ν) - η / 2 - |β - βs k| * Bp / 2 -
              ∫ X, βs k / 2 * |PFr s b v r (empiricalProb X : Measure (OneParticle d)) -
                PF s b v (empiricalProb X : Measure (OneParticle d))| ∂ν := by
          rw [integral_sub i3 hErr, integral_sub i2 (integrable_const _),
            integral_sub i1 (integrable_const _), integral_neg, integral_const_mul,
            integral_const, integral_const]
          simp
        -- the finite-`N` error
        have hT1 : σ * ∫ X, Φ (empiricalProb X) * T X ∂ν ≤
            Mv / Real.sqrt n * (LΦ + 1 + 𝓔) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hσ, one_mul]; exact hTbd
        -- the diagonal error, from `eq:eumoment`
        have hEM := hC n hN2 (βs k) (hβs k).1 (hβs k).2 (Vs k) (hVs k) (hH k) (hrad k) (h0 k)
          (f k) (hf k) (hfc k)
        rw [hf1 k, mul_one] at hEM
        have hPE := pairErr_le (t := t₀) hn hs hb hβk0 hst.le (hVs k).continuous
          (hf k).continuous.measurable hvL hL.le hr (V := Vs k) (f := f k)
        have hT2 : ∫ X, βs k / 2 * |PFr s b v r (empiricalProb X : Measure (OneParticle d)) -
              PF s b v (empiricalProb X : Measure (OneParticle d))| ∂ν ≤
            (1 / 2) * c * C' * (𝓔 + (Lam + βs k)) := by
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => by positivity)
            hErr.1]
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          calc ∫⁻ X, ENNReal.ofReal (βs k / 2 *
                |PFr s b v r (empiricalProb X : Measure (OneParticle d)) -
                  PF s b v (empiricalProb X : Measure (OneParticle d))|) ∂ν
              = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (βs k) * ∫⁻ X, ENNReal.ofReal
                  |PF s b v (empiricalProb X : Measure (OneParticle d)) -
                    PFr s b v r (empiricalProb X : Measure (OneParticle d))| ∂ν) := by
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                refine lintegral_congr fun X => ?_
                rw [abs_sub_comm, ← ENNReal.ofReal_mul hβk0, ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
            _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal c * ENNReal.ofReal
                  (C * (𝓔 + (Lam + βs k)))) := by
                refine mul_le_mul' le_rfl ?_
                exact hPE.trans (mul_le_mul' le_rfl hEM)
            _ ≤ ENNReal.ofReal ((1 / 2) * c * C' * (𝓔 + (Lam + βs k))) := by
                rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by norm_num)]
                refine ENNReal.ofReal_le_ofReal ?_
                have h3 : 0 ≤ 𝓔 + (Lam + βs k) := by linarith
                have := mul_le_mul_of_nonneg_right (le_max_left C 0) h3
                have h4 : 0 ≤ 1 / 2 * c := by positivity
                have h5 := mul_le_mul_of_nonneg_left this h4
                rw [← hC'] at h5
                linarith
        have hβk : Lam + βs k ≤ Lam + β + |βs k - β| := by
          have := le_abs_self (βs k - β); linarith
        have hT3 : (1 / 2) * c * C' * (𝓔 + (Lam + βs k)) ≤
            E1 + (1 / 2) * c * C' * (𝓔 + |βs k - β|) := by
          rw [hE1]
          have h5 : 0 ≤ 1 / 2 * c * C' := by positivity
          have h6 := mul_le_mul_of_nonneg_left hβk h5
          linarith
        have hfinal : ∫ X, FB (empiricalProb X) ∂ν =
            ∫ X, FB (empiricalProb X) ∂(testLaw d (N k) s b (βs k) (Vs k) (f k)) := rfl
        rw [← hfinal]
        linarith
      have h := ge_of_tendsto hlim hak
      have e : ∫ μ, FB μ ∂Θ = ∫ μ, Φ μ * Gr μ ∂Θ := rfl
      linarith
    -- Step 2
    have hstep2 : ∫ μ, Φ μ * Gr μ ∂Θ - β / 2 * c * Eth ≤
        ∫ μ, Φ μ * Kfun s b β v σ wl (μ : Measure (OneParticle d)) ∂Θ := by
      have hKeq : ∀ μ : ProbabilityMeasure (OneParticle d),
          Φ μ * Kfun s b β v σ wl (μ : Measure (OneParticle d)) = Φ μ * Gr μ -
            σ * (β / 2) * (Φ μ * (PFr s b v r μ - PF s b v μ)) := by
        intro μ; simp only [Kfun, hGrdef]; ring
      have hFBint : Integrable (fun μ => Φ μ * Gr μ) Θ := FB.integrable Θ
      rcases hβ0.lt_or_eq with hβ | hβ
      · have hPFi := integrable_PF hs hb hst hvcont hvL hL (hEfin hβ) (Θ := Θ)
        have hPFri : Integrable (fun μ : ProbabilityMeasure (OneParticle d) =>
            PFr s b v r (μ : Measure (OneParticle d))) Θ :=
          Integrable.of_bound (continuous_PFr hs hb.le hvcont hvL hL.le hr).aestronglyMeasurable
            Bp (Eventually.of_forall fun μ => by
              rw [Real.norm_eq_abs]; exact abs_PFr_le hs hb.le hvL hL.le hr _)
        have hdiff : Integrable (fun μ : ProbabilityMeasure (OneParticle d) =>
            Φ μ * (PFr s b v r μ - PF s b v μ)) Θ :=
          (hPFri.sub hPFi).bdd_mul (c := 1) hΦc.aestronglyMeasurable
            (Eventually.of_forall fun μ => by rw [Real.norm_of_nonneg (hΦ0 μ)]; exact hΦ1 μ)
        rw [integral_congr_ae (Eventually.of_forall hKeq), integral_sub hFBint
          (hdiff.const_mul _), integral_const_mul]
        have habs : |∫ μ, Φ μ * (PFr s b v r μ - PF s b v μ) ∂Θ| ≤ c * Eth := by
          refine (abs_integral_le_integral_abs).trans ?_
          refine (integral_mono hdiff.abs ((hPFri.sub hPFi).abs) fun μ => ?_).trans ?_
          · simp only
            rw [abs_mul, abs_of_nonneg (hΦ0 μ)]
            exact mul_le_of_le_one_left (abs_nonneg _) (hΦ1 μ)
          · have := integral_abs_PF_sub_PFr_le hs hb hst hvcont hvL hL (hEfin hβ) hr (Θ := Θ)
            refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun μ => ?_)) this
            simp only [Pi.sub_apply]; exact abs_sub_comm _ _
        have hσβ : σ * (β / 2) * ∫ μ, Φ μ * (PFr s b v r μ - PF s b v μ) ∂Θ ≤ β / 2 * c * Eth := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg (by positivity), mul_assoc]
          exact mul_le_mul_of_nonneg_left habs (by positivity)
        linarith
      · subst hβ
        have : ∀ μ : ProbabilityMeasure (OneParticle d),
            Φ μ * Kfun s b 0 v σ wl (μ : Measure (OneParticle d)) = Φ μ * Gr μ := by
          intro μ; rw [hKeq μ]; ring
        rw [integral_congr_ae (Eventually.of_forall this)]
        simp
    have : r ^ α * ((1 / 2) * (b * s * L) * C' * (Lam + β) + β / 2 * (b * s * L) * Eth) =
        E1 + β / 2 * c * Eth := by rw [hE1, hcdef]; ring
    rw [this]
    linarith
  -- let the cutoff radius tend to zero
  have hr0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto).comp hr0
    rwa [Real.zero_rpow hα0.ne'] at this
  have hlim : Tendsto (fun m : ℕ => -((1 / ((m : ℝ) + 1)) ^ α *
      ((1 / 2) * (b * s * L) * C' * (Lam + β) + β / 2 * (b * s * L) * Eth))) atTop (𝓝 0) := by
    have := (hpow.mul_const ((1 / 2) * (b * s * L) * C' * (Lam + β) +
      β / 2 * (b * s * L) * Eth)).neg
    simpa using this
  exact le_of_tendsto' hlim fun (m : ℕ) => hclaim (1 / ((m : ℝ) + 1)) (by positivity)

end Limit

end RieszPoincare.EuclidLimFirst
