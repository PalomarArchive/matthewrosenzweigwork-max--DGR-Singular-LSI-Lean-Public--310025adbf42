module

public import RieszPoincare.Providers.SmoothCase.Bad

@[expose] public section

set_option autoImplicit false

/-!
# `eq:bad` (source L290–L336), conditional only on the centered assertion of `prop:periodic-bulk`

`eqBad_of_bulk : PeriodicBulkCentered → EqBadStmt`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase

open RieszPoincare.Providers.PeriodicBulk

/-- **`eq:bad`** from the centered assertion of `prop:periodic-bulk` (via `eq:bulk`), the audited
fixed-`N` gap (`sec:reduction#fixed-N-gap`), `eq:labeled-failing-tests`,
`sec:reduction#centering-calculation`, `eq:mass-on-overcrowding` and
`eq:bad#square-symmetrization` with `ε = N^{-2}`. -/
theorem eqBad_of_bulk (hB : PeriodicBulkCentered) : EqBadStmt := by
  intro d hd s a B L κ α hs hsd ha hL
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set D := densBound d L with hDdef
  have hD := densBound_nonneg d hL
  obtain ⟨K₀, M₀, hKM⟩ := hB d hd s ((d + s) / 2) a B (Real.exp (-D)) (Real.exp D) hs0 hs
    (by linarith) (by linarith) ha (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))
  refine ⟨K₀, M₀, fun K hK M hM hno => ?_⟩
  obtain ⟨hsmall, C', hC'0, hcent⟩ := hKM K hK M hM
  have hgev : ∀ x, RieszKernel d s a 0 (-x) = RieszKernel d s a 0 x :=
    (TorusKernel.rieszKernel_facts d hd s a hs hsd ha).2.2.1
  -- `sec:reduction#smooth-density-bounds`
  have hq : ∀ {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ},
      SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
      Measurable (fun x => Real.exp (b x)) ∧
        ∀ x, Real.exp (-D) ≤ Real.exp (b x) ∧ Real.exp (b x) ≤ Real.exp D := by
    intro b b₁ b₂ b₃ c₀ h
    obtain ⟨hbm, hbb⟩ := smoothRef_bounds hL h
    exact ⟨hbm.exp, fun x => ⟨Real.exp_le_exp.mpr (hbb x).1, Real.exp_le_exp.mpr (hbb x).2⟩⟩
  -- `sec:reduction#fixed-N-gap`
  have hfix := fun n : ℕ => PeriodicBulk.Assembly.periodic_bulk_fixedN hd hs0 hsd ha n B
    (Real.exp (-D)) (Real.exp D) (Real.exp_pos _)
  choose Cf hCf0 hCf using hfix
  set Cmax : ℕ → ℝ := fun k => ((k : ℝ) + 1) + ∑ n ∈ Finset.range (k + 1), Cf n with hCmax
  have hsum0 : ∀ k, 0 ≤ ∑ n ∈ Finset.range (k + 1), Cf n :=
    fun k => Finset.sum_nonneg fun n _ => hCf0 n
  have hCmax_ge : ∀ k n, n ≤ k → Cf n ≤ Cmax k := fun k n hnk => by
    have := Finset.single_le_sum (f := Cf) (fun i _ => hCf0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp only [hCmax]
    linarith
  have hCmax_pos : ∀ k : ℕ, (k : ℝ) + 1 ≤ Cmax k := fun k => by
    simp only [hCmax]; linarith [hsum0 k]
  rw [smoothGap_iff] at hno
  -- `eq:labeled-failing-tests`: failure forces `N → ∞`
  have hex : ∀ k : ℕ, ∃ (n : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
      (f : Configuration d n → ℝ),
      k < n ∧ 2 ≤ n ∧ 0 ≤ β ∧ β ≤ B ∧ SmoothRef d s L κ α b b₁ b₂ b₃ c₀ ∧
        f ∈ SmoothCore d n ∧
        Cmax k * energy f (smoothLaw d s a n β b) < variance f (smoothLaw d s a n β b) := by
    intro k
    by_contra hk
    apply hno
    refine ⟨Cmax k, by linarith [hCmax_pos k], fun n hn β hβ hβB b b₁ b₂ b₃ c₀ hr f hf => ?_⟩
    by_contra hlt
    push_neg at hlt
    rcases le_or_gt n k with hnk | hnk
    · obtain ⟨hqm, hqb⟩ := hq hr
      have h1 : variance f (smoothLaw d s a n β b) ≤ Cf n * energy f (smoothLaw d s a n β b) :=
        hCf n β hβ hβB _ hqm (ae_of_all _ hqb) f hf
      have hE : 0 ≤ energy f (smoothLaw d s a n β b) := integral_nonneg fun X => sq_nonneg _
      have : Cf n * energy f (smoothLaw d s a n β b) ≤ Cmax k * energy f (smoothLaw d s a n β b) :=
        mul_le_mul_of_nonneg_right (hCmax_ge k n hnk) hE
      linarith
    · exact hk ⟨n, β, b, b₁, b₂, b₃, c₀, f, hnk, hn, hβ, hβB, hr, hf, hlt⟩
  choose N β b b₁ b₂ b₃ c₀ f hkN hN2 hβ0 hβB href hf hlt using hex
  have hPprob : ∀ k, IsProbabilityMeasure (smoothLaw d s a (N k) (β k) (b k)) :=
    fun k => smoothLaw_isProbability hd hs hsd ha (hβ0 k) (href k).1
  have hE0 : ∀ k, 0 ≤ energy (f k) (smoothLaw d s a (N k) (β k) (b k)) :=
    fun k => integral_nonneg fun X => sq_nonneg _
  have hVpos : ∀ k, 0 < variance (f k) (smoothLaw d s a (N k) (β k) (b k)) := fun k =>
    lt_of_le_of_lt (mul_nonneg (by linarith [hCmax_pos k]) (hE0 k)) (hlt k)
  -- the normalized centered tests `v_N`
  set v : ∀ k, Configuration d (N k) → ℝ := fun k => normalizedTest (f k)
    (∫ Y, f k Y ∂(smoothLaw d s a (N k) (β k) (b k)))
    (variance (f k) (smoothLaw d s a (N k) (β k) (b k))) with hvdef
  have hv : ∀ k, v k ∈ SmoothCore d (N k) := fun k => normalizedTest_mem_smoothCore (hf k) _ _
  have hvp : ∀ k, ∫ X, v k X ∂(smoothLaw d s a (N k) (β k) (b k)) = 0 ∧
      ∫ X, v k X ^ 2 ∂(smoothLaw d s a (N k) (β k) (b k)) = 1 ∧
      energy (v k) (smoothLaw d s a (N k) (β k) (b k)) =
        energy (f k) (smoothLaw d s a (N k) (β k) (b k)) /
          variance (f k) (smoothLaw d s a (N k) (β k) (b k)) :=
    fun k => @normalizedTest_props d (N k) (f k) (hf k) _ (hPprob k) (hVpos k)
  have hEv : Tendsto (fun k => energy (v k) (smoothLaw d s a (N k) (β k) (b k))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun X => sq_nonneg _) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [(hvp k).2.2, div_le_div_iff₀ (hVpos k) (by positivity), one_mul]
    have h1 := hlt k
    have h2 : ((k : ℝ) + 1) * energy (f k) (smoothLaw d s a (N k) (β k) (b k)) ≤
        Cmax k * energy (f k) (smoothLaw d s a (N k) (β k) (b k)) :=
      mul_le_mul_of_nonneg_right (hCmax_pos k) (hE0 k)
    linarith
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono (fun k => (hkN k).le) tendsto_id
  -- `eq:bulk`: `P(𝒢_N^c) → 0`
  have hPc : Tendsto (fun k => (smoothLaw d s a (N k) (β k) (b k)).real
      (goodSet d s K M ((d + s) / 2) (N k))ᶜ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsmall (ε / 2) (half_pos hε)
    obtain ⟨k₀, hk₀⟩ := tendsto_atTop.mp hNt N₀ |>.exists_forall_of_atTop
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨hqm, hqb⟩ := hq (href k)
    have h := hN₀ (N k) (hk₀ k hk) (hN2 k) (β k) (hβ0 k) (hβB k) _ hqm (href k).1
      (ae_of_all _ hqb)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  have hp : Tendsto (fun k => (smoothLaw d s a (N k) (β k) (b k)).real
      (goodSet d s K M ((d + s) / 2) (N k))) atTop (𝓝 1) := by
    have e : ∀ k, (smoothLaw d s a (N k) (β k) (b k)).real
        (goodSet d s K M ((d + s) / 2) (N k)) = 1 - (smoothLaw d s a (N k) (β k) (b k)).real
        (goodSet d s K M ((d + s) / 2) (N k))ᶜ := fun k => by
      rw [measureReal_compl (measurableSet_goodSet _ _ _ _ _), probReal_univ]
      ring
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hPc
  -- `eq:mass-on-overcrowding` via the centering calculation
  have hGv : Tendsto (fun k => ∫ X in goodSet d s K M ((d + s) / 2) (N k), v k X ^ 2
      ∂(smoothLaw d s a (N k) (β k) (b k))) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k => C' * energy (v k) (smoothLaw d s a (N k) (β k) (b k)) +
        (1 - (smoothLaw d s a (N k) (β k) (b k)).real (goodSet d s K M ((d + s) / 2) (N k))) /
          (smoothLaw d s a (N k) (β k) (b k)).real (goodSet d s K M ((d + s) / 2) (N k)))
        atTop (𝓝 0) := by
      have := (hEv.const_mul C').add (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div hp
        one_ne_zero)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun k => setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun X => sq_nonneg _)) ?_ hbound
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hpk
    have hcs := setIntegral_sq_le_centered (μ := smoothLaw d s a (N k) (β k) (b k))
      (measurableSet_goodSet (d := d) s K M ((d + s) / 2) (N k))
      (Integrable.of_bound (Mollify.smoothCore_bounded (hv k)).1.aestronglyMeasurable
        (Mollify.smoothCore_bounded (hv k)).2.choose
        (ae_of_all _ fun X => by
          rw [Real.norm_eq_abs]; exact (Mollify.smoothCore_bounded (hv k)).2.choose_spec X))
      (integrable_sq_of_smoothCore (hv k) _) (hvp k).1 (hvp k).2.1 hpk
    obtain ⟨hqm, hqb⟩ := hq (href k)
    have hc := hcent (N k) (hN2 k) (β k) (hβ0 k) (hβB k) _ hqm (href k).1 (ae_of_all _ hqb)
      (v k) (hv k)
    linarith
  have hmass : Tendsto (fun k => ∫ X in (goodSet d s K M ((d + s) / 2) (N k))ᶜ, v k X ^ 2
      ∂(smoothLaw d s a (N k) (β k) (b k))) atTop (𝓝 1) := by
    have e : ∀ k, ∫ X in (goodSet d s K M ((d + s) / 2) (N k))ᶜ, v k X ^ 2
        ∂(smoothLaw d s a (N k) (β k) (b k)) = 1 - ∫ X in goodSet d s K M ((d + s) / 2) (N k),
          v k X ^ 2 ∂(smoothLaw d s a (N k) (β k) (b k)) := fun k => by
      have := integral_add_compl (μ := smoothLaw d s a (N k) (β k) (b k))
        (measurableSet_goodSet (d := d) s K M ((d + s) / 2) (N k))
        (integrable_sq_of_smoothCore (hv k) _)
      rw [(hvp k).2.1] at this
      linarith
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hGv
  -- `eq:bad#square-symmetrization` with `ε = N^{-2}`
  set εs : ℕ → ℝ := fun k => ((N k : ℝ) ^ 2)⁻¹ with hεs
  have hεpos : ∀ k, 0 < εs k := fun k => by
    have : (0 : ℝ) < N k := by have := hN2 k; positivity
    positivity
  have hεt : Tendsto εs atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp hNt))
  refine ⟨N, β, b, b₁, b₂, b₃, c₀, fun k => symTest (εs k) (v k),
    ⟨hNt, hN2, fun k => ⟨hβ0 k, hβB k⟩, href,
      fun k => symTest_mem_smoothCore (hεpos k) (hv k),
      fun k σ X => symTest_relabel _ _ σ X, fun k X => symTest_nonneg _ _ X, fun k => ?_, ?_⟩, ?_⟩
  · -- `E_P[f_N²] = 1`
    have h := setIntegral_symTest_sq (g := RieszKernel d s a 0) (q := fun x => Real.exp (b k x))
      (β := β k) hgev (hεpos k).le (hv k) MeasurableSet.univ (fun σ X => by simp)
    simp only [Measure.restrict_univ] at h
    show ∫ X, symTest (εs k) (v k) X ^ 2 ∂(smoothLaw d s a (N k) (β k) (b k)) = 1
    rw [h, (hvp k).2.1, probReal_univ, mul_one, add_comm, div_self (by linarith [hεpos k])]
  · -- `E_P(f_N) → 0`
    refine squeeze_zero (fun k => integral_nonneg fun X => sq_nonneg _) (fun k => ?_) hEv
    exact energy_symTest_le hgev (hεpos k) (hv k)
  · -- `E_P[f_N² 1_{𝒢_N^c}] → 1`
    have e : ∀ k, ∫ X in (goodSet d s K M ((d + s) / 2) (N k))ᶜ, symTest (εs k) (v k) X ^ 2
        ∂(smoothLaw d s a (N k) (β k) (b k)) =
        (∫ X in (goodSet d s K M ((d + s) / 2) (N k))ᶜ, v k X ^ 2
          ∂(smoothLaw d s a (N k) (β k) (b k)) + εs k * (smoothLaw d s a (N k) (β k) (b k)).real
            (goodSet d s K M ((d + s) / 2) (N k))ᶜ) / (1 + εs k) := fun k =>
      setIntegral_symTest_sq hgev (hεpos k).le (hv k)
        (measurableSet_goodSet (d := d) s K M ((d + s) / 2) (N k)).compl
        (fun σ X => compl_goodSet_relabel s K M ((d + s) / 2) σ X)
    simp_rw [e]
    have := (hmass.add (hεt.mul hPc)).div ((tendsto_const_nhds (x := (1 : ℝ))).add hεt)
      (by norm_num)
    simp only [mul_zero, add_zero, div_one] at this
    exact this

end RieszPoincare.Providers.SmoothCase
