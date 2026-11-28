import RieszPoincare.Providers.WholeMain.Interfaces
import RieszPoincare.Providers.WholeTail.WeightedForceProof
import RieszPoincare.Providers.EuclidMacro.WellBounds

set_option autoImplicit false

/-!
# `sec:closeeu#confinement-tail-under-nu` (source L3351–L3356)

From the proved `prop:whole-tail` on `C_c^∞` tests (`wholeTailCore`), through the smooth
`eq:wellbounds` (`smoothWell_of_wellAssumptions`): with the `a > 0` of `prop:whole-tail`,

* `ν_N(A > T) ≤ C/T` for large `N` (Markov on `E[f² log(W/N)] ≤ aC(E f² + ℰ f)`), and
* `ν_N((Ω_N^N)^c) ≤ (C' + a⁻¹ log N)/R_N → 0` (Markov on `E[f² max_i ⟨xᵢ⟩]`, `R_N ≥ log²(N+2)`),

which is the content of `prop:whole-tail#log-max-consequences` as used at L3351–L3354.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeMain

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.WholeTail
open RieszPoincare.EuclidMacro (smoothWell_of_wellAssumptions wellGradConst)

variable {d : ℕ}

theorem measurable_logMax {N : ℕ} (a : ℝ) :
    Measurable (logMax (d := d) (N := N) a) := by
  unfold logMax
  exact measurable_const.mul
    (Real.measurable_log.comp ((contDiff_softmaxNorm a).continuous.measurable.div_const _))

theorem measurable_maxRadius {N : ℕ} :
    Measurable fun X : ParticleConfig d N => ⨆ i, radii X i :=
  Measurable.iSup fun i => (contDiff_radius i).continuous.measurable

/-- Markov's inequality for `ν = g² P`. -/
theorem testMeasure_markov {N : ℕ} {P : Measure (ParticleConfig d N)}
    {g h : ParticleConfig d N → ℝ} (hg : Measurable g) (hh : Measurable h) (t : ℝ) :
    ENNReal.ofReal t * testMeasure P g {X | ENNReal.ofReal t ≤ ENNReal.ofReal (h X)} ≤
      ∫⁻ X, ENNReal.ofReal (g X ^ 2 * h X) ∂P := by
  have hm := mul_meas_ge_le_lintegral₀ (μ := testMeasure P g)
    (f := fun X => ENNReal.ofReal (h X)) (ENNReal.measurable_ofReal.comp hh).aemeasurable
    (ENNReal.ofReal t)
  refine hm.trans (le_of_eq ?_)
  have h1 : Measurable fun X => ENNReal.ofReal (g X ^ 2) :=
    ENNReal.measurable_ofReal.comp (hg.pow_const 2)
  have h2 : Measurable fun X => ENNReal.ofReal (h X) := ENNReal.measurable_ofReal.comp hh
  rw [testMeasure, lintegral_withDensity_eq_lintegral_mul _ h1 h2]
  congr 1; funext X
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]

theorem le_maxRadius_of_notMem_inBox {N : ℕ} {X : ParticleConfig d N} (hX : X ∉ inBox d N) :
    (bulkRadius N : ℝ) ≤ ⨆ i, radii X i := by
  simp only [inBox, openCube, Set.mem_ofPred_eq, not_forall, not_lt] at hX
  obtain ⟨i, k, hk⟩ := hX
  have h1 : |ParticlePosition X i k| ≤ ‖ParticlePosition X i‖ := by
    have := PiLp.norm_apply_le (ParticlePosition X i) k
    rwa [Real.norm_eq_abs] at this
  have h2 : ‖ParticlePosition X i‖ ≤ radii X i := by
    unfold radii bracket
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h3 : radii X i ≤ ⨆ j, radii X j := le_ciSup (Set.finite_range _).bddAbove i
  linarith

/-- `(A + B log n)/R_n → 0` for `R_n = 1 + ⌈log²(n+2)⌉`. -/
theorem tendsto_div_bulkRadius {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => (A + B * Real.log n) / (bulkRadius n : ℝ)) atTop (𝓝 0) := by
  set L : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 2) with hL
  have hLtop : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hLinv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hLtop
  have hup : Tendsto (fun n => A * (L n)⁻¹ ^ 2 + B * (L n)⁻¹) atTop (𝓝 0) := by
    have := ((hLinv.pow 2).const_mul A).add (hLinv.const_mul B)
    rwa [show A * (0 : ℝ) ^ 2 + B * 0 = 0 by ring] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn'
    have hR : (0 : ℝ) < bulkRadius n := by unfold bulkRadius; positivity
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn'
    have hL0 : 0 < L n := Real.log_pos (by linarith)
    have hlogL : Real.log n ≤ L n :=
      Real.log_le_log (by linarith) (by linarith)
    have hR : L n ^ 2 ≤ (bulkRadius n : ℝ) := by
      unfold bulkRadius
      push_cast
      have := Nat.le_ceil (Real.log ((n : ℝ) + 2) ^ 2)
      simp only [hL]
      linarith
    have hL2 : 0 < L n ^ 2 := by positivity
    calc (A + B * Real.log n) / (bulkRadius n : ℝ) ≤ (A + B * L n) / (L n ^ 2) := by
          apply div_le_div₀ (by positivity) (by nlinarith) hL2 hR
      _ = A * (L n)⁻¹ ^ 2 + B * (L n)⁻¹ := by field_simp

/-- **Node `sec:closeeu#confinement-tail-under-nu`** (L3351–L3356). -/
theorem confinementTail : ConfinementTailStmt := by
  intro d s b B lam Lam C₀ hP
  obtain ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ := hP
  set Λ' := max Lam (wellGradConst lam Lam C₀) with hΛ'
  obtain ⟨a, C, ha, hWT⟩ := wholeTailCore d s b (max B 0) lam (lam + C₀) Λ'
    ⟨hd, hs1, hs2, hb, le_max_right _ _, hlam⟩
  set m := max C 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  refine ⟨a, 2 * m, ha, ?_⟩
  intro N βs Vs g hseq hwell
  obtain ⟨hmono, hN2, hβ, hg, hnorm, hE⟩ := hseq
  have hT : ∀ k,
      (∫⁻ X, ENNReal.ofReal (g k X ^ 2 * Real.log (softmaxNorm a (radii X) / (N k)))
          ∂wholeLaw d (N k) s b (βs k) (Vs k)
        ≤ ENNReal.ofReal (a * (C * (∫ X, g k X ^ 2 ∂wholeLaw d (N k) s b (βs k) (Vs k) +
            PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k))))) ∧
      (∫⁻ X, ENNReal.ofReal (g k X ^ 2 * ⨆ i, radii X i) ∂wholeLaw d (N k) s b (βs k) (Vs k)
        ≤ ENNReal.ofReal (C * (∫ X, g k X ^ 2 ∂wholeLaw d (N k) s b (βs k) (Vs k) +
            PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)) +
          a⁻¹ * Real.log (N k) * ∫ X, g k X ^ 2 ∂wholeLaw d (N k) s b (βs k) (Vs k))) := by
    intro k
    have hSW := smoothWell_of_wellAssumptions (hwell k).1.1 hlam hLam hC₀ (hwell k).1.2.1
      (hwell k).1.2.2 (hwell k).2
    have h := hWT (N k) (hN2 k) (βs k) (hβ k).1 ((hβ k).2.trans (le_max_left _ _)) (Vs k) hSW
      (g k) (hg k).1 (hg k).2
    have hc : βs k * b * s = s * b * βs k := by ring
    simp only [hc] at h
    exact ⟨h.2.1, h.2.2⟩
  have hEnn : ∀ k, 0 ≤ PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k) :=
    fun k => integral_nonneg fun X => sq_nonneg _
  have hEv : ∀ᶠ k in atTop, PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k) ≤ 1 :=
    hE.eventually (Iic_mem_nhds one_pos)
  have hCrhs : ∀ k, PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k) ≤ 1 →
      C * (∫ X, g k X ^ 2 ∂wholeLaw d (N k) s b (βs k) (Vs k) +
        PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)) ≤ 2 * m := by
    intro k hk
    rw [hnorm k]
    have h1 := hEnn k
    calc C * (1 + PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k))
        ≤ m * (1 + PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ m * 2 := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ = 2 * m := by ring
  have hgm : ∀ k, Measurable (g k) := fun k => (hg k).1.continuous.measurable
  constructor
  · -- `ν(A > T) ≤ 2m/T`
    intro T hT0
    filter_upwards [hEv] with k hk
    set ν := testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
    have hsub : {X : ParticleConfig d (N k) | T < logMax a X} ⊆
        {X | ENNReal.ofReal (a * T) ≤
          ENNReal.ofReal (Real.log (softmaxNorm a (radii X) / (N k)))} := by
      intro X hX
      simp only [Set.mem_ofPred_eq, logMax] at hX ⊢
      exact ENNReal.ofReal_le_ofReal ((lt_inv_mul_iff₀ ha).1 hX).le
    have hmeas : Measurable fun X : ParticleConfig d (N k) =>
        Real.log (softmaxNorm a (radii X) / (N k)) :=
      Real.measurable_log.comp ((contDiff_softmaxNorm a).continuous.measurable.div_const _)
    have hmk := testMeasure_markov (P := wholeLaw d (N k) s b (βs k) (Vs k)) (hgm k) hmeas
      (a * T)
    have hchain : ENNReal.ofReal (a * T) * ν {X | T < logMax a X} ≤
        ENNReal.ofReal (a * (2 * m)) :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmk.trans ((hT k).1.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hCrhs k hk) ha.le))))
    have haT : 0 < a * T := mul_pos ha hT0
    rw [show 2 * m / T = a * (2 * m) / (a * T) by field_simp, ENNReal.ofReal_div_of_pos haT,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 haT).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hchain
  · -- `ν((Ω_N^N)^c) → 0`
    have hNtop : Tendsto N atTop atTop := hmono.tendsto_atTop
    have hr := (tendsto_div_bulkRadius (A := 2 * m) (B := a⁻¹) (by positivity)
      (inv_nonneg.2 ha.le)).comp hNtop
    have hr' : Tendsto (fun k => ENNReal.ofReal ((2 * m + a⁻¹ * Real.log (N k)) /
        (bulkRadius (N k) : ℝ))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp hr
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr'
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hEv] with k hk
    set ν := testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
    have hR0 : (0 : ℝ) < bulkRadius (N k) := by unfold bulkRadius; positivity
    have hsub : (inBox d (N k))ᶜ ⊆ {X | ENNReal.ofReal (bulkRadius (N k) : ℝ) ≤
        ENNReal.ofReal (⨆ i, radii X i)} := fun X hX =>
      ENNReal.ofReal_le_ofReal (le_maxRadius_of_notMem_inBox hX)
    have hmk := testMeasure_markov (P := wholeLaw d (N k) s b (βs k) (Vs k)) (hgm k)
      measurable_maxRadius (bulkRadius (N k) : ℝ)
    have hbound := (hT k).2
    rw [hnorm k, mul_one] at hbound
    have hchain : ENNReal.ofReal (bulkRadius (N k) : ℝ) * ν (inBox d (N k))ᶜ ≤
        ENNReal.ofReal (2 * m + a⁻¹ * Real.log (N k)) := by
      refine (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmk.trans (hbound.trans
        (ENNReal.ofReal_le_ofReal ?_)))
      have := hCrhs k hk
      rw [hnorm k] at this
      linarith
    rw [ENNReal.ofReal_div_of_pos hR0, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hR0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hchain

end RieszPoincare.Providers.WholeMain
