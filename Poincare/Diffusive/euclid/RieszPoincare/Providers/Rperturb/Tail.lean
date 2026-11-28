import RieszPoincare.Providers.Rperturb.Interfaces
import RieszPoincare.Providers.WholeMain.ConfinementTail

set_option autoImplicit false

/-!
# Input (ii): confinement tail under `ν_N` from `cor:Rperturb#confining-estimate`

`pConfinementTail_of_confining : PConfiningEstimateStmt → PConfinementTailStmt` (source L3351–L3356

integrated `WholeMain.confinementTail` (`WholeMain/ConfinementTail.lean` L103–L202, file sha256 4b67a5db8597e769197cbe2760304ac86fb4bdc444c52c300ba9474f8a9547a5) with ONLY these
changes: the theorem name/statement; the parameter destructuring (extra `L, α`); the audited
`wholeTailCore` replaced by the premise `hCE` (extra arguments `L α hL hα0 hα1 hsα`); and the
well conversion `smoothWell_of_wellAssumptions …` replaced by `perturbedTailWell_of_norm`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.Rperturb

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.WholeTail
open RieszPoincare.EuclidMacro (smoothWell_of_wellAssumptions wellGradConst)

variable {d : ℕ}

/-- A normalized smooth perturbed well is a `PerturbedTailWell` with the constants
`(λ, λ + C₀, max Λ L₀)` of the smooth `eq:wellbounds` (`smoothWell_of_wellAssumptions`). -/
theorem perturbedTailWell_of_norm {lam Lam C₀ L α : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) {V : OneParticle d → ℝ} (hV : PerturbedNormClass d lam Lam C₀ L α V) :
    PerturbedTailWell d lam (lam + C₀) (max Lam (wellGradConst lam Lam C₀)) L α V := by
  obtain ⟨V₀, w, ⟨h1, h2, h3⟩, h0, hw, -, rfl⟩ := hV
  exact ⟨V₀, w, smoothWell_of_wellAssumptions h1 hlam hLam hC₀ h2 h3 h0, hw, rfl⟩

/-- Input (ii) of `cor:Rperturb#smooth-background-extension` (`sec:closeeu#confinement-tail-under-nu`,
L3351–L3356) from `cor:Rperturb#confining-estimate`. -/
theorem pConfinementTail_of_confining (hCE : PConfiningEstimateStmt) : PConfinementTailStmt := by
  intro d s b B lam Lam C₀ L α hP
  obtain ⟨⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := hP
  set Λ' := max Lam (wellGradConst lam Lam C₀) with hΛ'
  obtain ⟨a, C, ha, hWT⟩ := hCE d s b (max B 0) lam (lam + C₀) Λ' L α
    ⟨hd, hs1, hs2, hb, le_max_right _ _, hlam⟩ hL hα0 hα1 hsα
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
    have hSW := perturbedTailWell_of_norm hlam hLam hC₀ (hwell k)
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

end RieszPoincare.Providers.Rperturb
