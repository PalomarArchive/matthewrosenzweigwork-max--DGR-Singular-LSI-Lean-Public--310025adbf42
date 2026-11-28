import RieszPoincare.Providers.PFixedScale.Interfaces
import RieszPoincare.Providers.PFixedScale.Exclusion
import RieszPoincare.Providers.PFixedScale.LawBound
import RieszPoincare.Providers.PConfining.Main
import RieszPoincare.Providers.Rperturb.Tail
import RieszPoincare.Providers.WholeFixed.Main
import RieszPoincare.Providers.EuclidMacro.FirstMoment

set_option autoImplicit false

/-!
# Assembly: `Rperturb.PFixedScaleExclusionStmt` from the four lanes

`pFixedScale_of_lanes : PGlobalShearMomentStmt → PAnnularRegularityStmt →
PLimitLogEquationStmt → PUniformDensityBoundStmt → PFixedScaleExclusionStmt`
(`sec:closeeu#fixed-scale-exclusion` L3357–L3363 run for `V = V₀ − b`, with the common density
bound of `cor:Rperturb#uniform-density-bound`).

Route (adapted from `WholeFixed.fixedScaleExclusion_of_macroEu` and
`EuclidMacroCore.macroEuCore_of_parts`; same root):
* `Kρ` from lane (d); the exclusion threshold is `max Kρ 0`.
* every subsequence has a further subsequence along which `ν_k(event) → 0`
  (`Filter.tendsto_of_subseq_tendsto`): split `V_k = V₀,k − w_k` (`PerturbedNormClass`),
  extract `β_k → β` and `V₀,k → V₀` (`WholeFixed.wells_subseq`); this gives `PMacroSetting`.
* first-moment bound `E_ν[⟨μ_N, ⟨x⟩⟩] ≤ C(1 + ℰ)` from the PROVED confining estimate
  `PConfining.pConfiningEstimate` (`pFirstMoment_bound`), hence tightness (proved
  `EuclidMacroCore.empiricalTightness`, used inside `tendsto_pairing_gt_of_lawLimits`).
* lane (a) at `t₀ = (s+1−α+d)/2` gives the sequence moment premise of lanes (b) and (c);
  for every subsequential law limit `Θ`: at `β > 0`, lane (b) gives the regularity premise of
  lane (c); lane (c) gives `μ = ρ dx` with the log
  equation; lane (d) gives `ρ ≤ Kρ`.  So `∫ φ dμ ≤ Kρ (2^{-j}+2δ)^d` for each cell test.
* the law-limit Markov bound and `tendsto_fixedScale_of_upper` conclude.

`pFirstMoment_bound` is copy-adapted from the same-root
`RieszPoincare/Providers/EuclidMacro/FirstMoment.lean` (sha256
2635ceb81fb21175117ede16f313db2935b786fb103bed5ff717ba1f4a378ec7), `firstMoment_bound`:
`wholeTailCore …` replaced by `PConfining.pConfiningEstimate … hL hα0 hα1 hsα`, the well
hypotheses by `PerturbedNormClass` and `smoothWell_of_wellAssumptions` by
`Rperturb.perturbedTailWell_of_norm`.  The moment block `hmom` is copy-adapted from
`EuclidMacroCore/Assembly.lean` (sha256 04dc962e…eb1d2), with `firstMoment_bound` replaced by
`pFirstMoment_bound`.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFixedScale

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.Rperturb RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore
open RieszPoincare.WholeTail RieszPoincare.Providers.WholeFixed

variable {d : ℕ}

/-- First-moment bound for normalised smooth perturbed wells (from the proved confining
estimate): `E_P[f² ⟨μ_N, ⟨x⟩⟩] ≤ C(E_P f² + ℰ_P f)`. -/
theorem pFirstMoment_bound {s b B lam Lam C₀ L α : ℝ}
    (hP : RperturbParams d s b lam Lam C₀ L α) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, PerturbedNormClass d lam Lam C₀ L α V →
      ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫⁻ X, ENNReal.ofReal (f X ^ 2 * empiricalPairing X bracket) ∂(macroLaw d N s b β V)
        ≤ ENNReal.ofReal (C * (∫ X, f X ^ 2 ∂(macroLaw d N s b β V)
            + PhysicalEnergy (macroLaw d N s b β V) f)) := by
  obtain ⟨⟨hd, hs, hsd, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := hP
  obtain ⟨a, C, ha, hcore⟩ :=
    RieszPoincare.Providers.PConfining.pConfiningEstimate d s b B lam (lam + C₀)
      (max Lam (wellGradConst lam Lam C₀)) L α ⟨hd, hs, hsd, hb, hB, hlam⟩ hL hα0 hα1 hsα
  refine ⟨C, fun N hN β hβ0 hβB V hV f hf hfc => ?_⟩
  obtain ⟨h1, -, -⟩ := hcore N hN β hβ0 hβB V (perturbedTailWell_of_norm hlam hLam hC₀ hV) f hf hfc
  refine le_trans (lintegral_mono fun X => ?_) h1
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [empiricalPairing_bracket_eq]
  exact mean_le_softmaxMean (by omega) ha.le _

/-- **`sec:closeeu#fixed-scale-exclusion` for perturbed wells** from the four lanes. -/
theorem pFixedScale_of_lanes (hA : PGlobalShearMomentStmt) (hB : PAnnularRegularityStmt)
    (hC : PLimitLogEquationStmt) (hD : PUniformDensityBoundStmt) :
    PFixedScaleExclusionStmt := by
  intro d s b B lam Lam C₀ L α hP
  obtain ⟨Kρ, hKρ⟩ := hD d s b B lam Lam C₀ L α hP
  refine ⟨max Kρ 0, ?_⟩
  intro K hK M a ha T r₀ hr₀ N βs Vs g hseq hwell
  obtain ⟨hNmono, hN2, hβ, hgsm, hg1, hE⟩ := hseq
  obtain ⟨⟨hd, hs, hsd, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := id hP
  have hB0 : 0 ≤ B := (hβ 0).1.trans (hβ 0).2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 < wholeU d s := by unfold wholeU; linarith
  have hud : wholeU d s ≤ d := by unfold wholeU; linarith
  obtain ⟨Cm, hCm⟩ := pFirstMoment_bound hP hB0
  choose V₀s ws hV₀ hV₀0 hw hw0 hVeq using hwell
  have hlaw : ∀ k, wholeLaw d (N k) s b (βs k) (Vs k) =
      macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)) := fun k => by
    rw [wholeLaw_eq_macroLaw, hVeq k]; rfl
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ψ, hψ, hnsψ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
  -- `β` extraction
  obtain ⟨β, -, θ₁, hθ₁, hβlim⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).tendsto_subseq
    (x := fun n => βs (ns (ψ n))) (fun n => ⟨(hβ _).1, (hβ _).2⟩)
  -- extraction of the smooth parts `V₀,k` (Arzelà–Ascoli)
  obtain ⟨θ₂, hθ₂, V₀, hV⟩ := wells_subseq hlam hLam hC₀ (fun n => V₀s (ns (ψ (θ₁ n))))
    (fun n => (hV₀ _).1) (fun n => (hV₀ _).2.1) (fun n => (hV₀ _).2.2) (fun n => hV₀0 _)
  set c : ℕ → ℕ := fun n => ns (ψ (θ₁ (θ₂ n))) with hc_def
  have hc : StrictMono c := hnsψ.comp (hθ₁.comp hθ₂)
  have hcT : Tendsto c atTop atTop := hc.tendsto_atTop
  refine ⟨fun n => ψ (θ₁ (θ₂ n)), ?_⟩
  have hβc : Tendsto (fun n => βs (c n)) atTop (𝓝 β) := hβlim.comp hθ₂.tendsto_atTop
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβc fun n => (hβ _).1
  have hβB : β ≤ B := le_of_tendsto' hβc fun n => (hβ _).2
  have hWc : ∀ n, SmoothWellClass d lam Lam C₀ (V₀s (c n)) ∧ V₀s (c n) 0 = 0 :=
    fun n => ⟨hV₀ _, hV₀0 _⟩
  have hset : PMacroSetting d s b B lam Lam C₀ L α (fun n => N (c n)) (fun n => βs (c n)) β
      (fun n => V₀s (c n)) (fun n => ws (c n)) V₀ (fun n => g (c n)) := by
    refine ⟨hP, hNmono.comp hc, fun n => hβ _, hβc, ⟨hWc, fun n => ⟨hw _, hw0 _⟩, hV⟩,
      fun n => (hgsm _).1, fun n => (hgsm _).2, fun n => ?_, ?_⟩
    · rw [← hlaw]; exact hg1 _
    · refine (hE.comp hcT).congr fun n => ?_
      simp only [Function.comp, hlaw]
  -- the test laws along `c`
  set ν : ∀ n, Measure (ParticleConfig d (N (c n))) :=
    fun n => pTestLaw d s b (fun n => N (c n)) (fun n => βs (c n)) (fun n => V₀s (c n))
      (fun n => ws (c n)) (fun n => g (c n)) n with hν
  have hνP : ∀ n, IsProbabilityMeasure (ν n) := fun n =>
    isProbabilityMeasure_testLaw (hset.2.2.2.2.2.2.2.1 n)
  have hνeq : ∀ n, testMeasure (wholeLaw d (N (c n)) s b (βs (c n)) (Vs (c n))) (g (c n)) =
      ν n := fun n => by
    simp only [hν, pTestLaw, testLaw, testMeasure, hlaw]
  -- first moment bound (from the proved confining estimate)
  have hmom : ∀ᶠ n in atTop,
      ∫⁻ X, ENNReal.ofReal (empiricalPairing X bracket) ∂(ν n) ≤ ENNReal.ofReal (|Cm| * 2) := by
    filter_upwards [hset.2.2.2.2.2.2.2.2.eventually (gt_mem_nhds one_pos)] with n hEn
    set P := macroLaw d (N (c n)) s b (βs (c n)) (pertWell (V₀s (c n)) (ws (c n))) with hPdef
    have h := hCm (N (c n)) (hN2 _) (βs (c n)) (hβ _).1 (hβ _).2
      (pertWell (V₀s (c n)) (ws (c n)))
      ⟨V₀s (c n), ws (c n), hV₀ _, hV₀0 _, hw _, hw0 _, rfl⟩ (g (c n)) (hgsm _).1 (hgsm _).2
    have hE0 : 0 ≤ PhysicalEnergy P (g (c n)) := integral_nonneg fun X => sq_nonneg _
    have h1 : ∫ X, g (c n) X ^ 2 ∂P = 1 := hset.2.2.2.2.2.2.2.1 n
    rw [h1] at h
    have hfm : Measurable fun X => ENNReal.ofReal (g (c n) X ^ 2) :=
      (((hgsm _).1).continuous.measurable.pow_const 2).ennreal_ofReal
    calc ∫⁻ X, ENNReal.ofReal (empiricalPairing X bracket) ∂(ν n)
        = ∫⁻ X, ENNReal.ofReal (g (c n) X ^ 2 * empiricalPairing X bracket) ∂P := by
          simp only [hν, pTestLaw, testLaw]
          rw [lintegral_withDensity_eq_lintegral_mul₀ hfm.aemeasurable
            continuous_empiricalPairing_bracket.measurable.ennreal_ofReal.aemeasurable]
          refine lintegral_congr fun X => ?_
          simp only [Pi.mul_apply]
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ _ := h
      _ ≤ ENNReal.ofReal (|Cm| * 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Cm * (1 + _) ≤ |Cm| * (1 + PhysicalEnergy P (g (c n))) :=
                mul_le_mul_of_nonneg_right (le_abs_self Cm) (by linarith)
            _ ≤ |Cm| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg Cm)
  -- lane (a) on the sequence at `t₀ = (s+1−α+d)/2` (feeds lanes (b) and (c))
  set t₀ := (s + 1 - α + d) / 2 with ht₀
  have hmx : max s (s + 1 - α) = s + 1 - α := max_eq_right (by linarith)
  have ht1 : max s (s + 1 - α) < t₀ := by rw [hmx, ht₀]; linarith
  have ht2 : t₀ < d := by rw [ht₀]; linarith
  obtain ⟨Cq, hCq⟩ := hA d s b B lam Lam C₀ L α hP
  have hseqm : SeqShearMoment d s b (fun n => N (c n)) (fun n => βs (c n))
      (fun n => V₀s (c n)) (fun n => ws (c n)) (fun n => g (c n)) t₀ Cq := fun n =>
    hCq (N (c n)) (hN2 _) (βs (c n)) (hβ _).1 (hβ _).2 (pertWell (V₀s (c n)) (ws (c n)))
      ⟨V₀s (c n), ws (c n), hV₀ _, hV₀0 _, hw _, hw0 _, rfl⟩ (g (c n)) (hgsm _).1
      (hgsm _).2
  -- every subsequential law limit is carried by densities `≤ max Kρ 0`
  have hdens : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)), IsProbabilityMeasure Θ →
      LawLimit (fun k => ν (σ k)) Θ →
      ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, ∃ ρ : OneParticle d → ℝ,
        Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x ≤ max Kρ 0) ∧
        (μ : Measure (OneParticle d)) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    intro σ hσ Θ hΘ hl
    have hCa := hC d s b B lam Lam C₀ L α _ _ β _ _ V₀ _ hset ⟨t₀, Cq, ht1, ht2, hseqm⟩
      σ hσ Θ hΘ hl
    have hfin : ∀ μ : ProbabilityMeasure (OneParticle d),
        (∃ (ρ Ψ : OneParticle d → ℝ), LipschitzWith (Real.toNNReal L) Ψ ∧ Ψ 0 = 0 ∧
          IsMacroSolution s b β (pertWell V₀ Ψ) ρ ∧
          (μ : Measure (OneParticle d)) = volume.withDensity (fun x => ENNReal.ofReal (ρ x))) →
        ∃ ρ : OneParticle d → ℝ, Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x ≤ max Kρ 0) ∧
          (μ : Measure (OneParticle d)) =
            volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
      rintro μ ⟨ρ, Ψ, hΨ, hΨ0, hsol, hμ⟩
      refine ⟨ρ, hsol.1, hsol.2.1, fun x => ?_, hμ⟩
      exact (hKρ β hβ0 hβB (fun n => V₀s (c n)) V₀ hWc hV Ψ hΨ hΨ0 ρ hsol x).trans
        (le_max_left _ _)
    rcases hβ0.eq_or_lt with hβe | hβp
    · filter_upwards [hCa] with μ hμ
      exact hfin μ (hμ fun h => absurd h (by rw [← hβe]; exact lt_irrefl 0))
    · -- lane (b), fed by lane (a)
      have hBa := hB d s b B lam Lam C₀ L α _ _ β _ _ V₀ _ hset hβp ⟨t₀, Cq, ht1, ht2, hseqm⟩
        σ hσ Θ hΘ hl
      filter_upwards [hBa, hCa] with μ h1 h2
      exact hfin μ (h2 fun _ => h1)
  -- cell bounds and the fixed-scale exclusion
  have hKρ0 : (0 : ℝ) ≤ max Kρ 0 := le_max_right _ _
  have hmain : Tendsto (fun n => ν n (fixedScaleEvent s K (wholeU d s) M (N (c n)) a T r₀))
      atTop (𝓝 0) := by
    refine tendsto_fixedScale_of_upper M ha hr₀ hu0 hud hKρ0 hK (fun n => N (c n))
      (fun n => lt_of_lt_of_le two_pos (hN2 _)) ν ?_
    intro j κ δ c' hδ hc'
    refine tendsto_pairing_gt_of_lawLimits
      (Eventually.of_forall fun n => lt_of_lt_of_le two_pos (hN2 _)) ν hνP
      ENNReal.ofReal_ne_top hmom (cellTest j κ δ) hc' ?_
    intro σ hσ Θ hΘ hl
    filter_upwards [hdens σ hσ Θ hΘ hl] with μ ⟨ρ, hρm, hρ0, hρK, hμ⟩
    rw [hμ, integral_withDensity_ofReal hρm hρ0]
    exact integral_cellTest_mul_le hδ hρ0 hρK
  refine hmain.congr fun n => ?_
  exact congrArg (fun m : Measure (ParticleConfig d (N (c n))) =>
    m (fixedScaleEvent s K (wholeU d s) M (N (c n)) a T r₀)) (hνeq n).symm

end RieszPoincare.Providers.PFixedScale
