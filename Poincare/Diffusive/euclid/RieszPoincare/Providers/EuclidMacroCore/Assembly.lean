import RieszPoincare.Providers.EuclidMacroCore.Interfaces
import RieszPoincare.Providers.EuclidMacro.Uniqueness
import RieszPoincare.Providers.EuclidMacro.FirstMoment

/-!
# Assembly of `MacroEuCore` from the node statements

`macroEuCore_of_parts : EmpiricalTightnessStmt → LimitRegularityStmt → LimitFirstOrderStmt →
StationarySolutionStmt → (∀ d s b, KernelRange d s b → RieszKernelPSD d s b) → MacroEuCore`.

Proved here (no further premises):
* `limitSolution_of_parts`: the three limit nodes give `LimitSolutionStmt`.
* `macroSolution_unique`: `pr:macroeu#uniqueness` for `IsMacroSolution`, from E-11's
  `fixedPoint_unique` (conditional on `RieszKernelPSD`, the E-10 premise) and the bound
  `ρ ≤ e^{β‖g*q‖}q` (`fixedPoint_le_exp_mul`).
* `pr:macroeu#existence-and-point-mass` (L2899–L2901): a subsequential limit exists by
  tightness (fed by E-11's `firstMoment_bound`, i.e. `pr:macroeu#first-moment-bound`), so a
  solution `ρ₀` exists; every subsequential limit is carried by `{ρ₀ dx}`; and the
  sub-subsequence argument gives `ν_N(|⟨μ_N,φ⟩ − ∫φρ₀| > ε) → 0`.  Route note: the source's
  "existence follows by taking `f_N = 1`" is replaced by the given `f_N` themselves (any
  subsequential limit already carries a solution); this is a proof-route deviation only.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidMacroCore

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

/-- The three limit nodes give the limit identification. -/
theorem limitSolution_of_parts (hR : LimitRegularityStmt) (hF : LimitFirstOrderStmt)
    (hS : StationarySolutionStmt) : LimitSolutionStmt := by
  intro d s b B lam Lam C₀ N βs β Vs V f hset σ hσ Θ hΘ hlim
  obtain ⟨hK, -, hβs, hβ, hW, -⟩ := id hset
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun k => (hβs k).1
  have h2 := hF d s b B lam Lam C₀ N βs β Vs V f hset σ hσ Θ hΘ hlim
  rcases hβ0.eq_or_lt with hβe | hβp
  · filter_upwards [h2] with μ hμ
    have hac := hμ.1 hβe.symm
    exact hS d s b β lam Lam C₀ Vs V hK hβ0 hW μ hac
      (fun h => absurd h (by rw [← hβe]; exact lt_irrefl 0)) (hμ.2 hac)
  · have h1 := hR d s b B lam Lam C₀ N βs β Vs V f hset hβp σ hσ Θ hΘ hlim
    filter_upwards [h1, h2] with μ hμ1 hμ2
    exact hS d s b β lam Lam C₀ Vs V hK hβ0 hW μ hμ1.1 (fun _ => hμ1.2) (hμ2.2 hμ1.1)

/-- **`pr:macroeu#uniqueness`** for probability solutions with the limit well (bounded by
`e^{β‖g*q‖}q`, then E-11's `fixedPoint_unique`), conditional on `RieszKernelPSD`. -/
theorem macroSolution_unique {s b β lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hK : KernelRange d s b) (hW : WellSeq lam Lam C₀ Vs V)
    (hβ0 : 0 ≤ β) (hpsd : RieszKernelPSD d s b) {ρ σ : OneParticle d → ℝ}
    (hρ : IsMacroSolution s b β V ρ) (hσ : IsMacroSolution s b β V σ) : ρ = σ := by
  obtain ⟨hd, hs, hsd, hb⟩ := hK
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩ := hW
  set Kc := C₀ + Lam
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀)
  set S := convBound d s b lam Lam Kc G
  set qm := qMax d lam Lam Kc G
  obtain ⟨hVc, -, hlow, hup⟩ := limitWell_bounds hlam hLam hC₀ hVs hH hrad h0 hVlim
  have hd1 : 1 ≤ d := by omega
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqm := measurable_refDensity hVc
  have hq0 := refDensity_nonneg V
  have hqi := integrable_refDensity hVc hlam hlow
  have hq1 := integral_refDensity hd1 hVc hlam hLam.le hG hlow hup
  have hcq := fun x => rieszConv_refDensity_le hd1 hs0 hsd hb.le hVc hlam hLam.le hG hlow hup x
  have hZ : 0 < ∫ y, Real.exp (-V y) := by
    rcases (integral_nonneg (f := fun y => Real.exp (-V y))
        fun y => (Real.exp_pos _).le).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ x, refDensity V x = 0 := fun x => by
        simp only [refDensity, ← h, inv_zero, zero_mul]
      simp [hz] at hq1
  have hqpos : ∀ x, 0 < refDensity V x := fun x =>
    mul_pos (inv_pos.2 hZ) (Real.exp_pos _)
  have hbound : ∀ τ : OneParticle d → ℝ, IsMacroSolution s b β V τ →
      ∀ x, τ x ≤ Real.exp (β * S) * qm := by
    intro τ ⟨hτm, hτ0, hτi, hτ1, hiτ, hfix⟩ x
    refine (fixedPoint_le_exp_mul hb.le hβ0 le_rfl hqm hq0 hqi hq1 hτm hτ0 hτi hτ1 hiτ
      (fun x => (hcq x).1) (fun x => (hcq x).2) hfix x).trans ?_
    exact mul_le_mul_of_nonneg_left (refDensity_le hd1 hVc hlam hLam.le hG hlow hup x)
      (Real.exp_pos _).le
  obtain ⟨hρm, hρ0, hρi, hρ1, -, hfρ⟩ := id hρ
  obtain ⟨hσm, hσ0, hσi, hσ1, -, hfσ⟩ := id hσ
  exact fixedPoint_unique hpsd hd1 hs0 hsd hb.le hβ0 hqpos hρm hρ0
    (hbound ρ ⟨hρm, hρ0, hρi, hρ1, hρ.2.2.2.2.1, hfρ⟩) hρi hρ1 hσm hσ0
    (hbound σ ⟨hσm, hσ0, hσi, hσ1, hσ.2.2.2.2.1, hfσ⟩) hσi hσ1 hfρ hfσ

/-! ### Empirical measures -/

lemma continuous_particlePosition {N : ℕ} (i : Fin N) :
    Continuous fun X : ParticleConfig d N => ParticlePosition X i :=
  (contDiff_particlePosition i).continuous

lemma continuous_empiricalPairing {N : ℕ} {φ : OneParticle d → ℝ} (hφ : Continuous φ) :
    Continuous fun X : ParticleConfig d N => empiricalPairing X φ :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => hφ.comp (continuous_particlePosition i))

lemma integral_empiricalProb {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N)
    (φ : OneParticle d →ᵇ ℝ) :
    ∫ x, φ x ∂(empiricalProb X : Measure (OneParticle d)) = empiricalPairing X φ := by
  have hc : (empiricalProb X : Measure (OneParticle d)) = empiricalMeasure X := by
    simp [empiricalProb, hN]
  rw [hc, empiricalMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun i _ => φ.integrable _)]
  simp only [integral_dirac, empiricalPairing, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

lemma integral_withDensity_ofReal {ρ : OneParticle d → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (φ : OneParticle d → ℝ) :
    ∫ x, φ x ∂(volume.withDensity (fun x => ENNReal.ofReal (ρ x))) = ∫ x, φ x * ρ x := by
  rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul, mul_comm]

/-- `ν_N = f_N² P_N` is a probability measure when `E_{P_N} f_N² = 1`. -/
lemma isProbabilityMeasure_testLaw {N : ℕ} {s b β : ℝ} {V : OneParticle d → ℝ}
    {f : ParticleConfig d N → ℝ}
    (h1 : ∫ X, f X ^ 2 ∂(macroLaw d N s b β V) = 1) :
    IsProbabilityMeasure (testLaw d N s b β V f) := by
  constructor
  have hi : Integrable (fun X => f X ^ 2) (macroLaw d N s b β V) :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  rw [testLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun X => sq_nonneg _), h1,
    ENNReal.ofReal_one]

/-! ### Main assembly -/

/-- **Assembly**: the node statements imply `MacroEuCore` (hence, with E-11's
`macroEu_of_core`, `MacroEuStmt`). -/
theorem macroEuCore_of_parts (hT : EmpiricalTightnessStmt) (hR : LimitRegularityStmt)
    (hF : LimitFirstOrderStmt) (hS : StationarySolutionStmt)
    (hpsd : ∀ (d : ℕ) (s b : ℝ), KernelRange d s b → RieszKernelPSD d s b) : MacroEuCore := by
  intro d s b B lam Lam C₀ hd hs hsd hb hlam hLam hC₀ N hN βs β hβs hβ Vs V hVs hH hrad h0
    hVlim f hf hfc hf1 hE
  have hK : KernelRange d s b := ⟨hd, hs, hsd, hb⟩
  have hW : WellSeq lam Lam C₀ Vs V := ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩
  have hset : MacroSetting d s b B lam Lam C₀ N βs β Vs V f :=
    ⟨hK, hN, hβs, hβ, hW, hf, hfc, hf1, hE⟩
  have hLS := limitSolution_of_parts hR hF hS d s b B lam Lam C₀ N βs β Vs V f hset
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun k => (hβs k).1
  have hB : 0 ≤ B := (hβs 0).1.trans (hβs 0).2
  set ν : ∀ k, Measure (ParticleConfig d (N k)) :=
    fun k => testLaw d (N k) s b (βs k) (Vs k) (f k) with hν
  have hνP : ∀ k, IsProbabilityMeasure (ν k) := fun k =>
    isProbabilityMeasure_testLaw (hf1 k)
  -- `pr:macroeu#first-moment-bound`: the expected empirical first moment is eventually bounded
  obtain ⟨C, hC⟩ := firstMoment_bound d s b B lam Lam C₀ hd hs hsd hb hB hlam hLam hC₀
  have hmom : ∀ᶠ k in atTop,
      ∫⁻ X, ENNReal.ofReal (empiricalPairing X bracket) ∂(ν k) ≤ ENNReal.ofReal (|C| * 2) := by
    filter_upwards [eventually_ge_atTop 2, hE.eventually (gt_mem_nhds one_pos)] with k hk hEk
    have hNk : 2 ≤ N k := le_trans hk (hN.id_le k)
    have h := hC (N k) hNk (βs k) (hβs k).1 (hβs k).2 (Vs k) (hVs k) (hH k) (hrad k) (h0 k)
      (f k) (hf k) (hfc k)
    have hE0 : 0 ≤ PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k) :=
      integral_nonneg fun X => sq_nonneg _
    rw [hf1 k] at h
    have hfm : Measurable fun X => ENNReal.ofReal (f k X ^ 2) :=
      ((hf k).continuous.measurable.pow_const 2).ennreal_ofReal
    calc ∫⁻ X, ENNReal.ofReal (empiricalPairing X bracket) ∂(ν k)
        = ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * empiricalPairing X bracket)
            ∂(macroLaw d (N k) s b (βs k) (Vs k)) := by
          simp only [hν, testLaw]
          rw [lintegral_withDensity_eq_lintegral_mul₀ hfm.aemeasurable
            continuous_empiricalPairing_bracket.measurable.ennreal_ofReal.aemeasurable]
          refine lintegral_congr fun X => ?_
          simp only [Pi.mul_apply]
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ _ := h
      _ ≤ ENNReal.ofReal (|C| * 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc C * (1 + _) ≤ |C| * (1 + PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k)) :=
                mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
            _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  -- every subsequential limit is carried by solutions; one exists
  obtain ⟨σ0, hσ0, Θ0, hΘ0, hlim0⟩ :=
    hT d N ν hνP _ ENNReal.ofReal_ne_top hmom
  have : (ae Θ0).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero Θ0)
  obtain ⟨-, ρ₀, hρ₀, -⟩ := (hLS σ0 hσ0 Θ0 hΘ0 hlim0).exists
  have hsol := hρ₀
  obtain ⟨hρm, hρ0, hρi, hρ1, hiρ, hfix⟩ := hρ₀
  refine ⟨ρ₀, hρm, hρ0, hρi, hρ1, hiρ, hfix, ?_⟩
  -- convergence in probability
  intro φ ε hε
  set c := ∫ x, φ x * ρ₀ x with hc
  set G : ℝ → ℝ := fun t => min 1 (max 0 (2 * |t - c| / ε - 1)) with hG
  have hGc : Continuous G := by
    simp only [hG]; fun_prop
  have hG0 : ∀ t, 0 ≤ G t := fun t => le_min zero_le_one (le_max_left _ _)
  have hG1 : ∀ t, G t ≤ 1 := fun t => min_le_left _ _
  have hGc0 : G c = 0 := by
    simp only [hG, sub_self, abs_zero, mul_zero, zero_div, zero_sub]
    norm_num
  have hGε : ∀ t, ε < |t - c| → G t = 1 := by
    intro t ht
    simp only [hG]
    refine min_eq_left ?_
    refine le_max_of_le_right ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith
  let F0 : C(ProbabilityMeasure (OneParticle d), ℝ) :=
    ⟨fun μ => G (∫ x, φ x ∂(μ : Measure (OneParticle d))),
      hGc.comp (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ)⟩
  let F : ProbabilityMeasure (OneParticle d) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound F0 1 fun μ μ' => by
      simp only [F0, ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [hG0 (∫ x, φ x ∂(μ : Measure (OneParticle d))),
        hG1 (∫ x, φ x ∂(μ : Measure (OneParticle d))),
        hG0 (∫ x, φ x ∂(μ' : Measure (OneParticle d))),
        hG1 (∫ x, φ x ∂(μ' : Measure (OneParticle d)))]
  have hFapp : ∀ μ : ProbabilityMeasure (OneParticle d),
      F μ = G (∫ x, φ x ∂(μ : Measure (OneParticle d))) := fun _ => rfl
  -- along every subsequential limit, `∫ F dΘ = 0`
  have hlimF : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
      IsProbabilityMeasure Θ →
      LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ →
      ∫ μ, F μ ∂Θ = 0 := by
    intro σ hσ Θ hΘ hl
    have hae := hLS σ hσ Θ hΘ hl
    rw [← integral_zero (ProbabilityMeasure (OneParticle d)) ℝ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with μ ⟨ρ, hρ, hμρ⟩
    have hρρ₀ : ρ = ρ₀ := macroSolution_unique hK hW hβ0 (hpsd d s b hK) hρ hsol
    subst hρρ₀
    simp only [hFapp, hμρ, integral_withDensity_ofReal hρ.1 hρ.2.1]
    exact hGc0
  -- the expectations `E_{ν_k}[F(μ_{N_k})]` tend to `0`
  set E : ℕ → ℝ := fun k => ∫ X, F (empiricalProb X) ∂(ν k) with hEdef
  have hEt : Tendsto E atTop (𝓝 0) := by
    by_contra hne
    obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
    obtain ⟨ns, hns, hnsU⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨σ', hσ', Θ, hΘ, hl⟩ :=
      hT d (fun k => N (ns k)) (fun k => ν (ns k)) (fun k => hνP (ns k)) _
        ENNReal.ofReal_ne_top (hns.tendsto_atTop.eventually hmom)
    have hl' := hl F
    rw [hlimF (fun k => ns (σ' k)) (hns.comp hσ') Θ hΘ hl] at hl'
    obtain ⟨k, hk⟩ := (hl'.eventually hU).exists
    exact hnsU (σ' k) hk
  -- Markov: `ν_k(|⟨μ_k,φ⟩ − c| > ε) ≤ E_k` once `N_k > 0`
  have hbd : ∀ᶠ k in atTop,
      (testLaw d (N k) s b (βs k) (Vs k) (f k))
          {X | ε < |empiricalPairing X φ - ∫ x, φ x * ρ₀ x|} ≤ ENNReal.ofReal (E k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hNk : 0 < N k := Nat.lt_of_lt_of_le hk (hN.id_le k)
    have := hνP k
    have hpc : Continuous fun X : ParticleConfig d (N k) => empiricalPairing X φ :=
      continuous_empiricalPairing φ.continuous
    have hFe : ∀ X : ParticleConfig d (N k), F (empiricalProb X) = G (empiricalPairing X φ) :=
      fun X => by rw [hFapp, integral_empiricalProb hNk]
    have hgm : Measurable fun X : ParticleConfig d (N k) => G (empiricalPairing X φ) :=
      (hGc.comp hpc).measurable
    have hint : Integrable (fun X : ParticleConfig d (N k) => G (empiricalPairing X φ)) (ν k) :=
      Integrable.of_bound hgm.aestronglyMeasurable 1
        (Eventually.of_forall fun X => by
          rw [Real.norm_of_nonneg (hG0 _)]; exact hG1 _)
    have hEk : E k = ∫ X, G (empiricalPairing X φ) ∂(ν k) := by
      simp only [hEdef, hFe]
    rw [hEk, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun X => hG0 _)]
    calc (testLaw d (N k) s b (βs k) (Vs k) (f k))
            {X | ε < |empiricalPairing X φ - ∫ x, φ x * ρ₀ x|}
        ≤ (ν k) {X | 1 ≤ ENNReal.ofReal (G (empiricalPairing X φ))} := by
          refine measure_mono fun X hX => ?_
          simp only [Set.mem_ofPred_eq] at hX ⊢
          rw [hGε _ hX, ENNReal.ofReal_one]
      _ = 1 * (ν k) {X | 1 ≤ ENNReal.ofReal (G (empiricalPairing X φ))} := (one_mul _).symm
      _ ≤ ∫⁻ X, ENNReal.ofReal (G (empiricalPairing X φ)) ∂(ν k) :=
          mul_meas_ge_le_lintegral₀ hgm.ennreal_ofReal.aemeasurable 1
  have hlimE : Tendsto (fun k => ENNReal.ofReal (E k)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal hEt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimE
    (Eventually.of_forall fun _ => zero_le) hbd

end RieszPoincare.EuclidMacroCore
