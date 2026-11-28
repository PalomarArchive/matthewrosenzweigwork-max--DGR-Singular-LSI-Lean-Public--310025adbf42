import RieszPoincare.Providers.EuclidStationary.Assembly

/-!
# Step decomposition of `StationaryPosCore` (lane E-23)

Source: §4.3b, L2696–L2866 (`pr:macroeu#limit-density-regularity` tail,
`#desymmetrized-equation`, `#anchored-ball-poincare`, `#log-density-fixed-point`).

Route (proof-route deviation from the source, recorded): the force `∇(g*ρ)` is built in physical
space as a principal value, `F(x) = ∫_{|z|<1} ∇g(z)(ρ(x−z)−ρ(x)) dz + ∫_{|z|≥1} ∇g(z)ρ(x−z) dz`,
and controlled in `L²` by the `L²`-translation bound `‖ρ(·−z)−ρ‖₂² ≤ C|z|^{2−p}` (the only Fourier
input, `PlancherelStep`); the log-density step uses the `L²` cube Poincaré inequality on
mollifications plus Fatou instead of weak `H¹` compactness.

* `PlancherelStep`: `ρ ∈ L²` and the translation bound, from `highFreqEnergy < ∞`.
* `ForceStep`: a force field `F ∈ L²_loc` that is the weak gradient of `g*ρ` and desymmetrizes the
  pair term of `FirstOrderEq` (`#desymmetrized-equation`).
* `LogDensityStep`: generic: `∇ρ = ρG` weakly with `ρ ∈ L¹ ∩ L²`, `G ∈ L²_loc`, `∫ρ > 0` gives
  `ρ > 0` a.e., `log ρ ∈ L¹_loc` and `∇ log ρ = G` weakly (`#anchored-ball-poincare`,
  `#log-density-fixed-point`).
* `WellWeakStep`: the limit well has weak gradient `DV`.
* `posCore_of_steps : PlancherelStep → ForceStep → LogDensityStep → WellWeakStep →
  StationaryPosCore`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail RieszPoincare.EuclidMacroCore
  RieszPoincare.EuclidStationary

variable {d : ℕ}

/-- The density `ρ = dμ/dx` (real-valued). -/
noncomputable def dens (μ : Measure (OneParticle d)) (x : OneParticle d) : ℝ :=
  (μ.rnDeriv volume x).toReal

/-- **Step 1 (Plancherel input).** `ρ ∈ L²` and `‖ρ(·−z) − ρ‖₂² ≤ C |z|^{2−p}`, `p = d − s`. -/
def PlancherelStep : Prop :=
  ∀ (d : ℕ) (s : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d →
  ∀ μ : Measure (OneParticle d), IsProbabilityMeasure μ → μ ≪ volume →
    highFreqEnergy d s μ < ⊤ →
    (∫⁻ x, ENNReal.ofReal (dens μ x ^ 2) < ⊤) ∧
    ∃ C : ℝ, ∀ z : OneParticle d,
      ∫⁻ x, ENNReal.ofReal ((dens μ (x - z) - dens μ x) ^ 2) ≤
        ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s)))

/-- **Step 2 (force and desymmetrization).** -/
def ForceStep : Prop :=
  ∀ (d : ℕ) (s b : ℝ), KernelRange d s b →
  ∀ μ : Measure (OneParticle d), IsProbabilityMeasure μ → μ ≪ volume →
    (∃ t₀ : ℝ, s < t₀ ∧ t₀ < d ∧ pairEnergy t₀ μ < ⊤) →
    (∫⁻ x, ENNReal.ofReal (dens μ x ^ 2) < ⊤) →
    (∃ C : ℝ, ∀ z : OneParticle d,
      ∫⁻ x, ENNReal.ofReal ((dens μ (x - z) - dens μ x) ^ 2) ≤
        ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s)))) →
    ∃ F : OneParticle d → OneParticle d, AEStronglyMeasurable F volume ∧
      (∀ R : ℝ, ∫⁻ x in ball 0 R, ENNReal.ofReal (‖F x‖ ^ 2) < ⊤) ∧
      LocallyIntegrable (rieszConv s b (dens μ)) volume ∧
      (∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
        ∫ x, fderiv ℝ ψ x w * rieszConv s b (dens μ) x = -∫ x, ψ x * ⟪F x, w⟫) ∧
      (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
        ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ) =
          2 * ∫ x, dens μ x * ⟪v x, F x⟫)

/-- **Step 3 (log density, generic).** -/
def LogDensityStep : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ρ : OneParticle d → ℝ) (G : OneParticle d → OneParticle d),
    Measurable ρ → (∀ x, 0 ≤ ρ x) → Integrable ρ → (∫⁻ x, ENNReal.ofReal (ρ x ^ 2) < ⊤) →
    0 < ∫ x, ρ x → AEStronglyMeasurable G volume →
    (∀ R : ℝ, ∫⁻ x in ball 0 R, ENNReal.ofReal (‖G x‖ ^ 2) < ⊤) →
    (∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * ρ x = -∫ x, ψ x * (ρ x * ⟪G x, w⟫)) →
    (∀ᵐ x ∂volume, 0 < ρ x) ∧ LocallyIntegrable (fun x => Real.log (ρ x)) volume ∧
      ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
        ∫ x, fderiv ℝ ψ x w * Real.log (ρ x) = -∫ x, ψ x * ⟪G x, w⟫

/-- **Step 4 (weak gradient of the limit well).** -/
def WellWeakStep : Prop :=
  ∀ (d : ℕ) (lam Lam C₀ : ℝ) (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ),
    WellSeq lam Lam C₀ Vs V →
    ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * V x = -∫ x, ψ x * fderiv ℝ V x w

/-! ### Helpers -/

/-- Integrability from a pointwise bound whose lower integral is finite. -/
lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hle : ∀ᵐ x ∂μ, |f x| ≤ g x)
    (hg : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ⊤) : Integrable f μ := by
  refine ⟨hf, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hg
  filter_upwards [hle] with x hx
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hx

/-- Finite integral on a ball from an affine bound. -/
lemma setLIntegral_ball_lt_top {f g : OneParticle d → ℝ≥0∞} {R : ℝ} {c c' : ℝ≥0∞}
    (hc : c ≠ ⊤) (hc' : c' ≠ ⊤) (h : ∀ x ∈ ball (0 : OneParticle d) R, f x ≤ c + c' * g x)
    (hg : ∫⁻ x in ball 0 R, g x < ⊤) : ∫⁻ x in ball 0 R, f x < ⊤ := by
  calc ∫⁻ x in ball 0 R, f x ≤ ∫⁻ x in ball 0 R, (c + c' * g x) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ h))
    _ = c * volume (ball (0 : OneParticle d) R) + c' * ∫⁻ x in ball 0 R, g x := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ hc']
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hc.lt_top measure_ball_lt_top,
        ENNReal.mul_lt_top hc'.lt_top hg⟩

lemma exists_ball_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {ψ : OneParticle d → E} (hψs : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, x ∉ ball (0 : OneParticle d) R → ψ x = 0 := by
  obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.subset_ball (0 : OneParticle d)
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hx' => hx ?_
  exact ball_subset_ball (le_max_left _ _) (hR hx')

/-- `ψ · h` is integrable when `ψ` is bounded with support in a ball and `h ∈ L²_loc`. -/
lemma integrable_mul_of_L2loc {ψ h : OneParticle d → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hhm : AEStronglyMeasurable h volume) {M R : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (hR : ∀ x, x ∉ ball (0 : OneParticle d) R → ψ x = 0)
    (hh : ∫⁻ x in ball 0 R, ENNReal.ofReal (h x ^ 2) < ⊤) :
    Integrable (fun x => ψ x * h x) volume := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hInt : IntegrableOn (fun x => M * (1 + h x ^ 2)) (ball (0 : OneParticle d) R) volume := by
    refine integrable_of_abs_le (by fun_prop) (ae_of_all _ fun x => le_refl _) ?_
    refine setLIntegral_ball_lt_top (c := ENNReal.ofReal M) (c' := ENNReal.ofReal M)
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (fun x _ => ?_) hh
    rw [abs_of_nonneg (by positivity), mul_add, mul_one]
    refine (ENNReal.ofReal_add_le).trans ?_
    rw [ENNReal.ofReal_mul hM0]
  refine (integrable_indicator_iff measurableSet_ball |>.2 hInt).mono' (hψm.mul hhm) ?_
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ ball (0 : OneParticle d) R
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
    calc |ψ x| * |h x| ≤ M * |h x| := mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
      _ ≤ M * (1 + h x ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          nlinarith [abs_nonneg (h x), sq_abs (h x)]
  · rw [indicator_of_notMem hx, hR x hx, zero_mul, norm_zero]

/-! ### Assembly -/

theorem posCore_of_steps (h1 : PlancherelStep) (h2 : ForceStep) (h3 : LogDensityStep)
    (h4 : WellWeakStep) : StationaryPosCore := by
  intro d s b β lam Lam C₀ Vs V hK hβ hW μ hac hen hFO
  obtain ⟨hpe, hhf⟩ := hen
  set μ' : Measure (OneParticle d) := (μ : Measure (OneParticle d)) with hμ'
  show ∃ c : ℝ, dens μ' =ᵐ[volume] fun x => c * Real.exp (-V x - β * rieszConv s b (dens μ') x)
  have hK' := hK
  obtain ⟨hd, hs, hsd, hb⟩ := hK'
  have hd1 : 1 ≤ d := by omega
  set ρ : OneParticle d → ℝ := dens μ' with hρdef
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hρi : Integrable ρ := Measure.integrable_toReal_rnDeriv
  have hρ1 : ∫ x, ρ x = 1 := by
    simp only [ρ, dens]
    rw [Measure.integral_toReal_rnDeriv hac]
    simp
  obtain ⟨hL2, hTr⟩ := h1 d s hd hs hsd μ' inferInstance hac hhf
  obtain ⟨F, hFm, hFL2, hUloc, hUweak, hDesym⟩ := h2 d s b hK μ' inferInstance hac hpe hL2 hTr
  -- the well
  have hVc : Continuous V := limitWell_continuous hW
  set L := wellGradConst lam Lam C₀ with hL
  have hL0 : 0 ≤ L := wellGradConst_nonneg _ _ _
  have hDV : ∀ x, ‖fderiv ℝ V x‖ ≤ L * bracket x := limitWell_fderiv_le hW
  have hDVR : ∀ (R : ℝ) (x : OneParticle d), x ∈ ball (0 : OneParticle d) R →
      ‖fderiv ℝ V x‖ ≤ L * (1 + R) := by
    intro R x hx
    refine (hDV x).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    have := bracket_le_one_add x
    rw [mem_ball_zero_iff] at hx
    linarith
  have hgradm : Measurable (gradient V) :=
    (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ V)
  -- the total field `G = −∇V − β F`
  set G : OneParticle d → OneParticle d := fun x => -(gradient V x) - β • F x with hGdef
  have hGm : AEStronglyMeasurable G volume :=
    (hgradm.aestronglyMeasurable.neg).sub (hFm.const_smul β)
  have hGinner : ∀ x w, ⟪G x, w⟫ = -(fderiv ℝ V x w) - β * ⟪F x, w⟫ := by
    intro x w
    simp only [G, inner_sub_left, inner_neg_left, real_inner_smul_left,
      fderiv_apply_eq_inner_gradient V x w]
  have hGL2 : ∀ R : ℝ, ∫⁻ x in ball 0 R, ENNReal.ofReal (‖G x‖ ^ 2) < ⊤ := by
    intro R
    refine setLIntegral_ball_lt_top (c := ENNReal.ofReal (2 * (L * (1 + R)) ^ 2))
      (c' := ENNReal.ofReal (2 * β ^ 2)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun x hx => ?_) (hFL2 R)
    have hgr : ‖gradient V x‖ ≤ L * (1 + R) := by
      rw [← norm_fderiv_eq_norm_gradient]; exact hDVR R x hx
    have hnG : ‖G x‖ ≤ L * (1 + R) + β * ‖F x‖ := by
      calc ‖G x‖ ≤ ‖-(gradient V x)‖ + ‖β • F x‖ := norm_sub_le _ _
        _ = ‖gradient V x‖ + β * ‖F x‖ := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ.le]
        _ ≤ _ := by gcongr
    have hsq : ‖G x‖ ^ 2 ≤ 2 * (L * (1 + R)) ^ 2 + 2 * β ^ 2 * ‖F x‖ ^ 2 := by
      have h0 : 0 ≤ ‖G x‖ := norm_nonneg _
      nlinarith [sq_nonneg (L * (1 + R) - β * ‖F x‖), mul_self_le_mul_self h0 hnG]
    refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
    refine (ENNReal.ofReal_add_le).trans ?_
    rw [ENNReal.ofReal_mul (p := 2 * β ^ 2) (by positivity)]
  -- integrability facts for a test function
  have hFw : ∀ w : OneParticle d, AEStronglyMeasurable (fun x => ⟪F x, w⟫) volume :=
    fun w => hFm.inner aestronglyMeasurable_const
  have hFwL2 : ∀ (w : OneParticle d) (R : ℝ),
      ∫⁻ x in ball 0 R, ENNReal.ofReal (⟪F x, w⟫ ^ 2) < ⊤ := by
    intro w R
    refine setLIntegral_ball_lt_top (c := 0) (c' := ENNReal.ofReal (‖w‖ ^ 2))
      ENNReal.zero_ne_top ENNReal.ofReal_ne_top (fun x _ => ?_) (hFL2 R)
    rw [zero_add, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_real_inner_le_norm (F x) w
    calc ⟪F x, w⟫ ^ 2 = |⟪F x, w⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖F x‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = ‖w‖ ^ 2 * ‖F x‖ ^ 2 := by ring
  have hDVm : ∀ w : OneParticle d, Measurable fun x => fderiv ℝ V x w :=
    fun w => measurable_fderiv_apply_const ℝ V w
  have hint : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d,
      Integrable (fun x => ψ x * fderiv ℝ V x w) ∧ Integrable (fun x => ψ x * ⟪F x, w⟫) ∧
      Integrable (fun x => ρ x * (ψ x * fderiv ℝ V x w)) ∧
      Integrable (fun x => ρ x * (ψ x * ⟪F x, w⟫)) := by
    intro ψ hψ hψs w
    obtain ⟨R, hRpos, hR⟩ := exists_ball_of_hasCompactSupport hψs
    obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψs
    have hψm : Measurable ψ := hψ.continuous.measurable
    have hb1 : ∀ x, ‖ψ x * fderiv ℝ V x w‖ ≤ Mψ * (L * (1 + R) * ‖w‖) := by
      intro x
      by_cases hx : x ∈ ball (0 : OneParticle d) R
      · rw [norm_mul]
        refine mul_le_mul (hMψ x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hMψ x))
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (hDVR R x hx) (norm_nonneg _)
      · rw [hR x hx, zero_mul, norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hMψ 0))
          (mul_nonneg (mul_nonneg hL0 (by linarith)) (norm_nonneg _))
    have hψDVi : Integrable (fun x => ψ x * fderiv ℝ V x w) := by
      refine integrable_mul_of_L2loc hψm.aestronglyMeasurable (hDVm w).aestronglyMeasurable
        (M := Mψ) (fun x => by rw [← Real.norm_eq_abs]; exact hMψ x) hR ?_
      refine setLIntegral_ball_lt_top (c := ENNReal.ofReal ((L * (1 + R) * ‖w‖) ^ 2)) (c' := 0)
        (g := fun _ => 0) ENNReal.ofReal_ne_top ENNReal.zero_ne_top (fun x hx => ?_) (by simp)
      rw [zero_mul, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |fderiv ℝ V x w| ≤ L * (1 + R) * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDVR R x hx) (norm_nonneg _))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have iψF : Integrable fun x => ψ x * ⟪F x, w⟫ :=
      integrable_mul_of_L2loc hψm.aestronglyMeasurable (hFw w) (M := Mψ)
        (fun x => by rw [← Real.norm_eq_abs]; exact hMψ x) hR (hFwL2 w R)
    refine ⟨hψDVi, iψF, hρi.mul_bdd (hψDVi.aestronglyMeasurable) (ae_of_all _ hb1), ?_⟩
    -- `|ρ ψ ⟪F,w⟫| ≤ M (ρ² + 1_B ⟪F,w⟫²)`
    have hM0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
    refine integrable_of_abs_le (hρm.aestronglyMeasurable.mul iψF.aestronglyMeasurable)
      (g := fun x => Mψ * (ρ x ^ 2 + (ball (0 : OneParticle d) R).indicator
        (fun x => ⟪F x, w⟫ ^ 2) x)) (ae_of_all _ fun x => ?_) ?_
    · by_cases hx : x ∈ ball (0 : OneParticle d) R
      · rw [indicator_of_mem hx, abs_mul, abs_mul, abs_of_nonneg (hρ0 x)]
        have hψx : |ψ x| ≤ Mψ := by rw [← Real.norm_eq_abs]; exact hMψ x
        calc ρ x * (|ψ x| * |⟪F x, w⟫|) ≤ ρ x * (Mψ * |⟪F x, w⟫|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψx (abs_nonneg _)) (hρ0 x)
          _ = Mψ * (ρ x * |⟪F x, w⟫|) := by ring
          _ ≤ Mψ * (ρ x ^ 2 + ⟪F x, w⟫ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hM0
              nlinarith [sq_abs ⟪F x, w⟫, sq_nonneg (ρ x - |⟪F x, w⟫|), abs_nonneg ⟪F x, w⟫,
                hρ0 x]
      · rw [hR x hx, zero_mul, mul_zero, abs_zero, indicator_of_notMem hx, add_zero]
        exact mul_nonneg hM0 (sq_nonneg _)
    · calc ∫⁻ x, ENNReal.ofReal (Mψ * (ρ x ^ 2 + (ball (0 : OneParticle d) R).indicator
            (fun x => ⟪F x, w⟫ ^ 2) x))
          ≤ ∫⁻ x, ENNReal.ofReal Mψ * (ENNReal.ofReal (ρ x ^ 2) +
              (ball (0 : OneParticle d) R).indicator
                (fun x => ENNReal.ofReal (⟪F x, w⟫ ^ 2)) x) := by
            refine lintegral_mono fun x => ?_
            rw [ENNReal.ofReal_mul hM0]
            refine mul_le_mul' le_rfl ((ENNReal.ofReal_add_le).trans (le_of_eq ?_))
            congr 1
            by_cases hx : x ∈ ball (0 : OneParticle d) R
            · simp [indicator_of_mem hx]
            · simp [indicator_of_notMem hx]
        _ = ENNReal.ofReal Mψ * ((∫⁻ x, ENNReal.ofReal (ρ x ^ 2)) +
              ∫⁻ x in ball 0 R, ENNReal.ofReal (⟪F x, w⟫ ^ 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left (by fun_prop), lintegral_indicator measurableSet_ball]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.add_lt_top.2 ⟨hL2, hFwL2 w R⟩)
  -- the weak equation for `ρ`
  have hweakρ : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * ρ x = -∫ x, ψ x * (ρ x * ⟪G x, w⟫) := by
    intro ψ hψ hψs w
    obtain ⟨-, -, i2, i3⟩ := hint ψ hψ hψs w
    have hv : ContDiff ℝ ∞ (fun y => ψ y • w) := hψ.smul contDiff_const
    have hvs : HasCompactSupport (fun y => ψ y • w) := by
      change HasCompactSupport (ψ • fun _ : OneParticle d => w)
      exact hψs.smul_right
    have hFOv := hFO _ hv hvs
    unfold FirstOrderEq at hFOv
    rw [hDesym _ hv hvs] at hFOv
    have hl : ∫ x, (divergence (fun y => ψ y • w) x - ⟪ψ x • w, gradient V x⟫) ∂μ' =
        ∫ x, ρ x * (fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w) := by
      simp only [ρ, dens]
      rw [integral_toReal_rnDeriv_mul hac]
      congr 1
      ext x
      rw [divergence_smul_const (hψ.differentiable (by simp)), real_inner_smul_left,
        fderiv_apply_eq_inner_gradient V x w, real_inner_comm]
    rw [hl] at hFOv
    have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨Md, hMd⟩ := hdψc.bounded_above_of_compact_support
      ((hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp))
    have i1 : Integrable fun x => ρ x * fderiv ℝ ψ x w :=
      hρi.mul_bdd hdψc.aestronglyMeasurable (ae_of_all _ hMd)
    have e1 : ∫ x, ρ x * (fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w) =
        (∫ x, ρ x * fderiv ℝ ψ x w) - ∫ x, ρ x * (ψ x * fderiv ℝ V x w) := by
      rw [← integral_sub i1 i2]; congr 1; ext x; ring
    have e2 : ∫ x, dens μ' x * ⟪ψ x • w, F x⟫ = ∫ x, ρ x * (ψ x * ⟪F x, w⟫) := by
      congr 1; ext x; rw [real_inner_smul_left, real_inner_comm]
    have e3 : ∫ x, ψ x * (ρ x * ⟪G x, w⟫) =
        -(∫ x, ρ x * (ψ x * fderiv ℝ V x w)) - β * ∫ x, ρ x * (ψ x * ⟪F x, w⟫) := by
      have : ∫ x, ψ x * (ρ x * ⟪G x, w⟫) = ∫ x, (-(ρ x * (ψ x * fderiv ℝ V x w)) -
          β * (ρ x * (ψ x * ⟪F x, w⟫))) := by
        congr 1; ext x; rw [hGinner]; ring
      have i2' : Integrable fun x => -(ρ x * (ψ x * fderiv ℝ V x w)) := i2.neg
      rw [this, integral_sub i2' (i3.const_mul β), integral_neg, integral_const_mul]
    have e4 : ∫ x, fderiv ℝ ψ x w * ρ x = ∫ x, ρ x * fderiv ℝ ψ x w := by
      congr 1; ext x; ring
    rw [e1, e2] at hFOv
    rw [e3, e4]
    linarith
  -- the log density
  obtain ⟨hpos, hlogLI, hlogW⟩ := h3 d hd1 ρ G hρm hρ0 hρi hL2 (by rw [hρ1]; norm_num) hGm hGL2
    hweakρ
  have hVW := h4 d lam Lam C₀ Vs V hW
  set θ : OneParticle d → ℝ := fun x => Real.log (ρ x) + V x + β * rieszConv s b ρ x with hθ
  have hUβ : LocallyIntegrable (fun x => β * rieszConv s b ρ x) volume := hUloc.smul β
  have hθLI : LocallyIntegrable θ volume := (hlogLI.add hVc.locallyIntegrable).add hUβ
  have hθweak : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * θ x = 0 := by
    intro ψ hψ hψs w
    obtain ⟨j1, j2, -, -⟩ := hint ψ hψ hψs w
    have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
      (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
    have iL : Integrable fun x => fderiv ℝ ψ x w * Real.log (ρ x) :=
      hlogLI.integrable_smul_left_of_hasCompactSupport hdψc hdψs
    have iV : Integrable fun x => fderiv ℝ ψ x w * V x :=
      hVc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hdψc hdψs
    have iU : Integrable fun x => fderiv ℝ ψ x w * (β * rieszConv s b ρ x) :=
      hUβ.integrable_smul_left_of_hasCompactSupport hdψc hdψs
    have e1 : ∫ x, fderiv ℝ ψ x w * θ x = (∫ x, fderiv ℝ ψ x w * Real.log (ρ x)) +
        (∫ x, fderiv ℝ ψ x w * V x) + β * ∫ x, fderiv ℝ ψ x w * rieszConv s b ρ x := by
      have h1 : ∫ x, fderiv ℝ ψ x w * θ x = ∫ x, ((fderiv ℝ ψ x w * Real.log (ρ x) +
          fderiv ℝ ψ x w * V x) + β * (fderiv ℝ ψ x w * rieszConv s b ρ x)) := by
        congr 1; ext x; simp only [θ]; ring
      have iU' : Integrable fun x => β * (fderiv ℝ ψ x w * rieszConv s b ρ x) :=
        iU.congr (ae_of_all _ fun x => by simp only; ring)
      have iLV : Integrable fun x => fderiv ℝ ψ x w * Real.log (ρ x) +
          fderiv ℝ ψ x w * V x := iL.add iV
      rw [h1, integral_add iLV iU', integral_add iL iV, integral_const_mul]
    have e2 : ∫ x, ψ x * ⟪G x, w⟫ =
        -(∫ x, ψ x * fderiv ℝ V x w) - β * ∫ x, ψ x * ⟪F x, w⟫ := by
      have : ∫ x, ψ x * ⟪G x, w⟫ = ∫ x, (-(ψ x * fderiv ℝ V x w) -
          β * (ψ x * ⟪F x, w⟫)) := by
        congr 1; ext x; rw [hGinner]; ring
      have j1' : Integrable fun x => -(ψ x * fderiv ℝ V x w) := j1.neg
      rw [this, integral_sub j1' (j2.const_mul β), integral_neg, integral_const_mul]
    rw [e1, hlogW ψ hψ hψs w, hVW ψ hψ hψs w, hUweak ψ hψ hψs w, e2]
    ring
  obtain ⟨c, hc⟩ := ae_eq_const_of_weakFDeriv_eq_zero hθLI
    (fun ψ hψ hψs w => hθweak ψ hψ hψs w)
  refine ⟨Real.exp c, ?_⟩
  filter_upwards [hc, hpos] with x hx hx'
  simp only [θ] at hx
  rw [← Real.exp_log hx', ← Real.exp_add]
  congr 1
  linarith

end RieszPoincare.EuclidPosCore
