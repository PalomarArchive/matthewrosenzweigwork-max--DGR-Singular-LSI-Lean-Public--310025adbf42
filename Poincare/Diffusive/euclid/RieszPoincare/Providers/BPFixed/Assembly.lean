import RieszPoincare.Providers.BPFixed.Basic

set_option autoImplicit false

/-!
# Assembly of `thm:boundedprofile#fixed-level-exclusion` from the step `Prop`s (E-46)

* `bpFixedLevel_of_steps : BPTagReductionStep → BPTaggedDensityStep →
  BPFixedLevelExclusionStmt` (L4005–L4030);
* `taggedDensity_of_limitSteps : BPTaggedCompactnessStep → BPLimitDensityBoundStep →
  BPTaggedDensityStep` (portmanteau step, L4018–L4028).

Route of the first assembly.  `Kρ = C (2√d)^d |B₁|` with `C` the density constant of
`BPTaggedDensityStep` (the source takes `C_*|B₁|d^{d/2}`; the statement only asks for some
`Kρ`).  Levels `2^{-j} > r₀` are finitely many (`j < J`); for each, the tag reduction bounds
`ν(F(r))` by `(K r^u)^{-1} ν(μ̃(B̄(0,√d r)) ≥ K r^u)`, and a continuous bump `φ` equal to `1` on
`B̄(0,R)`, `R = √d r`, supported in `B̄(0,2R)`, has `C∫φ ≤ C(2R)^d|B₁| = Kρ r^d < K r^d ≤ K r^u`,
so `ν(μ̃(B̄(0,R)) ≥ K r^u) ≤ ν(⟨μ̃,φ⟩ ≥ C∫φ + ε) → 0` with `ε = K r^u − C∫φ`.

Route of the second.  Every subsequence has a further subsequence along which the laws converge
to some `Θ` (`BPTaggedCompactnessStep`); `Θ`-a.e. `μ ≤ C·Leb` (`BPLimitDensityBoundStep`) gives
`⟨μ,φ⟩ ≤ C∫φ`; a continuous clamp `Φ` with `1_{[C∫φ+ε,∞)} ≤ Φ` and `Φ = 0` on `(-∞, C∫φ]`
gives `ν_k(⟨μ̃,φ⟩ ≥ C∫φ+ε) ≤ E_{ν_k}Φ(⟨μ̃,φ⟩) → ∫Φ(⟨μ,φ⟩)dΘ = 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.BPFixed

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain (testMeasure FirstViolation wholeU Retained)

variable {d : ℕ}

/-! ### The bump `φ_R = 1` on `B̄(0,R)`, `0` off `B̄(0,2R)` -/

/-- `φ_R(x) = max 0 (min 1 (2 − ‖x‖/R))`. -/
noncomputable def ballBump (R : ℝ) (x : OneParticle d) : ℝ := max 0 (min 1 (2 - ‖x‖ / R))

theorem ballBump_nonneg (R : ℝ) (x : OneParticle d) : 0 ≤ ballBump R x := le_max_left _ _

theorem ballBump_le_one (R : ℝ) (x : OneParticle d) : ballBump R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem continuous_ballBump (R : ℝ) : Continuous (ballBump (d := d) R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const R)))

theorem ballBump_eq_zero {R : ℝ} (hR : 0 < R) {x : OneParticle d} (hx : 2 * R ≤ ‖x‖) :
    ballBump R x = 0 := by
  have : 2 ≤ ‖x‖ / R := by rw [le_div_iff₀ hR]; linarith
  unfold ballBump
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem ballBump_eq_one {R : ℝ} (hR : 0 < R) {x : OneParticle d} (hx : ‖x‖ ≤ R) :
    ballBump R x = 1 := by
  have : ‖x‖ / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith
  unfold ballBump
  rw [min_eq_left (by linarith)]
  exact max_eq_right zero_le_one

theorem hasCompactSupport_ballBump {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (ballBump (d := d) R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : OneParticle d) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact ballBump_eq_zero hR hx.le

theorem ccNonneg_ballBump {R : ℝ} (hR : 0 < R) : CcNonneg (ballBump (d := d) R) :=
  ⟨continuous_ballBump R, hasCompactSupport_ballBump hR, ballBump_nonneg R⟩

theorem integral_ballBump_le {R : ℝ} (hR : 0 < R) :
    ∫ x, ballBump (d := d) R x ≤
      (2 * R) ^ d * (volume : Measure (OneParticle d)).real (Metric.ball 0 1) := by
  have hint : Integrable (ballBump (d := d) R) :=
    (continuous_ballBump R).integrable_of_hasCompactSupport (hasCompactSupport_ballBump hR)
  have hle : ∀ x, ballBump (d := d) R x ≤
      (Metric.closedBall (0 : OneParticle d) (2 * R)).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : OneParticle d) (2 * R)
    · rw [indicator_of_mem hx]; exact ballBump_le_one R x
    · rw [indicator_of_notMem hx]
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact (ballBump_eq_zero hR hx.le).le
  have hint2 : Integrable ((Metric.closedBall (0 : OneParticle d) (2 * R)).indicator
      (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  calc ∫ x, ballBump (d := d) R x
      ≤ ∫ x, (Metric.closedBall (0 : OneParticle d) (2 * R)).indicator (fun _ => (1 : ℝ)) x :=
        integral_mono hint hint2 hle
    _ = (volume : Measure (OneParticle d)).real (Metric.closedBall 0 (2 * R)) := by
        rw [integral_indicator_const (1 : ℝ) measurableSet_closedBall, smul_eq_mul, mul_one]
    _ = (2 * R) ^ d * (volume : Measure (OneParticle d)).real (Metric.ball 0 1) := by
        rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]

/-- `μ(B̄(0,R)) ≤ ⟨μ, φ_R⟩` for a measure of mass `≤ 1`. -/
theorem measure_closedBall_le_tagPairing {R : ℝ} (hR : 0 < R) (μ : Measure (OneParticle d))
    (hμ : μ univ ≤ 1) :
    (μ (Metric.closedBall 0 R)).toReal ≤ tagPairing μ (ballBump R) := by
  unfold tagPairing
  have hfin : ∫⁻ x, ENNReal.ofReal (ballBump R x) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := μ univ) (ne_top_of_le_ne_top ENNReal.one_ne_top hμ) ?_
    calc ∫⁻ x, ENNReal.ofReal (ballBump R x) ∂μ ≤ ∫⁻ _, 1 ∂μ :=
          lintegral_mono fun x => by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (ballBump_le_one R x)
      _ = μ univ := by rw [lintegral_const, one_mul]
  refine ENNReal.toReal_mono hfin ?_
  calc μ (Metric.closedBall 0 R) = ∫⁻ x, (Metric.closedBall (0 : OneParticle d) R).indicator 1 x ∂μ :=
        (lintegral_indicator_one measurableSet_closedBall).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (ballBump R x) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Metric.closedBall (0 : OneParticle d) R
        · rw [indicator_of_mem hx]
          simp only [Metric.mem_closedBall, dist_zero_right] at hx
          rw [ballBump_eq_one hR hx, ENNReal.ofReal_one]; rfl
        · rw [indicator_of_notMem hx]; exact zero_le

/-! ### First assembly -/

/-- **`thm:boundedprofile#fixed-level-exclusion`** (`BPFixedLevelExclusionStmt`) from the tag
reduction and the tagged density bound in probability. -/
theorem bpFixedLevel_of_steps (hTR : BPTagReductionStep) (hTD : BPTaggedDensityStep) :
    BPFixedLevelExclusionStmt := by
  intro d s bds hP B L C₁ κ α
  obtain ⟨C, hC0, hden⟩ := hTD d s bds hP B L C₁ κ α
  obtain ⟨hd, hs1, hs2, hb⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set V1 : ℝ := (volume : Measure (OneParticle d)).real (Metric.ball 0 1) with hV1
  have hV10 : 0 ≤ V1 := measureReal_nonneg
  set Kρ : ℝ := C * (2 * Real.sqrt d) ^ d * V1 with hKρ
  have hKρ0 : 0 ≤ Kρ := by positivity
  refine ⟨Kρ, fun K hK M r₀ hr₀ N βs bs g hseq => ?_⟩
  have hK0 : 0 < K := lt_of_le_of_lt hKρ0 hK
  set u := wholeU d s with hu
  have hu0 : 0 < u := by rw [hu]; unfold wholeU; linarith
  have hud : u ≤ d := by rw [hu]; unfold wholeU; linarith
  -- finitely many levels
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hr₀ (by norm_num : (1 / 2 : ℝ) < 1)
  have hlev : ∀ j : ℕ, r₀ < ((2 : ℝ) ^ j)⁻¹ → j ∈ Finset.range J := by
    intro j hj
    rw [Finset.mem_range]
    by_contra hjJ
    push Not at hjJ
    have : ((2 : ℝ) ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ J := by
      rw [← one_div, ← one_div_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjJ
    linarith
  -- per level
  set r : ℕ → ℝ := fun j => ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hr1 : ∀ j, r j ≤ 1 := fun j => inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set a : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (K * r j ^ u) with ha
  have ha0 : ∀ j, a j ≠ 0 := fun j => by
    simp only [ha, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hK0 (Real.rpow_pos_of_pos (hr0 j) u)
  have hlevel : ∀ j : ℕ, Tendsto (fun k => bpNu d s bds N βs bs g k
      {X | a j ≤ tagMeasure X (Metric.closedBall 0 (Real.sqrt d * r j))}) atTop (𝓝 0) := by
    intro j
    set R := Real.sqrt d * r j with hR
    have hR0 : 0 < R := mul_pos (Real.sqrt_pos.2 (by linarith)) (hr0 j)
    have hint := integral_ballBump_le (d := d) hR0
    have hφint0 : 0 ≤ ∫ x, ballBump (d := d) R x := integral_nonneg (ballBump_nonneg R)
    -- `C∫φ < K r^u`
    have hrd : r j ^ d ≤ r j ^ u := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (hr0 j) (hr1 j) hud
    have hlt : C * ∫ x, ballBump (d := d) R x < K * r j ^ u := by
      calc C * ∫ x, ballBump (d := d) R x ≤ C * ((2 * R) ^ d * V1) :=
            mul_le_mul_of_nonneg_left hint hC0
        _ = Kρ * r j ^ d := by rw [hKρ, hR]; ring
        _ < K * r j ^ d := mul_lt_mul_of_pos_right hK (pow_pos (hr0 j) d)
        _ ≤ K * r j ^ u := mul_le_mul_of_nonneg_left hrd hK0.le
    have hmain := hden N βs bs g hseq (ballBump R) (ccNonneg_ballBump hR0)
      (K * r j ^ u - C * ∫ x, ballBump (d := d) R x) (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
      (fun _ => zero_le) (fun k => measure_mono ?_)
    intro X hX
    simp only [mem_ofPred_eq] at hX ⊢
    have hfin : tagMeasure X (Metric.closedBall 0 R) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (subset_univ _)).trans (tagMeasure_univ_le X))
    have h1 : K * r j ^ u ≤ (tagMeasure X (Metric.closedBall 0 R)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).1 hX
    have h2 := measure_closedBall_le_tagPairing hR0 (tagMeasure X) (tagMeasure_univ_le X)
    linarith
  -- sum over the finitely many levels
  have hsum : Tendsto (fun k => ∑ j ∈ Finset.range J, (a j)⁻¹ * bpNu d s bds N βs bs g k
      {X | a j ≤ tagMeasure X (Metric.closedBall 0 (Real.sqrt d * r j))}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ j ∈ Finset.range J, (a j)⁻¹ * 0 by simp]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact ENNReal.Tendsto.const_mul (hlevel j) (Or.inr (ENNReal.inv_ne_top.2 (ha0 j)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun k => ?_)
  -- `ν(⋃ F(r)) ≤ ∑ ν(F(r)) ≤ ∑ (K r^u)^{-1} ν(tag event)`
  calc bpNu d s bds N βs bs g k (fixedLevelEvent s K u M (N k) r₀)
      ≤ bpNu d s bds N βs bs g k
          (⋃ j ∈ Finset.range J, {X | FirstViolation K u M j X}) := by
        refine measure_mono fun X hX => ?_
        obtain ⟨j, -, hj, hFV⟩ := hX
        exact mem_biUnion (hlev j hj) hFV
    _ ≤ ∑ j ∈ Finset.range J, bpNu d s bds N βs bs g k {X | FirstViolation K u M j X} :=
        measure_biUnion_finset_le _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := hTR d s bds ⟨hd, hs1, hs2, hb⟩ B L C₁ κ α K hK0 M j N βs bs g hseq k
        calc bpNu d s bds N βs bs g k {X | FirstViolation K u M j X}
            = (a j)⁻¹ * (a j * bpNu d s bds N βs bs g k {X | FirstViolation K u M j X}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (ha0 j) ENNReal.ofReal_ne_top, one_mul]
          _ ≤ _ := by gcongr

/-! ### Second assembly -/

/-- The clamp `t ↦ max 0 (min 1 ((t − c − ε/2)·2/ε))`. -/
noncomputable def clampFn (c ε t : ℝ) : ℝ := max 0 (min 1 ((t - c - ε / 2) * (2 / ε)))

theorem clampFn_mem (c ε t : ℝ) : 0 ≤ clampFn c ε t ∧ clampFn c ε t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clampFn (c ε : ℝ) : Continuous (clampFn c ε) :=
  continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).sub continuous_const).mul continuous_const))

/-- The clamp of the first coordinate as a bounded continuous function on `Fin 1 → ℝ`. -/
noncomputable def clampBCF (c ε : ℝ) : (Fin 1 → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun v => clampFn c ε (v 0), (continuous_clampFn c ε).comp (continuous_apply 0)⟩ 1
    (fun v w => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      obtain ⟨h1, h2⟩ := clampFn_mem c ε (v 0)
      obtain ⟨h3, h4⟩ := clampFn_mem c ε (w 0)
      rw [abs_le]; constructor <;> linarith)

theorem clampFn_eq_zero {c ε t : ℝ} (hε : 0 < ε) (ht : t ≤ c) : clampFn c ε t = 0 := by
  unfold clampFn
  have : (t - c - ε / 2) * (2 / ε) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact max_eq_left (min_le_of_right_le this)

theorem clampFn_eq_one {c ε t : ℝ} (hε : 0 < ε) (ht : c + ε ≤ t) : clampFn c ε t = 1 := by
  unfold clampFn
  have : 1 ≤ (t - c - ε / 2) * (2 / ε) := by
    rw [mul_div_assoc', le_div_iff₀ hε]; linarith
  rw [min_eq_left this]
  exact max_eq_right zero_le_one

/-- **Tagged density bound in probability** (`BPTaggedDensityStep`) from vague compactness and
the limit density bound (portmanteau, L4018–L4028). -/
theorem taggedDensity_of_limitSteps (hComp : BPTaggedCompactnessStep)
    (hLD : BPLimitDensityBoundStep) : BPTaggedDensityStep := by
  intro d s bds hP B L C₁ κ α
  obtain ⟨C, hC0, hD⟩ := hLD d s bds hP B L C₁ κ α
  refine ⟨C, hC0, fun N βs bs g hseq φ hφ ε hε => ?_⟩
  obtain ⟨hφc, hφcs, hφ0⟩ := hφ
  have hνP := bpNu_isProbability hP hseq
  set c : ℝ := C * ∫ x, φ x with hc
  set Φ := clampBCF c ε with hΦ
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ψ, -, hσ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
  set σ : ℕ → ℕ := ns ∘ ψ with hσdef
  obtain ⟨τ, hτ, Θ, hΘ, hmass, hlim⟩ := hComp d (fun k => N (σ k))
    (fun k => bpNu d s bds N βs bs g (σ k)) (fun k => hνP (σ k))
    (fun k => lt_of_lt_of_le two_pos (hseq.2.1 (σ k)))
  have hae := hD N βs bs g hseq (σ ∘ τ) (hσ.comp hτ) Θ hΘ hmass hlim
  refine ⟨fun n => ψ (τ n), ?_⟩
  -- the limit of the cylinder expectation is `0`
  have hcyl := hlim 1 (fun _ => φ) (fun _ => ⟨hφc, hφcs, hφ0⟩) Φ
  have hzero : ∫ μ, Φ (fun _ : Fin 1 => tagPairing μ φ) ∂Θ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with μ hμ
    show clampFn c ε (tagPairing μ φ) = 0
    refine clampFn_eq_zero hε ?_
    have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφcs
    have hle : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ ENNReal.ofReal c := by
      calc ∫⁻ x, ENNReal.ofReal (φ x) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂(ENNReal.ofReal C • (volume : Measure (OneParticle d))) :=
            lintegral_mono' hμ le_rfl
        _ = ENNReal.ofReal C * ENNReal.ofReal (∫ x, φ x) := by
            rw [lintegral_smul_measure, ofReal_integral_eq_lintegral_ofReal hφi
              (ae_of_all _ hφ0)]; rfl
        _ = ENNReal.ofReal c := by rw [← ENNReal.ofReal_mul hC0]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (integral_nonneg hφ0)) hle
  rw [hzero] at hcyl
  have hcyl' := ENNReal.tendsto_ofReal hcyl
  rw [ENNReal.ofReal_zero] at hcyl'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcyl'
    (fun _ => zero_le) (fun n => ?_)
  -- `ν(⟨μ̃,φ⟩ ≥ c + ε) ≤ E_ν Φ(⟨μ̃,φ⟩)`
  set k := σ (τ n) with hk
  have hcont : Continuous fun X : ParticleConfig d (N k) =>
      Φ (fun _ : Fin 1 => tagPairing (tagMeasure X) φ) :=
    Φ.continuous.comp (continuous_pi fun _ => continuous_tagPairing hφc hφ0)
  have hΦ0 : ∀ X : ParticleConfig d (N k), 0 ≤ Φ (fun _ : Fin 1 => tagPairing (tagMeasure X) φ) :=
    fun X => (clampFn_mem c ε _).1
  have hΦ1 : ∀ X : ParticleConfig d (N k), Φ (fun _ : Fin 1 => tagPairing (tagMeasure X) φ) ≤ 1 :=
    fun X => (clampFn_mem c ε _).2
  have := hνP k
  have hintΦ : Integrable (fun X : ParticleConfig d (N k) =>
      Φ (fun _ : Fin 1 => tagPairing (tagMeasure X) φ)) (bpNu d s bds N βs bs g k) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 X)]; exact hΦ1 X
  rw [ofReal_integral_eq_lintegral_ofReal hintΦ (ae_of_all _ hΦ0)]
  calc bpNu d s bds N βs bs g k {X | c + ε ≤ tagPairing (tagMeasure X) φ}
      ≤ bpNu d s bds N βs bs g k
          {X | 1 ≤ ENNReal.ofReal (Φ (fun _ : Fin 1 => tagPairing (tagMeasure X) φ))} := by
        refine measure_mono fun X hX => ?_
        simp only [mem_ofPred_eq] at hX ⊢
        show 1 ≤ ENNReal.ofReal (clampFn c ε (tagPairing (tagMeasure X) φ))
        rw [clampFn_eq_one hε hX, ENNReal.ofReal_one]
    _ = 1 * bpNu d s bds N βs bs g k
          {X | 1 ≤ ENNReal.ofReal (Φ (fun _ : Fin 1 => tagPairing (tagMeasure X) φ))} :=
        (one_mul _).symm
    _ ≤ ∫⁻ X, ENNReal.ofReal (Φ (fun _ : Fin 1 => tagPairing (tagMeasure X) φ))
          ∂(bpNu d s bds N βs bs g k) :=
        mul_meas_ge_le_lintegral₀ hcont.measurable.ennreal_ofReal.aemeasurable 1

end RieszPoincare.Providers.BPFixed
