module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.Moment

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#limit-u-energy` (L666–L682)

* `torusDist_eq_sqrt_norm`, `continuous_torusDist`: the torus distance is `√(∑ ‖x_j - y_j‖²)`
  (`AddCircle` norms), hence continuous.
* `kerTrunc u r = (max ρ r)^{-u}`: the continuous truncation (`= min(D, ρ^{-u})`, `D = r^{-u}`,
  with value `D` on the diagonal, L672–L676); `pairEnergyTrunc u r μ = ∬ kerTrunc dμ dμ`, a
  bounded continuous function on `𝒫(𝕋^d)` (continuity of `μ ↦ μ ⊗ μ`).
* `limitUEnergy : LimitUEnergyStmt` — PROVED: the eventual moment bound from
  `uMoment_smoothRef` (`β_N ≥ β/2`, `E_P(f_N) → 0`), weak convergence for each truncation,
  monotone convergence as `r ↓ 0`, and finiteness / no atoms `Π`-a.e.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.MacroBnd

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-! ### The torus distance is continuous -/

theorem torusDist_eq_sqrt_norm (x y : UnitAddTorus (Fin d)) :
    torusDist x y = Real.sqrt (∑ j, ‖(x - y) j‖ ^ 2) := by
  rw [torusDist_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := abs_shortLift_le (x - y) j
  have hproj : (((shortLift d (x - y) j : ℝ)) : UnitAddCircle) = (x - y) j :=
    congrFun (torusProj_shortLift (x - y)) j
  rw [← hproj, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hc),
    Real.norm_eq_abs]

theorem continuous_torusDist :
    Continuous (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => torusDist p.1 p.2) := by
  have e : (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => torusDist p.1 p.2) =
      fun p => Real.sqrt (∑ j, ‖(p.1 - p.2) j‖ ^ 2) := funext fun p => torusDist_eq_sqrt_norm _ _
  rw [e]
  exact (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_fst.sub continuous_snd)).norm.pow 2).sqrt

theorem torusDist_self (x : UnitAddTorus (Fin d)) : torusDist x x = 0 := by
  rw [torusDist_eq_sqrt_norm]; simp

/-! ### Truncated kernels -/

/-- `(max ρ(x, y) r)^{-u}`. -/
noncomputable def kerTrunc (u r : ℝ) (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) : ℝ :=
  (max (torusDist p.1 p.2) r) ^ (-u)

theorem continuous_kerTrunc {u r : ℝ} (hr : 0 < r) :
    Continuous (kerTrunc (d := d) u r) :=
  (continuous_torusDist.max continuous_const).rpow_const fun _ =>
    Or.inl (ne_of_gt (lt_max_of_lt_right hr))

theorem kerTrunc_nonneg (u r : ℝ) (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) :
    0 ≤ kerTrunc u r p :=
  Real.rpow_nonneg ((torusDist_nonneg _ _).trans (le_max_left _ _)) _

theorem kerTrunc_le {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r)
    (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) : kerTrunc u r p ≤ r ^ (-u) :=
  Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (by linarith)

theorem kerTrunc_le_of_ne {u r : ℝ} (hu : 0 ≤ u) {x y : UnitAddTorus (Fin d)} (hxy : x ≠ y) :
    kerTrunc u r (x, y) ≤ torusDist x y ^ (-u) :=
  Real.rpow_le_rpow_of_nonpos (torusDist_pos hxy) (le_max_left _ _) (by linarith)

/-- The weak topology on `𝒫(𝕋^d × 𝕋^d)` (the canonical instance, named explicitly because
instance search does not find it here; used only as a local instance). -/
noncomputable def topPMProd :
    TopologicalSpace (ProbabilityMeasure (UnitAddTorus (Fin d) × UnitAddTorus (Fin d))) :=
  @ProbabilityMeasure.instTopologicalSpace _ _ _ Prod.opensMeasurableSpace

/-- The product topology on `𝒫(𝕋^d) × 𝒫(𝕋^d)` (canonical; local instance only). -/
noncomputable def topPMPair : TopologicalSpace
    (ProbabilityMeasure (UnitAddTorus (Fin d)) × ProbabilityMeasure (UnitAddTorus (Fin d))) :=
  instTopologicalSpaceProd

attribute [local instance] topPMProd topPMPair

/-- The truncated kernel as a bounded continuous function. -/
noncomputable def kerBCF (u r : ℝ) (hr : 0 < r) :
    (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨kerTrunc u r, continuous_kerTrunc hr⟩

/-- `∬ (max ρ r)^{-u} dμ dμ` (as an integral over `μ ⊗ μ`). -/
noncomputable def pairEnergyTrunc (u r : ℝ) (μ : EmpSpace d) : ℝ :=
  ∫ p, kerTrunc u r p ∂(μ.toMeasure.prod μ.toMeasure)

theorem integrable_kerTrunc {u r : ℝ} (hr : 0 < r)
    (ν : Measure (UnitAddTorus (Fin d) × UnitAddTorus (Fin d))) [IsFiniteMeasure ν] :
    Integrable (kerTrunc u r) ν :=
  (kerBCF (d := d) u r hr).integrable ν

theorem continuous_pairEnergyTrunc {u r : ℝ} (hr : 0 < r) :
    Continuous (pairEnergyTrunc (d := d) u r) := by
  have h1 := @ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) _ _ Prod.opensMeasurableSpace
    (kerBCF (d := d) u r hr)
  have h2 : Continuous (fun μ : ProbabilityMeasure (UnitAddTorus (Fin d)) =>
      ProbabilityMeasure.prod μ μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact h1.comp h2

theorem pairEnergyTrunc_nonneg (u r : ℝ) (μ : EmpSpace d) : 0 ≤ pairEnergyTrunc u r μ := by
  unfold pairEnergyTrunc
  exact integral_nonneg fun p => kerTrunc_nonneg u r p

theorem pairEnergyTrunc_le {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (μ : EmpSpace d) :
    pairEnergyTrunc u r μ ≤ r ^ (-u) := by
  unfold pairEnergyTrunc
  refine (integral_mono_of_nonneg (Eventually.of_forall fun p => kerTrunc_nonneg u r p)
    (integrable_const _) (Eventually.of_forall fun p => kerTrunc_le hu hr p)).trans ?_
  simp

/-- The truncated pair energy as a bounded continuous function on `𝒫(𝕋^d)`. -/
noncomputable def pairEnergyBCF (u r : ℝ) (hr : 0 < r) : EmpSpace d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨pairEnergyTrunc u r, continuous_pairEnergyTrunc hr⟩

/-- At an empirical measure: `N^{-2} ∑_{i,j} (max ρ_{ij} r)^{-u}`. -/
theorem pairEnergyTrunc_emp {n : ℕ} (hn : n ≠ 0) {u r : ℝ} (hr : 0 < r)
    (X : Fin n → UnitAddTorus (Fin d)) :
    pairEnergyTrunc u r (emp X) = (n : ℝ)⁻¹ * ∑ i, ((n : ℝ)⁻¹ * ∑ j, kerTrunc u r (X i, X j)) := by
  unfold pairEnergyTrunc
  rw [emp_toMeasure hn X]
  have : IsProbabilityMeasure (empMeasure X) := isProbabilityMeasure_empMeasure hn X
  rw [integral_prod (kerTrunc u r) (integrable_kerTrunc hr _)]
  have hin : ∀ x, ∫ y, kerTrunc u r (x, y) ∂(empMeasure X) =
      (n : ℝ)⁻¹ * ∑ j, kerTrunc u r (x, X j) := fun x => by
    have := integral_empMeasure X (BoundedContinuousFunction.mkOfCompact
      ⟨fun y => kerTrunc u r (x, y), (continuous_kerTrunc hr).comp (Continuous.prodMk_right x)⟩)
    simpa using this
  simp_rw [hin]
  have := integral_empMeasure X (BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (n : ℝ)⁻¹ * ∑ j, kerTrunc u r (x, X j), continuous_const.mul
      (continuous_finsetSum _ fun j _ =>
        (continuous_kerTrunc hr).comp (Continuous.prodMk_left (X j)))⟩)
  simpa using this

/-- Off the collision set, the truncated empirical energy is at most the off-diagonal
`u`-sum plus the diagonal `r^{-u}/N`. -/
theorem pairEnergyTrunc_emp_le {n : ℕ} (hn : n ≠ 0) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r)
    (X : Fin n → UnitAddTorus (Fin d)) (hX : ∀ i j, i ≠ j → X i ≠ X j) :
    pairEnergyTrunc u r (emp X) ≤
      ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) +
        r ^ (-u) / n := by
  rw [pairEnergyTrunc_emp hn hr]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpt : ∀ i j, kerTrunc u r (X i, X j) ≤
      (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) + (if i = j then r ^ (-u) else 0) :=
    fun i j => by
      by_cases h : i = j
      · subst h; simp [kerTrunc_le hu hr]
      · simp only [if_pos h, if_neg h, add_zero]
        exact kerTrunc_le_of_ne hu (hX i j h)
  have hsum : ∑ i, ∑ j, kerTrunc u r (X i, X j) ≤
      ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) + n * r ^ (-u) := by
    calc ∑ i, ∑ j, kerTrunc u r (X i, X j)
        ≤ ∑ i, ∑ j, ((if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) +
            (if i = j then r ^ (-u) else 0)) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ = _ := by
          have hd : ∑ i : Fin n, ∑ j : Fin n, (if i = j then r ^ (-u) else 0) = n * r ^ (-u) := by
            simp
          rw [sum_congr rfl fun i _ => sum_add_distrib, sum_add_distrib, hd]
  have e : (n : ℝ)⁻¹ * ∑ i, ((n : ℝ)⁻¹ * ∑ j, kerTrunc u r (X i, X j)) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, kerTrunc u r (X i, X j) := by
    rw [← mul_sum]; field_simp
  rw [e]
  calc ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, kerTrunc u r (X i, X j)
      ≤ ((n : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) +
          n * r ^ (-u)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

/-! ### Monotone convergence `r ↓ 0` -/

/-- `r_n = 1/(n+1)`. -/
noncomputable def rSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rSeq_pos (n : ℕ) : 0 < rSeq n := by unfold rSeq; positivity

theorem rSeq_anti : Antitone rSeq := fun n m h => by
  unfold rSeq
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

theorem tendsto_rSeq : Tendsto rSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem iSup_kerTrunc {u : ℝ} (hu : 0 < u) (t : ℝ) (ht : 0 ≤ t) :
    ⨆ n, ENNReal.ofReal ((max t (rSeq n)) ^ (-u)) = (ENNReal.ofReal t) ^ (-u) := by
  refine iSup_eq_of_tendsto (fun n m h => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right (rSeq_pos m))
      (max_le_max le_rfl (rSeq_anti h)) (by linarith))) ?_
  have e : ∀ n, ENNReal.ofReal ((max t (rSeq n)) ^ (-u)) =
      (ENNReal.ofReal (max t (rSeq n))) ^ (-u) := fun n =>
    (ENNReal.ofReal_rpow_of_pos (lt_max_of_lt_right (rSeq_pos n))).symm
  simp_rw [e]
  refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  have := (continuous_const (y := t)).max continuous_id |>.tendsto 0 |>.comp tendsto_rSeq
  simpa [max_eq_left ht, Function.comp_def] using this

theorem uEnergy_eq_iSup {u : ℝ} (hu : 0 < u) (μ : EmpSpace d) :
    uEnergy u μ = ⨆ n, ENNReal.ofReal (pairEnergyTrunc u (rSeq n) μ) := by
  set ν : Measure (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) := μ.toMeasure.prod μ.toMeasure
  have hmeasK : ∀ n, Measurable (fun p => ENNReal.ofReal (kerTrunc (d := d) u (rSeq n) p)) :=
    fun n => ENNReal.measurable_ofReal.comp (continuous_kerTrunc (rSeq_pos n)).measurable
  have hmeasE : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      (ENNReal.ofReal (torusDist p.1 p.2)) ^ (-u)) :=
    (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp continuous_torusDist)).measurable
  have h1 : uEnergy u μ = ∫⁻ p, (ENNReal.ofReal (torusDist p.1 p.2)) ^ (-u) ∂ν := by
    rw [uEnergy, lintegral_prod _ hmeasE.aemeasurable]
  have h2 : ∀ p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d),
      (ENNReal.ofReal (torusDist p.1 p.2)) ^ (-u) =
        ⨆ n, ENNReal.ofReal (kerTrunc u (rSeq n) p) := fun p =>
    (iSup_kerTrunc hu _ (torusDist_nonneg _ _)).symm
  rw [h1]
  simp_rw [h2]
  rw [lintegral_iSup (f := fun n p => ENNReal.ofReal (kerTrunc (d := d) u (rSeq n) p)) hmeasK (fun n m h p => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right (rSeq_pos m))
      (max_le_max le_rfl (rSeq_anti h)) (by linarith)))]
  refine iSup_congr fun n => ?_
  rw [pairEnergyTrunc, ofReal_integral_eq_lintegral_ofReal
    (integrable_kerTrunc (rSeq_pos n) _)
    (Eventually.of_forall fun p => kerTrunc_nonneg u _ p)]

theorem measurable_uEnergy {u : ℝ} (hu : 0 < u) : Measurable (uEnergy (d := d) u) := by
  have e : uEnergy (d := d) u = fun μ => ⨆ n, ENNReal.ofReal (pairEnergyTrunc u (rSeq n) μ) :=
    funext fun μ => uEnergy_eq_iSup hu μ
  rw [e]
  exact Measurable.iSup fun n =>
    ENNReal.measurable_ofReal.comp (continuous_pairEnergyTrunc (rSeq_pos n)).measurable

/-- A measure of finite `u`-energy has no atoms. -/
theorem measure_singleton_eq_zero {u : ℝ} (hu : 0 < u) {μ : EmpSpace d}
    (hμ : uEnergy u μ ≠ ⊤) (x : UnitAddTorus (Fin d)) : μ.toMeasure {x} = 0 := by
  by_contra hx
  apply hμ
  have hmeasE : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      (ENNReal.ofReal (torusDist p.1 p.2)) ^ (-u)) :=
    (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp continuous_torusDist)).measurable
  rw [uEnergy, ← lintegral_prod _ hmeasE.aemeasurable, eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ⊤ * (μ.toMeasure.prod μ.toMeasure) ({x} ×ˢ {x}) := by
        rw [Measure.prod_prod, ENNReal.top_mul (mul_ne_zero hx hx)]
    _ = ∫⁻ p, ({x} ×ˢ {x} : Set (UnitAddTorus (Fin d) × UnitAddTorus (Fin d))).indicator
          (fun _ => ⊤) p ∂(μ.toMeasure.prod μ.toMeasure) := by
        rw [lintegral_indicator_const ((measurableSet_singleton x).prod
          (measurableSet_singleton x))]
    _ ≤ _ := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ ({x} ×ˢ {x} : Set (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)))
        · rw [indicator_of_mem hp]
          obtain ⟨h1, h2⟩ := hp
          simp only [mem_singleton_iff] at h1 h2
          rw [h1, h2, torusDist_self, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_neg (by linarith)]
        · rw [indicator_of_notMem hp]; exact zero_le

/-! ### The node -/

/-- **`eq:macrobnd#limit-u-energy`** (L666–L682). -/
theorem limitUEnergy : LimitUEnergyStmt := by
  intro d hd s a B L κ α hs hsd ha hL βlim hβlim
  obtain ⟨C₀, hC₀⟩ := uMoment_smoothRef hd hs hsd ha hL (B := B) (κ := κ) (α := α)
  set u : ℝ := ((d : ℝ) + s) / 2 with hu_def
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 0 < u := by rw [hu_def]; linarith
  set C : ℝ := 2 * |C₀| / (βlim / 2) with hC_def
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, fun N β b b₁ b₂ b₃ c₀ f φ Q hML => ?_⟩
  obtain ⟨hbad, hφ, hconv, hβconv⟩ := hML
  obtain ⟨hNt, hN2, hβ, href, hcore, -, -, hnorm, hE⟩ := hbad
  have hEφ := hE.comp hφ.tendsto_atTop
  -- (a) the eventual moment bound
  have hA : ∀ᶠ k in atTop, ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
      ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)
      ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) ≤ C := by
    filter_upwards [hβconv.eventually (lt_mem_nhds (by linarith : βlim / 2 < βlim)),
      hEφ.eventually (ge_mem_nhds zero_lt_one)] with k hk1 hk2
    simp only [Function.comp] at hk2
    set I := ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
      ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)
      ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))
    have h1 := hC₀ (N (φ k)) (hN2 (φ k)) (β (φ k)) (hβ (φ k)).1 (hβ (φ k)).2 _ _ _ _ _
      (href (φ k)) (f (φ k)) (hcore (φ k)) (hnorm (φ k))
    have hE0 : 0 ≤ energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) :=
      integral_nonneg fun X => sq_nonneg _
    have hβpos : 0 < β (φ k) := by linarith
    have h2 : β (φ k) * I ≤ 2 * |C₀| := by
      have e : β (φ k) * I = β (φ k) / (N (φ k) : ℝ) ^ 2 * ∫ X, f (φ k) X ^ 2 *
          ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) := by
        simp only [I]; ring
      rw [e]
      refine h1.trans ?_
      calc C₀ * (1 + energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
          ≤ |C₀| * (1 + energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) :=
            mul_le_mul_of_nonneg_right (le_abs_self C₀) (by linarith)
        _ ≤ |C₀| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C₀)
        _ = 2 * |C₀| := by ring
    have h3 : I ≤ 2 * |C₀| / β (φ k) := by
      rw [le_div_iff₀ hβpos]; linarith
    exact h3.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hk1.le)
  -- (b) each truncation passes to the limit
  have hNφ : Tendsto (fun k => (N (φ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hNt.comp hφ.tendsto_atTop)
  have hB : ∀ n, ∫ μ, pairEnergyTrunc u (rSeq n) μ ∂(Q : Measure (EmpSpace d)) ≤ C := by
    intro n
    have hr := rSeq_pos n
    have hlim := hconv (pairEnergyBCF u (rSeq n) hr)
    simp only [pairEnergyBCF, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] at hlim
    have hR : Tendsto (fun k => C + rSeq n ^ (-u) / (N (φ k) : ℝ)) atTop (𝓝 (C + 0)) :=
      tendsto_const_nhds.add (hNφ.const_div_atTop _)
    rw [add_zero] at hR
    refine le_of_tendsto_of_tendsto hlim hR ?_
    filter_upwards [hA] with k hk
    set P := smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))
    have hn : N (φ k) ≠ 0 := by have := hN2 (φ k); omega
    have hIu := integrable_sq_offDiag (p := u) hd hs hsd ha (hβ (φ k)).1 (href (φ k))
      (hcore (φ k)) (by rw [hu_def]; linarith)
    have hI2 := integrable_sq_smoothCore hd hs hsd ha (hβ (φ k)).1 (href (φ k)) (hcore (φ k))
    have hcoll : ∀ᵐ X ∂P, ∀ i j, i ≠ j → X i ≠ X j := by
      have h0 := TorusIBP.canonicalLaw_collisionSet (N := N (φ k)) (by omega : 1 ≤ d)
        (RieszKernel d s a 0) (fun x => Real.exp (b (φ k) x)) (β (φ k))
      rw [ae_iff]
      refine measure_mono_null (fun X hX => ?_) h0
      have hX' : ¬ ∀ i j, i ≠ j → X i ≠ X j := hX
      push Not at hX'
      obtain ⟨i, j, hij, hX⟩ := hX'
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j, h, hX⟩
      · exact ⟨j, i, h, hX.symm⟩
    have hle : ∫ X, f (φ k) X ^ 2 * pairEnergyTrunc u (rSeq n) (emp X) ∂P ≤
        ∫ X, (((N (φ k) : ℝ) ^ 2)⁻¹ * (f (φ k) X ^ 2 *
          ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)) +
          rSeq n ^ (-u) / (N (φ k) : ℝ) * f (φ k) X ^ 2) ∂P := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun X =>
          mul_nonneg (sq_nonneg _) (pairEnergyTrunc_nonneg _ _ _))
        ((hIu.const_mul _).add (hI2.const_mul _)) ?_
      filter_upwards [hcoll] with X hX
      have := pairEnergyTrunc_emp_le hn hu.le hr X hX
      calc f (φ k) X ^ 2 * pairEnergyTrunc u (rSeq n) (emp X)
          ≤ f (φ k) X ^ 2 * (((N (φ k) : ℝ) ^ 2)⁻¹ *
            ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) +
              rSeq n ^ (-u) / (N (φ k) : ℝ)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by ring
    rw [integral_add (hIu.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul,
      hnorm (φ k), mul_one] at hle
    linarith
  -- monotone convergence in `r`
  have hlint : ∫⁻ μ, uEnergy u μ ∂(Q : Measure (EmpSpace d)) ≤ ENNReal.ofReal C := by
    simp_rw [uEnergy_eq_iSup hu]
    rw [lintegral_iSup (f := fun n μ => ENNReal.ofReal (pairEnergyTrunc u (rSeq n) μ))
      (fun n => ENNReal.measurable_ofReal.comp
      (continuous_pairEnergyTrunc (rSeq_pos n)).measurable)
      (fun n m h μ => ENNReal.ofReal_le_ofReal (integral_mono
        (integrable_kerTrunc (rSeq_pos n) _)
        (integrable_kerTrunc (rSeq_pos m) _)
        fun p => Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right (rSeq_pos m))
          (max_le_max le_rfl (rSeq_anti h)) (by linarith)))]
    refine iSup_le fun n => ?_
    have hint : Integrable (pairEnergyTrunc (d := d) u (rSeq n)) (Q : Measure (EmpSpace d)) :=
      (pairEnergyBCF (d := d) u (rSeq n) (rSeq_pos n)).integrable _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun μ => pairEnergyTrunc_nonneg _ _ μ)]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hfin : ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), uEnergy u μ ≠ ⊤ :=
    (ae_lt_top (measurable_uEnergy hu) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint)).mono
      fun μ h => h.ne
  exact ⟨hA, hlint, hfin, hfin.mono fun μ hμ x => measure_singleton_eq_zero hu hμ x⟩

end RieszPoincare.Providers.SmoothCase.MacroBnd
