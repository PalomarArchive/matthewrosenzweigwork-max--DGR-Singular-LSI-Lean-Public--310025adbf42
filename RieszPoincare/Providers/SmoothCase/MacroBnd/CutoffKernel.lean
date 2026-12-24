module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.UEnergy

@[expose] public section

set_option autoImplicit false

/-!
# Kernels continuous off the diagonal: cutoffs and pair functionals

Tools for `eq:macrobnd#diagonal-cutoff` (L684–L697): a continuous cutoff `χ_r` (`= 1` within
`r/2` of `0`, `= 0` beyond `r`), the far part `K (1 - χ_r)` of a kernel continuous off `0`
(continuous on `𝕋^d`, vanishing near `0`), and the pair functional `μ ↦ ∬ H(x - y) dμ dμ` of a
continuous `H`, continuous on `𝒫(𝕋^d)` with the empirical value `N^{-2} ∑_{i,j} H(x_i - x_j)`.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.MacroBnd

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair

variable {d : ℕ}

attribute [local instance] topPMProd topPMPair

theorem torusDist_sub_zero (x y : UnitAddTorus (Fin d)) : torusDist (x - y) 0 = torusDist x y := by
  rw [torusDist_eq, torusDist_eq, sub_zero]

theorem continuous_torusDist_zero : Continuous fun z : UnitAddTorus (Fin d) => torusDist z 0 :=
  continuous_torusDist.comp (continuous_id.prodMk continuous_const)

/-- The cutoff `χ_r(z) = min 1 (max 0 (2 - 2|z|/r))`. -/
noncomputable def cutoff (r : ℝ) (z : UnitAddTorus (Fin d)) : ℝ :=
  min 1 (max 0 (2 - 2 * torusDist z 0 / r))

theorem continuous_cutoff (r : ℝ) : Continuous (cutoff (d := d) r) :=
  continuous_const.min (continuous_const.max (continuous_const.sub
    ((continuous_const.mul continuous_torusDist_zero).div_const r)))

theorem cutoff_nonneg (r : ℝ) (z : UnitAddTorus (Fin d)) : 0 ≤ cutoff r z :=
  le_min zero_le_one (le_max_left _ _)

theorem cutoff_le_one (r : ℝ) (z : UnitAddTorus (Fin d)) : cutoff r z ≤ 1 := min_le_left _ _

theorem cutoff_eq_zero {r : ℝ} (hr : 0 < r) {z : UnitAddTorus (Fin d)}
    (h : r ≤ torusDist z 0) : cutoff r z = 0 := by
  unfold cutoff
  have : 2 - 2 * torusDist z 0 / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one]

theorem cutoff_eq_one {r : ℝ} (hr : 0 < r) {z : UnitAddTorus (Fin d)}
    (h : torusDist z 0 < r / 2) : cutoff r z = 1 := by
  unfold cutoff
  have h1 : 2 * torusDist z 0 / r < 1 := by rw [div_lt_one hr]; linarith
  have h2 : 1 ≤ 2 - 2 * torusDist z 0 / r := by linarith
  rw [max_eq_right (by linarith), min_eq_left h2]

/-- The far part `K (1 - χ_r)`. -/
noncomputable def kfar (K : UnitAddTorus (Fin d) → ℝ) (r : ℝ) (z : UnitAddTorus (Fin d)) : ℝ :=
  K z * (1 - cutoff r z)

theorem kfar_zero (K : UnitAddTorus (Fin d) → ℝ) {r : ℝ} (hr : 0 < r) : kfar K r 0 = 0 := by
  have : torusDist (0 : UnitAddTorus (Fin d)) 0 < r / 2 := by
    rw [torusDist_self]; positivity
  simp [kfar, cutoff_eq_one hr this]

theorem continuous_kfar {K : UnitAddTorus (Fin d) → ℝ} (hK : ContinuousOn K {0}ᶜ) {r : ℝ}
    (hr : 0 < r) : Continuous (kfar K r) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hopen : IsOpen {w : UnitAddTorus (Fin d) | torusDist w 0 < r / 2} :=
      isOpen_lt continuous_torusDist_zero continuous_const
    have hmem : (0 : UnitAddTorus (Fin d)) ∈ {w : UnitAddTorus (Fin d) | torusDist w 0 < r / 2} := by
      simp only [mem_ofPred_eq, torusDist_self]; positivity
    have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 0] kfar K r := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      simp [kfar, cutoff_eq_one hr hw]
    exact continuousAt_const.congr hev
  · exact (hK.continuousAt (isOpen_compl_singleton.mem_nhds hz)).mul
      (continuous_const.sub (continuous_cutoff r)).continuousAt

theorem abs_kfar_le_abs (K : UnitAddTorus (Fin d) → ℝ) (r : ℝ) (z : UnitAddTorus (Fin d)) :
    |kfar K r z| ≤ |K z| := by
  rw [kfar, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_le]; constructor <;> linarith [cutoff_nonneg r z, cutoff_le_one r z]

theorem abs_sub_kfar_le (K : UnitAddTorus (Fin d) → ℝ) {r : ℝ} (hr : 0 < r)
    (z : UnitAddTorus (Fin d)) :
    |K z - kfar K r z| ≤ if torusDist z 0 < r then |K z| else 0 := by
  have e : K z - kfar K r z = K z * cutoff r z := by rw [kfar]; ring
  rw [e, abs_mul, abs_of_nonneg (cutoff_nonneg r z)]
  split_ifs with h
  · exact mul_le_of_le_one_right (abs_nonneg _) (cutoff_le_one r z)
  · rw [cutoff_eq_zero hr (not_lt.1 h), mul_zero]

theorem ck_nonneg {s CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) (hs : 0 < s) : 0 ≤ CK := by
  have := hKb 0
  rw [torusDist_self, Real.zero_rpow (by linarith), add_zero, mul_one] at this
  exact (abs_nonneg _).trans this

theorem abs_kfar_le {s CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) (hs : 0 < s) {r : ℝ} (hr : 0 < r)
    (z : UnitAddTorus (Fin d)) : |kfar K r z| ≤ CK * (1 + (r / 2) ^ (-s)) := by
  have hCK := ck_nonneg hKb hs
  by_cases h : torusDist z 0 < r / 2
  · simp only [kfar, cutoff_eq_one hr h, sub_self, mul_zero, abs_zero]; positivity
  · push Not at h
    refine (abs_kfar_le_abs K r z).trans ((hKb z).trans ?_)
    have : torusDist z 0 ^ (-s) ≤ (r / 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) hCK

/-- A kernel continuous off `0` is measurable. -/
theorem measurable_of_continuousOn_compl {K : UnitAddTorus (Fin d) → ℝ}
    (hK : ContinuousOn K {0}ᶜ) : Measurable K := by
  refine measurable_of_restrict_of_restrict_compl
    (measurableSet_singleton (0 : UnitAddTorus (Fin d))).compl hK.domRestrict.measurable ?_
  rw [compl_compl]
  exact Subsingleton.measurable

/-! ### Pair functionals of continuous kernels -/

/-- `∬ H(x - y) dμ dμ`, as an integral over `μ ⊗ μ`. -/
noncomputable def pairFun (H : UnitAddTorus (Fin d) → ℝ) (μ : EmpSpace d) : ℝ :=
  ∫ p, H (p.1 - p.2) ∂(μ.toMeasure.prod μ.toMeasure)

/-- `(x, y) ↦ H(x - y)` as a bounded continuous function. -/
noncomputable def diffBCF {H : UnitAddTorus (Fin d) → ℝ} (hH : Continuous H) :
    (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => H (p.1 - p.2), hH.comp (continuous_fst.sub continuous_snd)⟩

theorem continuous_pairFun {H : UnitAddTorus (Fin d) → ℝ} (hH : Continuous H) :
    Continuous (pairFun (d := d) H) := by
  have h1 := @ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) _ _ Prod.opensMeasurableSpace (diffBCF hH)
  have h2 : Continuous (fun μ : ProbabilityMeasure (UnitAddTorus (Fin d)) =>
      ProbabilityMeasure.prod μ μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact h1.comp h2

/-- The pair functional as a bounded continuous function on `𝒫(𝕋^d)`. -/
noncomputable def pairFunBCF {H : UnitAddTorus (Fin d) → ℝ} (hH : Continuous H) :
    EmpSpace d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨pairFun H, continuous_pairFun hH⟩

theorem pairFun_emp {n : ℕ} (hn : n ≠ 0) {H : UnitAddTorus (Fin d) → ℝ} (hH : Continuous H)
    (X : Fin n → UnitAddTorus (Fin d)) :
    pairFun H (emp X) = ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, H (X i - X j) := by
  unfold pairFun
  rw [emp_toMeasure hn X]
  have : IsProbabilityMeasure (empMeasure X) := isProbabilityMeasure_empMeasure hn X
  rw [integral_prod (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => H (p.1 - p.2))
    ((diffBCF hH).integrable _)]
  have hin : ∀ x, ∫ y, H (x - y) ∂(empMeasure X) = (n : ℝ)⁻¹ * ∑ j, H (x - X j) := fun x => by
    have := integral_empMeasure X (BoundedContinuousFunction.mkOfCompact
      ⟨fun y => H (x - y), hH.comp (continuous_const.sub continuous_id)⟩)
    simpa using this
  simp_rw [hin]
  have := integral_empMeasure X (BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (n : ℝ)⁻¹ * ∑ j, H (x - X j), continuous_const.mul
      (continuous_finsetSum _ fun j _ => hH.comp (continuous_id.sub continuous_const))⟩)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at this
  rw [this, ← mul_sum]
  field_simp

end RieszPoincare.Providers.SmoothCase.MacroBnd
