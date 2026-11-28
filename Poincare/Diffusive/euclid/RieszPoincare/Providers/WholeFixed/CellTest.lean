import RieszPoincare.Providers.WholeMain.Interfaces
import RieszPoincare.Providers.EuclidMacro.Statement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false

/-!
# Continuous majorants of dyadic cells (portmanteau step of `sec:closeeu#fixed-scale-exclusion`)

For the level-`j` dyadic cell with index `κ` we build a bounded continuous `φ` with
`1_{cell} ≤ φ ≤ 1` supported in the closed box enlarged by `δ`, so that
`∫ φ ρ ≤ ‖ρ‖_∞ (2^{-j} + 2δ)^d` and `⟨μ_N, φ⟩ ≥ N^{-1} #(cell)` (source L3359–L3363: "each such
`Q` is a continuity set for the limiting empirical densities"; we use an outer continuous
majorant instead of the continuous mapping theorem — a proof-route deviation in form only).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszPoincare.Providers.WholeFixed

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain RieszPoincare.EuclidMacro

variable {d : ℕ}

/-- Lower corner of the level-`j` dyadic cell `κ`, moved out by `δ`. -/
noncomputable def cellLo (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) : Fin d → ℝ :=
  fun l => (κ l : ℝ) / 2 ^ j - δ

/-- Upper corner of the level-`j` dyadic cell `κ`, moved out by `δ`. -/
noncomputable def cellHi (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) : Fin d → ℝ :=
  fun l => ((κ l : ℝ) + 1) / 2 ^ j + δ

/-- The closed dyadic box enlarged by `δ`. -/
def cellBox (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) : Set (OneParticle d) :=
  (WithLp.ofLp : OneParticle d → (Fin d → ℝ)) ⁻¹' Icc (cellLo j κ δ) (cellHi j κ δ)

lemma mem_cellBox {j : ℕ} {κ : Fin d → ℤ} {δ : ℝ} {x : OneParticle d} :
    x ∈ cellBox j κ δ ↔ ∀ l, (κ l : ℝ) / 2 ^ j - δ ≤ x l ∧ x l ≤ ((κ l : ℝ) + 1) / 2 ^ j + δ := by
  simp only [cellBox, mem_preimage, mem_Icc, Pi.le_def, cellLo, cellHi]
  exact ⟨fun h l => ⟨h.1 l, h.2 l⟩, fun h => ⟨fun l => (h l).1, fun l => (h l).2⟩⟩

lemma measurableSet_cellBox (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) : MeasurableSet (cellBox j κ δ) :=
  measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable

lemma volume_cellBox (j : ℕ) (κ : Fin d → ℤ) {δ : ℝ} :
    volume (cellBox j κ δ) = ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ + 2 * δ) ^ d := by
  rw [cellBox, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have e : ∀ l : Fin d, cellHi j κ δ l - cellLo j κ δ l = ((2 : ℝ) ^ j)⁻¹ + 2 * δ := by
    intro l; simp only [cellHi, cellLo]; field_simp; ring
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma measureReal_cellBox (j : ℕ) (κ : Fin d → ℤ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (cellBox j κ δ) = (((2 : ℝ) ^ j)⁻¹ + 2 * δ) ^ d := by
  rw [measureReal_def, volume_cellBox, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

/-- A particle in the dyadic cell `κ` lies in the closed box. -/
lemma mem_cellBox_of_dyadicIndex {j : ℕ} {κ : Fin d → ℤ} {x : OneParticle d}
    (h : dyadicIndex j x = κ) : x ∈ cellBox j κ 0 := by
  rw [mem_cellBox]
  intro l
  have hl : ⌊(2 : ℝ) ^ j * x l⌋ = κ l := congrFun h l
  have h1 := Int.floor_le ((2 : ℝ) ^ j * x l)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ j * x l)
  rw [hl] at h1 h2
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  constructor
  · rw [sub_zero, div_le_iff₀ hp]; linarith
  · rw [add_zero, le_div_iff₀ hp]; linarith

lemma cellBox_nonempty (j : ℕ) (κ : Fin d → ℤ) : (cellBox j κ 0).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun l => (κ l : ℝ) / 2 ^ j), ?_⟩
  rw [mem_cellBox]
  intro l
  simp only [sub_zero, add_zero, le_refl, true_and]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma mem_cellBox_of_infDist_lt {j : ℕ} {κ : Fin d → ℤ} {δ : ℝ} {x : OneParticle d}
    (h : Metric.infDist x (cellBox j κ 0) < δ) : x ∈ cellBox j κ δ := by
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (cellBox_nonempty j κ)).1 h
  rw [mem_cellBox] at hy ⊢
  intro l
  have hl : |x l - y l| < δ := by
    have := PiLp.norm_apply_le (x - y) l
    rw [dist_eq_norm] at hxy
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith
  rw [abs_lt] at hl
  obtain ⟨h1, h2⟩ := hy l
  constructor <;> linarith

/-- The test function `max 0 (min 1 (1 − dist(x, cell)/δ))`. -/
noncomputable def cellTestFun (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) (x : OneParticle d) : ℝ :=
  max 0 (min 1 (1 - Metric.infDist x (cellBox j κ 0) / δ))

lemma continuous_cellTestFun (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) :
    Continuous (cellTestFun j κ δ) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub ((Metric.continuous_infDist_pt _).div_const δ)))

lemma cellTestFun_nonneg (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) (x : OneParticle d) :
    0 ≤ cellTestFun j κ δ x := le_max_left _ _

lemma cellTestFun_le_one (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) (x : OneParticle d) :
    cellTestFun j κ δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cellTestFun_eq_one {j : ℕ} {κ : Fin d → ℤ} {δ : ℝ} {x : OneParticle d}
    (hx : x ∈ cellBox j κ 0) : cellTestFun j κ δ x = 1 := by
  simp [cellTestFun, Metric.infDist_zero_of_mem hx]

lemma cellTestFun_eq_zero {j : ℕ} {κ : Fin d → ℤ} {δ : ℝ} (hδ : 0 < δ) {x : OneParticle d}
    (hx : x ∉ cellBox j κ δ) : cellTestFun j κ δ x = 0 := by
  have h : δ ≤ Metric.infDist x (cellBox j κ 0) :=
    not_lt.1 fun h => hx (mem_cellBox_of_infDist_lt h)
  have : 1 - Metric.infDist x (cellBox j κ 0) / δ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hδ]; linarith
  simp only [cellTestFun]
  exact max_eq_left ((min_le_right _ _).trans this)

/-- The cell test as a bounded continuous function. -/
noncomputable def cellTest (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) :
    BoundedContinuousFunction (OneParticle d) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨cellTestFun j κ δ, continuous_cellTestFun j κ δ⟩ 1
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      have := cellTestFun_nonneg j κ δ x
      have := cellTestFun_nonneg j κ δ y
      have := cellTestFun_le_one j κ δ x
      have := cellTestFun_le_one j κ δ y
      constructor <;> linarith

@[simp] lemma cellTest_apply (j : ℕ) (κ : Fin d → ℤ) (δ : ℝ) (x : OneParticle d) :
    cellTest j κ δ x = cellTestFun j κ δ x := rfl

/-- `∫ φ ρ ≤ ‖ρ‖_∞ (2^{-j} + 2δ)^d`. -/
lemma integral_cellTest_mul_le {j : ℕ} {κ : Fin d → ℤ} {δ : ℝ} (hδ : 0 < δ)
    {ρ : OneParticle d → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) {Kρ : ℝ} (hρK : ∀ x, ρ x ≤ Kρ) :
    ∫ x, cellTest j κ δ x * ρ x ≤ Kρ * (((2 : ℝ) ^ j)⁻¹ + 2 * δ) ^ d := by
  have hKρ : 0 ≤ Kρ := (hρ0 0).trans (hρK 0)
  have hms := measurableSet_cellBox j κ δ
  have hfin : volume (cellBox j κ δ) ≠ ∞ := by
    rw [volume_cellBox]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hint : Integrable ((cellBox j κ δ).indicator fun _ => Kρ) :=
    (integrable_indicator_iff hms).2 (integrableOn_const hfin)
  have hle : ∀ x, cellTest j κ δ x * ρ x ≤ (cellBox j κ δ).indicator (fun _ => Kρ) x := by
    intro x
    rw [cellTest_apply]
    by_cases hx : x ∈ cellBox j κ δ
    · rw [indicator_of_mem hx]
      calc cellTestFun j κ δ x * ρ x ≤ 1 * ρ x :=
            mul_le_mul_of_nonneg_right (cellTestFun_le_one j κ δ x) (hρ0 x)
        _ ≤ Kρ := by rw [one_mul]; exact hρK x
    · rw [indicator_of_notMem hx, cellTestFun_eq_zero hδ hx, zero_mul]
  calc ∫ x, cellTest j κ δ x * ρ x ≤ ∫ x, (cellBox j κ δ).indicator (fun _ => Kρ) x :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun x => mul_nonneg (cellTestFun_nonneg j κ δ x) (hρ0 x))
          hint (Eventually.of_forall hle)
    _ = Kρ * (((2 : ℝ) ^ j)⁻¹ + 2 * δ) ^ d := by
        rw [integral_indicator_const _ hms, measureReal_cellBox j κ hδ.le, smul_eq_mul, mul_comm]

/-- `#(cell) ≤ ∑ᵢ φ(xᵢ)`, hence `N^{-1}#(cell) ≤ ⟨μ_N, φ⟩`. -/
lemma cellCount_le_empiricalPairing {N : ℕ} (X : ParticleConfig d N) (j : ℕ) (κ : Fin d → ℤ)
    (δ : ℝ) : (N : ℝ)⁻¹ * (cellCount j κ X : ℝ) ≤ empiricalPairing X (cellTest j κ δ) := by
  unfold empiricalPairing cellCount
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  calc ∑ i ∈ Finset.univ.filter (fun i => dyadicIndex j (ParticlePosition X i) = κ), (1 : ℝ)
      = ∑ i ∈ Finset.univ.filter (fun i => dyadicIndex j (ParticlePosition X i) = κ),
          cellTest j κ δ (ParticlePosition X i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [cellTest_apply, cellTestFun_eq_one
          (mem_cellBox_of_dyadicIndex (Finset.mem_filter.1 hi).2)]
    _ ≤ ∑ i, cellTest j κ δ (ParticlePosition X i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => cellTestFun_nonneg j κ δ _

end RieszPoincare.Providers.WholeFixed
