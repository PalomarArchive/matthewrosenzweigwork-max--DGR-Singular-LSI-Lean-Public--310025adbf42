module

/-
Graph node `eq:rough-a-bounds` (App. B.3, L5196–L5206): for a continuous, nonnegative,
1-periodic smoothed density `σ` with mass `L = ∫_0^1 σ`, the integrating factor
`a₀(t) = exp(∫_0^t (σ(u) - L) du)` is 1-periodic, satisfies `e^{-L} ≤ a₀ ≤ e^L`,
`a₀' = a₀ (σ - L) ≥ -L e^L`, and `(log a₀)' = σ - L` (so `∂_t log q ≥ -σ` gives
`∂_t log (q a₀) ≥ -L`).
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open intervalIntegral MeasureTheory

/-- The integrating factor `a₀`. -/
noncomputable def integratingFactor (σ : ℝ → ℝ) (L : ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..t, (σ u - L))

variable (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t)
  (hσp : Function.Periodic σ 1)

include hσc hσp in
theorem integratingFactor_periodic :
    Function.Periodic (integratingFactor σ (∫ u in (0 : ℝ)..1, σ u)) 1 := by
  intro t
  set L := ∫ u in (0 : ℝ)..1, σ u
  have hgc : Continuous fun u => σ u - L := hσc.sub continuous_const
  have hgp : Function.Periodic (fun u => σ u - L) 1 := fun u => by simp [hσp u]
  unfold integratingFactor
  congr 1
  rw [← integral_add_adjacent_intervals (hgc.intervalIntegrable 0 t) (hgc.intervalIntegrable t _),
    hgp.intervalIntegral_add_eq t 0, zero_add,
    integral_sub (hσc.intervalIntegrable 0 1) intervalIntegrable_const]
  simp [L]

include hσc hσ0 in
theorem integratingFactor_bounds_Icc (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-(∫ u in (0 : ℝ)..1, σ u)) ≤ integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) t ∧
    integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) t ≤ Real.exp (∫ u in (0 : ℝ)..1, σ u) := by
  set L := ∫ u in (0 : ℝ)..1, σ u
  have hL : 0 ≤ L := integral_nonneg zero_le_one fun u _ => hσ0 u
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..t, σ u := integral_nonneg ht0 fun u _ => hσ0 u
  have hIL : ∫ u in (0 : ℝ)..t, σ u ≤ L := by
    have hadd := integral_add_adjacent_intervals (μ := volume) (hσc.intervalIntegrable 0 t)
      (hσc.intervalIntegrable t 1)
    have : 0 ≤ ∫ u in t..1, σ u := integral_nonneg ht1 fun u _ => hσ0 u
    simp only [L]; linarith
  have hexp : ∫ u in (0 : ℝ)..t, (σ u - L) = (∫ u in (0 : ℝ)..t, σ u) - t * L := by
    rw [integral_sub (hσc.intervalIntegrable 0 t) intervalIntegrable_const]
    simp
  unfold integratingFactor
  rw [hexp]
  constructor <;> apply Real.exp_le_exp.2 <;> nlinarith

include hσc hσ0 hσp in
/-- `e^{-L} ≤ a₀ ≤ e^L` everywhere. -/
theorem integratingFactor_bounds (t : ℝ) :
    Real.exp (-(∫ u in (0 : ℝ)..1, σ u)) ≤ integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) t ∧
    integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) t ≤ Real.exp (∫ u in (0 : ℝ)..1, σ u) := by
  have hper := integratingFactor_periodic σ hσc hσp
  have h := hper.sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at h
  rw [← h]
  exact integratingFactor_bounds_Icc σ hσc hσ0 _ (Int.fract_nonneg t) (Int.fract_lt_one t).le

include hσc in
theorem integratingFactor_hasDerivAt (L t : ℝ) :
    HasDerivAt (integratingFactor σ L) (integratingFactor σ L t * (σ t - L)) t := by
  have hgc : Continuous fun u => σ u - L := hσc.sub continuous_const
  have h := (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact h.exp

include hσc in
theorem log_integratingFactor_hasDerivAt (L t : ℝ) :
    HasDerivAt (fun t => Real.log (integratingFactor σ L t)) (σ t - L) t := by
  have hgc : Continuous fun u => σ u - L := hσc.sub continuous_const
  have h := (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  unfold integratingFactor
  simp only [Real.log_exp]
  exact h

include hσc hσ0 hσp in
/-- **`eq:rough-a-bounds`** (derivative bound): `a₀' = a₀(σ - L) ≥ -L e^L`. -/
theorem integratingFactor_deriv_lower (t : ℝ) :
    -(∫ u in (0 : ℝ)..1, σ u) * Real.exp (∫ u in (0 : ℝ)..1, σ u) ≤
      integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) t * (σ t - ∫ u in (0 : ℝ)..1, σ u) := by
  set L := ∫ u in (0 : ℝ)..1, σ u
  have hL : 0 ≤ L := integral_nonneg zero_le_one fun u _ => hσ0 u
  obtain ⟨h1, h2⟩ := integratingFactor_bounds σ hσc hσ0 hσp t
  have hpos : 0 < integratingFactor σ L t := Real.exp_pos _
  nlinarith [hσ0 t]

end RieszPoincare.Providers.Planar
