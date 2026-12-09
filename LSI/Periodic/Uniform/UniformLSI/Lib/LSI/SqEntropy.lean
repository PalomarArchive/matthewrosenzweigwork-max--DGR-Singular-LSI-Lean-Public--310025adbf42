module

public import Mathlib
public import UniformLSI.Lib.LSI.Entropy

/-!
# A crude entropy bound for squares of bounded functions

If `a` is bounded measurable on a probability space and `(a - ∫ a)² ≤ D` pointwise, then
`Ent(a²) ≤ 10 D`.  Proof: `Ent(F) ≤ Var(F)/E F` (chi-square bound) and
`Var(a²) ≤ ∫ (a² - m²)²`, with `(a²-m²)² = ψ²(ψ+2m)² ≤ ψ²(2D+8m²)`.
Namespace `UniformLSI.Lib.LSI`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.LSI

variable {Ω : Type*} [MeasurableSpace Ω]

theorem entR_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ} (ham : Measurable a)
    {K : ℝ} (hK : ∀ x, |a x| ≤ K) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x, (a x - ∫ y, a y ∂μ) ^ 2 ≤ D) :
    entR μ (fun x => a x ^ 2) ≤ 10 * D := by
  set m := ∫ y, a y ∂μ with hm
  have hai : Integrable a μ := integrable_of_bdd_meas ham hK
  have hsq : ∀ x, a x ^ 2 ≤ K ^ 2 := fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  have ha2 : Integrable (fun x => a x ^ 2) μ :=
    integrable_of_bdd_meas (ham.pow_const 2) (C := K ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq x
  set c := ∫ x, a x ^ 2 ∂μ with hc
  have hψm : Measurable fun x => (a x - m) := ham.sub_const m
  have hψi : Integrable (fun x => (a x - m) ^ 2) μ :=
    integrable_of_bdd_meas (hψm.pow_const 2) (C := D) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hD x
  have hmid : ∫ x, (a x - m) ^ 2 ∂μ = c - m ^ 2 := by
    have : (fun x => (a x - m) ^ 2) = fun x => a x ^ 2 - 2 * m * a x + m ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => a x ^ 2 - 2 * m * a x) μ := ha2.sub (hai.const_mul _)
    rw [this, integral_add i1 (integrable_const _),
      integral_sub ha2 (hai.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← hm, ← hc]; ring
  have hs2_nn : 0 ≤ c - m ^ 2 := by
    rw [← hmid]; exact integral_nonneg fun x => sq_nonneg _
  have hs2_D : c - m ^ 2 ≤ D := by
    rw [← hmid]
    have := integral_mono hψi (integrable_const D) hD
    simpa using this
  have hc0 : 0 ≤ c := integral_nonneg fun x => sq_nonneg _
  rcases hc0.eq_or_lt with hc00 | hcpos
  · -- c = 0: the function a² vanishes a.e.
    have hz : (fun x => a x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) ha2).1 hc00.symm
    have h1 : ∫ x, a x ^ 2 * Real.log (a x ^ 2) ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [hz] with x hx
        simp only [Pi.zero_apply] at hx
        simp [hx]
    have : entR μ (fun x => a x ^ 2) = 0 := by
      simp only [entR]
      rw [h1, ← hc, ← hc00]; simp
    rw [this]; positivity
  · have hF0 : ∀ x, 0 ≤ a x ^ 2 := fun x => sq_nonneg _
    have hch := entR_le_chisq μ (F := fun x => a x ^ 2) (ham.pow_const 2) hF0 hsq hcpos
    have hF2 : ∀ x, (a x ^ 2) ^ 2 ≤ (K ^ 2) ^ 2 := fun x =>
      pow_le_pow_left₀ (hF0 x) (hsq x) 2
    have hF2i : Integrable (fun x => (a x ^ 2) ^ 2) μ :=
      integrable_of_bdd_meas ((ham.pow_const 2).pow_const 2) (C := (K ^ 2) ^ 2) fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hF2 x
    have hmid2m : Measurable fun x => (a x ^ 2 - m ^ 2) := (ham.pow_const 2).sub_const _
    have hexp : ∫ x, (a x ^ 2 - m ^ 2) ^ 2 ∂μ = (∫ x, (a x ^ 2) ^ 2 ∂μ) - 2 * m ^ 2 * c + m ^ 4 := by
      have : (fun x => (a x ^ 2 - m ^ 2) ^ 2) =
          fun x => (a x ^ 2) ^ 2 - 2 * m ^ 2 * a x ^ 2 + m ^ 4 := by funext x; ring
      have i1 : Integrable (fun x => (a x ^ 2) ^ 2 - 2 * m ^ 2 * a x ^ 2) μ :=
        hF2i.sub (ha2.const_mul _)
      rw [this, integral_add i1 (integrable_const _),
        integral_sub hF2i (ha2.const_mul _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      rw [← hc]
    have hbound : ∫ x, (a x ^ 2 - m ^ 2) ^ 2 ∂μ ≤ (2 * D + 8 * m ^ 2) * (c - m ^ 2) := by
      have hpt : ∀ x, (a x ^ 2 - m ^ 2) ^ 2 ≤ (2 * D + 8 * m ^ 2) * (a x - m) ^ 2 := by
        intro x
        have h1 : (a x - m + 2 * m) ^ 2 ≤ 2 * D + 8 * m ^ 2 := by
          nlinarith [sq_nonneg (a x - m - 2 * m), hD x]
        have h2 : (a x ^ 2 - m ^ 2) ^ 2 = (a x - m) ^ 2 * (a x - m + 2 * m) ^ 2 := by ring
        rw [h2, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hi2 : Integrable (fun x => (a x ^ 2 - m ^ 2) ^ 2) μ :=
        integrable_of_bdd_meas (hmid2m.pow_const 2) (C := (K ^ 2 + m ^ 2) ^ 2) fun x => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have h3 : |a x ^ 2 - m ^ 2| ≤ K ^ 2 + m ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a x), sq_nonneg m, hsq x]
          calc (a x ^ 2 - m ^ 2) ^ 2 = |a x ^ 2 - m ^ 2| ^ 2 := (sq_abs _).symm
            _ ≤ (K ^ 2 + m ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      calc ∫ x, (a x ^ 2 - m ^ 2) ^ 2 ∂μ
          ≤ ∫ x, (2 * D + 8 * m ^ 2) * (a x - m) ^ 2 ∂μ :=
            integral_mono hi2 (hψi.const_mul _) hpt
        _ = (2 * D + 8 * m ^ 2) * (c - m ^ 2) := by
            rw [integral_const_mul, hmid]
    rw [← hc, le_div_iff₀ hcpos] at hch
    have : entR μ (fun x => a x ^ 2) * c ≤ 10 * D * c := by
      refine hch.trans ?_
      nlinarith [mul_nonneg hD0 hs2_nn, mul_nonneg hD0 (sq_nonneg m), mul_nonneg hs2_nn (sq_nonneg m),
        mul_nonneg (sub_nonneg.2 hs2_D) (sq_nonneg m), sq_nonneg (c - m ^ 2)]
    exact le_of_mul_le_mul_right this hcpos

end UniformLSI.Lib.LSI
