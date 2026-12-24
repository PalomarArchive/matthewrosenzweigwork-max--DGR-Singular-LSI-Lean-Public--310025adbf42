module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum`: elementary steps

INTERNAL PROVIDER STATEMENTS (no frozen counterpart), source `sec:micro` L1418–L1514.

* `squared_mass_le` — **`eq:microsum#squared-mass-inequality`** (L1507–L1514):
  `E_ν[f² 1_E] ≤ 2 Var_ν f + 2 ν(E) E_ν[f²]` for a probability `ν`.
* `scale_choice_le`, `scale_choice_exponents_neg` — **`eq:microsum#scale-choice`** (L1418–L1441):
  `Γ = D^{A+1}/(N ℓ^s) ≤ 2^{A+1} (N^{α-1} + 2^{(A+1)u-s} N^{A-z((A+1)u-s)})` for
  `N^{-1/s} ≤ r ≤ N^{-η}`, `r^α ≤ ℓ ≤ 2 r^α`, `D = 1 + N ℓ^u`, `α = z/η`, and both exponents are
  negative under `eq:exponents`.
-/

open MeasureTheory

namespace RieszPoincare.Providers.SmoothCase.Micro

/-- **`eq:microsum#squared-mass-inequality`** (L1507–L1514). -/
theorem squared_mass_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) :
    ∫ x in E, f x ^ 2 ∂ν ≤
      2 * ∫ x, (f x - ∫ y, f y ∂ν) ^ 2 ∂ν + 2 * ν.real E * ∫ x, f x ^ 2 ∂ν := by
  set m := ∫ y, f y ∂ν
  have hdev : Integrable (fun x => (f x - m) ^ 2) ν := by
    have : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
      funext x; ring
    rw [this]; exact (hf2.sub (hf.const_mul _)).add (integrable_const _)
  -- `m² ≤ E[f²]`
  have hvar : ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν - m ^ 2 := by
    have : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
      funext x; ring
    rw [this, integral_add (f := fun x => f x ^ 2 - 2 * m * f x) (g := fun _ => m ^ 2)
      (hf2.sub (hf.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => f x ^ 2) (g := fun x => 2 * m * f x) hf2 (hf.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hm2 : m ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
    have : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    linarith
  have hpt : ∀ x, f x ^ 2 ≤ 2 * (f x - m) ^ 2 + 2 * m ^ 2 := fun x => by
    nlinarith [sq_nonneg (f x - 2 * m)]
  calc ∫ x in E, f x ^ 2 ∂ν ≤ ∫ x in E, (2 * (f x - m) ^ 2 + 2 * m ^ 2) ∂ν :=
        setIntegral_mono_on hf2.integrableOn ((hdev.const_mul 2).add (integrable_const _)).integrableOn
          hE fun x _ => hpt x
    _ = 2 * ∫ x in E, (f x - m) ^ 2 ∂ν + 2 * m ^ 2 * ν.real E := by
        rw [integral_add (hdev.const_mul 2).integrableOn (integrable_const _).integrableOn,
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
        ring
    _ ≤ 2 * ∫ x, (f x - m) ^ 2 ∂ν + 2 * ν.real E * ∫ x, f x ^ 2 ∂ν := by
        have h1 : ∫ x in E, (f x - m) ^ 2 ∂ν ≤ ∫ x, (f x - m) ^ 2 ∂ν :=
          setIntegral_le_integral hdev (ae_of_all _ fun x => sq_nonneg _)
        have h2 : m ^ 2 * ν.real E ≤ ν.real E * ∫ x, f x ^ 2 ∂ν := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm2 measureReal_nonneg
        linarith

/-- `(1 + x)^p ≤ 2^p (1 + x^p)` for `x ≥ 0`, `p ≥ 0` (L1427–L1430). -/
lemma one_add_rpow_le {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    (1 + x) ^ p ≤ 2 ^ p * (1 + x ^ p) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ p ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ ≤ 2 ^ p * (1 + x ^ p) := by
          have : 0 ≤ x ^ p := Real.rpow_nonneg hx p
          nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) p]
  · calc (1 + x) ^ p ≤ (2 * x) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * x ^ p := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ p * (1 + x ^ p) := by
          have : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
          nlinarith

/-- **`eq:microsum#scale-choice`** (L1418–L1436): for `N ≥ 1`, `0 < α`,
`N^{-1/s} ≤ r ≤ N^{-η}`, `r^α ≤ ℓ ≤ 2 r^α`, `z = α η`, `s < u`, `A ≥ 0`:
`(1 + N ℓ^u)^{A+1} / (N ℓ^s) ≤ 2^{A+1} (N^{α-1} + 2^{(A+1)u-s} N^{A - z((A+1)u-s)})`. -/
theorem scale_choice_le {N : ℕ} (hN : 1 ≤ N) {s u A α η r ℓ : ℝ} (hs : 0 < s) (hsu : s < u)
    (hA : 0 ≤ A) (hα : 0 < α) (hη : 0 < η) (hrlo : (N : ℝ) ^ (-(1 / s)) ≤ r)
    (hrhi : r ≤ (N : ℝ) ^ (-η)) (hℓlo : r ^ α ≤ ℓ) (hℓhi : ℓ ≤ 2 * r ^ α) :
    (1 + N * ℓ ^ u) ^ (A + 1) / (N * ℓ ^ s) ≤
      2 ^ (A + 1) * ((N : ℝ) ^ (α - 1) +
        2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hrlo
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓlo
  have hu0 : 0 < u := by linarith
  have hp : 0 < (A + 1) * u - s := by nlinarith
  -- lower bound on `ℓ`: `ℓ^s ≥ N^{-α}`
  have hℓs : (N : ℝ) ^ (-α) ≤ ℓ ^ s := by
    have h1 : ((N : ℝ) ^ (-(1 / s))) ^ α ≤ r ^ α := Real.rpow_le_rpow (by positivity) hrlo hα.le
    have h2 : ((N : ℝ) ^ (-(1 / s))) ^ α ≤ ℓ := h1.trans hℓlo
    have h3 := Real.rpow_le_rpow (by positivity) h2 hs.le
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hN0.le] at h3
    convert h3 using 2
    field_simp
  -- upper bound on `ℓ`: `ℓ ≤ 2 N^{-αη}`
  have hℓhi' : ℓ ≤ 2 * (N : ℝ) ^ (-(α * η)) := by
    have h1 : r ^ α ≤ ((N : ℝ) ^ (-η)) ^ α := Real.rpow_le_rpow hr0.le hrhi hα.le
    rw [← Real.rpow_mul hN0.le] at h1
    rw [show -(α * η) = -η * α by ring]
    linarith
  have hD := one_add_rpow_le (show 0 ≤ (N : ℝ) * ℓ ^ u by positivity)
    (show 0 ≤ A + 1 by linarith)
  have hden : 0 < (N : ℝ) * ℓ ^ s := by positivity
  rw [div_le_iff₀ hden]
  -- the two terms
  have t1 : 1 ≤ (N : ℝ) ^ (α - 1) * ((N : ℝ) * ℓ ^ s) := by
    have e : (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
    have e' : (N : ℝ) ^ (α - 1) * (N : ℝ) ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hN0]; simp
    calc (1 : ℝ) = (N : ℝ) ^ (α - 1) * ((N : ℝ) * (N : ℝ) ^ (-α)) := by rw [e, e']
      _ ≤ _ := by gcongr
  have t2 : ((N : ℝ) * ℓ ^ u) ^ (A + 1) ≤
      2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) *
        ((N : ℝ) * ℓ ^ s) := by
    have e1 : ((N : ℝ) * ℓ ^ u) ^ (A + 1) = (N : ℝ) ^ (A + 1) * ℓ ^ ((A + 1) * u) := by
      rw [Real.mul_rpow hN0.le (by positivity), ← Real.rpow_mul hℓ0.le, mul_comm u]
    have e2 : ℓ ^ ((A + 1) * u) = ℓ ^ ((A + 1) * u - s) * ℓ ^ s := by
      rw [← Real.rpow_add hℓ0]; ring_nf
    have h3 : ℓ ^ ((A + 1) * u - s) ≤ (2 * (N : ℝ) ^ (-(α * η))) ^ ((A + 1) * u - s) :=
      Real.rpow_le_rpow hℓ0.le hℓhi' hp.le
    have e3 : (2 * (N : ℝ) ^ (-(α * η))) ^ ((A + 1) * u - s) =
        2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (-(α * η) * ((A + 1) * u - s)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]
    have e4 : (N : ℝ) ^ (A + 1) =
        (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) * (N : ℝ) ^ (α * η * ((A + 1) * u - s)) *
          (N : ℝ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add_one hN0.ne']; ring_nf
    have e5 : (N : ℝ) ^ (α * η * ((A + 1) * u - s)) * (N : ℝ) ^ (-(α * η) * ((A + 1) * u - s)) =
        1 := by
      rw [← Real.rpow_add hN0]; ring_nf; simp
    rw [e1, e2]
    calc (N : ℝ) ^ (A + 1) * (ℓ ^ ((A + 1) * u - s) * ℓ ^ s)
        ≤ (N : ℝ) ^ (A + 1) * ((2 * (N : ℝ) ^ (-(α * η))) ^ ((A + 1) * u - s) * ℓ ^ s) := by
          gcongr
      _ = 2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) *
            ((N : ℝ) * ℓ ^ s) * ((N : ℝ) ^ (α * η * ((A + 1) * u - s)) *
              (N : ℝ) ^ (-(α * η) * ((A + 1) * u - s))) := by
          rw [e3, e4]; ring
      _ = _ := by rw [e5, mul_one]
  have h2A : 0 ≤ (2 : ℝ) ^ (A + 1) := by positivity
  calc (1 + N * ℓ ^ u) ^ (A + 1) ≤ 2 ^ (A + 1) * (1 + ((N : ℝ) * ℓ ^ u) ^ (A + 1)) := hD
    _ ≤ 2 ^ (A + 1) * ((N : ℝ) ^ (α - 1) * ((N : ℝ) * ℓ ^ s) +
          2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) *
            ((N : ℝ) * ℓ ^ s)) := by gcongr
    _ = _ := by ring

/-- Both exponents in `eq:microsum#scale-choice` are negative under `eq:exponents`
(L1438–L1441): `α_mic - 1 < 0` and `A - z((A+1)u - s) < 0`. -/
theorem scale_choice_exponents_neg {s u z η : ℝ} (hs : 0 < s) (hsu : s < u)
    (hz : (2 * s + 3) / ((2 * s + 3 + 1) * u - s) < z) (hzη : z < η) :
    z / η - 1 < 0 ∧ (2 * s + 3) - z / η * η * ((2 * s + 3 + 1) * u - s) < 0 := by
  have hp : 0 < (2 * s + 3 + 1) * u - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hp) hz
  have hη0 : 0 < η := hz0.trans hzη
  refine ⟨by rw [sub_neg, div_lt_one hη0]; exact hzη, ?_⟩
  rw [div_mul_cancel₀ z hη0.ne']
  rw [div_lt_iff₀ hp] at hz
  linarith

end RieszPoincare.Providers.SmoothCase.Micro
