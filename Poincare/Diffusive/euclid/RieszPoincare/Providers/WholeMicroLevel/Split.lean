import Mathlib

set_option autoImplicit false

/-!
# Weighted conditional split (`sec:Rlocal#micro-conditional-split`, unnormalised form)

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper with a distinct name).

For a nonnegative weight `ψ` on a set `B` of finite measure, the conditional split of L3297–L3307
in unnormalised form: if `∫_B (h − m)² ψ ≤ A ∫_B G ψ` (`m` the `ψ`-mean of `h` on `B`) and
`∫_{B ∩ E} ψ ≤ p ∫_B ψ`, then `∫_{B∩E} h² ψ ≤ 2A ∫_B G ψ + 2p ∫_B h² ψ`.
-/

open MeasureTheory

namespace RieszPoincare.Providers.WholeMicroLevel

theorem weighted_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {B E : Set Ω}
    (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤) (hE : MeasurableSet E)
    {ψ h G : Ω → ℝ} {Cψ Ch CG A p : ℝ}
    (hψm : Measurable ψ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψb : ∀ y ∈ B, ψ y ≤ Cψ)
    (hhm : Measurable h) (hhb : ∀ y ∈ B, |h y| ≤ Ch)
    (hGm : Measurable G) (hG0 : ∀ y, 0 ≤ G y) (hGb : ∀ y ∈ B, G y ≤ CG) (hp : 0 ≤ p)
    (hvar : ∫ y in B, (h y - (∫ y' in B, h y' * ψ y' ∂μ) / ∫ y' in B, ψ y' ∂μ) ^ 2 * ψ y ∂μ ≤
      A * ∫ y in B, G y * ψ y ∂μ)
    (hprob : ∫ y in B ∩ E, ψ y ∂μ ≤ p * ∫ y in B, ψ y ∂μ) :
    ∫ y in B ∩ E, h y ^ 2 * ψ y ∂μ ≤
      2 * A * ∫ y in B, G y * ψ y ∂μ + 2 * p * ∫ y in B, h y ^ 2 * ψ y ∂μ := by
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 hBfin
  have hae : ∀ {P : Ω → Prop}, (∀ y ∈ B, P y) → ∀ᵐ y ∂μ.restrict B, P y :=
    fun hP => ae_restrict_of_forall_mem hB hP
  have bnd : ∀ {F : Ω → ℝ} (C : ℝ), Measurable F → (∀ y ∈ B, |F y| ≤ C) → IntegrableOn F B μ :=
    fun C hF hb => Integrable.of_bound hF.aestronglyMeasurable C
      (hae fun y hy => by rw [Real.norm_eq_abs]; exact hb y hy)
  have hψa : ∀ y ∈ B, |ψ y| ≤ Cψ := fun y hy => by rw [abs_of_nonneg (hψ0 y)]; exact hψb y hy
  have hCψ : ∀ y ∈ B, 0 ≤ Cψ := fun y hy => (hψ0 y).trans (hψb y hy)
  have hCh : ∀ y ∈ B, 0 ≤ Ch := fun y hy => (abs_nonneg _).trans (hhb y hy)
  have iψ : IntegrableOn ψ B μ := bnd Cψ hψm hψa
  have ihψ : IntegrableOn (fun y => h y * ψ y) B μ := bnd (Ch * Cψ) (hhm.mul hψm) fun y hy => by
    rw [abs_mul]; exact mul_le_mul (hhb y hy) (hψa y hy) (abs_nonneg _) (hCh y hy)
  have ih2ψ : IntegrableOn (fun y => h y ^ 2 * ψ y) B μ :=
    bnd (Ch ^ 2 * Cψ) ((hhm.pow_const 2).mul hψm) fun y hy => by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hhb y hy) 2) (hψa y hy) (abs_nonneg _)
        (by have := hCh y hy; positivity)
  have iGψ : IntegrableOn (fun y => G y * ψ y) B μ := bnd (CG * Cψ) (hGm.mul hψm) fun y hy => by
    rw [abs_mul, abs_of_nonneg (hG0 y)]
    exact mul_le_mul (hGb y hy) (hψa y hy) (abs_nonneg _) ((hG0 y).trans (hGb y hy))
  set Z := ∫ y in B, ψ y ∂μ with hZ
  set I1 := ∫ y in B, h y * ψ y ∂μ with hI1
  set m := I1 / Z with hm
  have hZ0 : 0 ≤ Z := setIntegral_nonneg hB fun y _ => hψ0 y
  have hGψ0 : 0 ≤ ∫ y in B, G y * ψ y ∂μ := setIntegral_nonneg hB fun y _ =>
    mul_nonneg (hG0 y) (hψ0 y)
  have hh2ψ0 : 0 ≤ ∫ y in B, h y ^ 2 * ψ y ∂μ := setIntegral_nonneg hB fun y _ =>
    mul_nonneg (sq_nonneg _) (hψ0 y)
  have hAG : 0 ≤ A * ∫ y in B, G y * ψ y ∂μ :=
    (setIntegral_nonneg hB fun y _ => mul_nonneg (sq_nonneg _) (hψ0 y)).trans hvar
  have hBE : B ∩ E ⊆ B := Set.inter_subset_left
  have hBEm : MeasurableSet (B ∩ E) := hB.inter hE
  rcases hZ0.eq_or_lt with hZz | hZpos
  · -- zero weight: the left side vanishes
    have hle : ∫ y in B ∩ E, h y ^ 2 * ψ y ∂μ ≤ Ch ^ 2 * ∫ y in B ∩ E, ψ y ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (ih2ψ.mono_set hBE) ((iψ.mono_set hBE).const_mul _) hBEm
        fun y hy => mul_le_mul_of_nonneg_right ?_ (hψ0 y)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hhb y hy.1) 2
    have hle2 : ∫ y in B ∩ E, ψ y ∂μ ≤ 0 := by
      rw [hZz]
      exact setIntegral_mono_set iψ (hae fun y _ => hψ0 y)
        (Filter.Eventually.of_forall hBE)
    have h0 : 0 ≤ ∫ y in B ∩ E, ψ y ∂μ := setIntegral_nonneg hBEm fun y _ => hψ0 y
    have : ∫ y in B ∩ E, h y ^ 2 * ψ y ∂μ ≤ 0 := by
      refine hle.trans ?_
      rw [le_antisymm hle2 h0, mul_zero]
    nlinarith
  · have hdev : IntegrableOn (fun y => (h y - m) ^ 2 * ψ y) B μ := by
      have e : (fun y => (h y - m) ^ 2 * ψ y) =
          fun y => (h y ^ 2 * ψ y - 2 * m * (h y * ψ y)) + m ^ 2 * ψ y := by
        funext y; ring
      rw [e]; exact (ih2ψ.sub (ihψ.const_mul _)).add (iψ.const_mul _)
    have hexp : ∫ y in B, (h y - m) ^ 2 * ψ y ∂μ = ∫ y in B, h y ^ 2 * ψ y ∂μ - m ^ 2 * Z := by
      have e : (fun y => (h y - m) ^ 2 * ψ y) =
          fun y => (h y ^ 2 * ψ y - 2 * m * (h y * ψ y)) + m ^ 2 * ψ y := by
        funext y; ring
      rw [e, integral_add (f := fun y => h y ^ 2 * ψ y - 2 * m * (h y * ψ y))
        (g := fun y => m ^ 2 * ψ y)
        (show IntegrableOn (fun y => h y ^ 2 * ψ y - 2 * m * (h y * ψ y)) B μ from
          ih2ψ.sub (ihψ.const_mul _)) (iψ.const_mul _),
        integral_sub (f := fun y => h y ^ 2 * ψ y) (g := fun y => 2 * m * (h y * ψ y))
          ih2ψ (ihψ.const_mul _), integral_const_mul, integral_const_mul]
      have : m * I1 = m ^ 2 * Z := by
        rw [hm]; field_simp
      rw [← hI1, ← hZ]
      linarith
    have hm2 : m ^ 2 * Z ≤ ∫ y in B, h y ^ 2 * ψ y ∂μ := by
      have : 0 ≤ ∫ y in B, (h y - m) ^ 2 * ψ y ∂μ := setIntegral_nonneg hB fun y _ =>
        mul_nonneg (sq_nonneg _) (hψ0 y)
      linarith
    have hpt : ∀ y, h y ^ 2 * ψ y ≤ 2 * ((h y - m) ^ 2 * ψ y) + 2 * m ^ 2 * ψ y := fun y => by
      have : h y ^ 2 ≤ 2 * (h y - m) ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (h y - 2 * m)]
      nlinarith [hψ0 y]
    have hvar' : ∫ y in B, (h y - m) ^ 2 * ψ y ∂μ ≤ A * ∫ y in B, G y * ψ y ∂μ := hvar
    have mono : ∀ {F : Ω → ℝ}, IntegrableOn F B μ → IntegrableOn F (B ∩ E) μ :=
      fun hF => hF.mono_set hBE
    calc ∫ y in B ∩ E, h y ^ 2 * ψ y ∂μ
        ≤ ∫ y in B ∩ E, (2 * ((h y - m) ^ 2 * ψ y) + 2 * m ^ 2 * ψ y) ∂μ :=
          setIntegral_mono_on (mono ih2ψ)
            (mono (show IntegrableOn (fun y => 2 * ((h y - m) ^ 2 * ψ y) + 2 * m ^ 2 * ψ y) B μ
              from (hdev.const_mul 2).add (iψ.const_mul _))) hBEm fun y _ => hpt y
      _ = 2 * ∫ y in B ∩ E, (h y - m) ^ 2 * ψ y ∂μ + 2 * m ^ 2 * ∫ y in B ∩ E, ψ y ∂μ := by
          rw [integral_add (f := fun y => 2 * ((h y - m) ^ 2 * ψ y))
            (g := fun y => 2 * m ^ 2 * ψ y) (mono (hdev.const_mul 2)) (mono (iψ.const_mul _)),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * ∫ y in B, (h y - m) ^ 2 * ψ y ∂μ + 2 * m ^ 2 * (p * Z) := by
          have h1 : ∫ y in B ∩ E, (h y - m) ^ 2 * ψ y ∂μ ≤ ∫ y in B, (h y - m) ^ 2 * ψ y ∂μ :=
            setIntegral_mono_set hdev (hae fun y _ => mul_nonneg (sq_nonneg _) (hψ0 y))
              (Filter.Eventually.of_forall hBE)
          have h2 : 2 * m ^ 2 * ∫ y in B ∩ E, ψ y ∂μ ≤ 2 * m ^ 2 * (p * Z) :=
            mul_le_mul_of_nonneg_left hprob (by positivity)
          linarith
      _ ≤ 2 * A * ∫ y in B, G y * ψ y ∂μ + 2 * p * ∫ y in B, h y ^ 2 * ψ y ∂μ := by
          have h3 : p * (m ^ 2 * Z) ≤ p * ∫ y in B, h y ^ 2 * ψ y ∂μ :=
            mul_le_mul_of_nonneg_left hm2 hp
          nlinarith

end RieszPoincare.Providers.WholeMicroLevel
