module

public import Mathlib
public import UniformLSI.Lib.LSI.Entropy

/-!
# Rothaus' bound for bounded functions (regularised)

For bounded measurable `z`, any `a` and `δ > 0`:
`Ent_μ((a + z)² + δ²) ≤ Ent_μ(z²) + 2 μ(z²)` (real entropy `Lib.LSI.entR`).

For the proof, `w(s) = Ent_μ(g_s)`, `g_s = (a + s z)² + δ²`, has `w(0) = w'(0) = 0` and
`w''(s) = 2μ(z² log(g_s/μg_s)) + μ(g_s'²/g_s) - (μg_s')²/μg_s ≤ 2 Ent_μ(z²) + 4 μ(z²)`, the first
term by the entropy dual bound with `h = log(g_s/μg_s)`; then `w(1) ≤ w(0) + w'(0) + sup w''/2`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace UniformLSI.Lib.GroundState

open UniformLSI UniformLSI.Lib.LSI

/-- `g_s(t) = (a + s t)² + δ²`. -/
noncomputable def rG (a δ s t : ℝ) : ℝ := (a + s * t) ^ 2 + δ ^ 2

/-- `g_s log g_s`. -/
noncomputable def rΦ0 (a δ s t : ℝ) : ℝ := rG a δ s t * Real.log (rG a δ s t)

/-- `∂_s (g_s log g_s)`. -/
noncomputable def rΦ1 (a δ s t : ℝ) : ℝ := 2 * (a + s * t) * t * (Real.log (rG a δ s t) + 1)

/-- `∂_s² (g_s log g_s)`. -/
noncomputable def rΦ2 (a δ s t : ℝ) : ℝ :=
  2 * t ^ 2 * (Real.log (rG a δ s t) + 1) + (2 * (a + s * t) * t) ^ 2 / rG a δ s t

theorem rG_pos (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) : 0 < rG a δ s t := by
  unfold rG; positivity

theorem hasDerivAt_rG (a δ s t : ℝ) :
    HasDerivAt (fun s => rG a δ s t) (2 * (a + s * t) * t) s := by
  have h1 : HasDerivAt (fun s => a + s * t) t s := by
    simpa using ((hasDerivAt_id' s).mul_const t).const_add a
  have h := (h1.mul h1).add_const (δ ^ 2)
  have hf : (fun s => rG a δ s t) = fun s => (a + s * t) * (a + s * t) + δ ^ 2 := by
    funext s; unfold rG; ring
  rw [hf]
  convert h using 1
  ring

theorem hasDerivAt_rΦ0 (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) :
    HasDerivAt (fun s => rΦ0 a δ s t) (rΦ1 a δ s t) s := by
  have hr := hasDerivAt_rG a δ s t
  have h := hr.mul (hr.log (rG_pos a hδ s t).ne')
  unfold rΦ0 rΦ1
  convert h using 1
  have := (rG_pos a hδ s t).ne'
  field_simp

theorem hasDerivAt_rΦ1 (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) :
    HasDerivAt (fun s => rΦ1 a δ s t) (rΦ2 a δ s t) s := by
  have hr := hasDerivAt_rG a δ s t
  have h1 : HasDerivAt (fun s => 2 * (a + s * t) * t) (2 * t ^ 2) s := by
    have := ((((hasDerivAt_id' s).mul_const t).const_add a).const_mul 2).mul_const t
    convert this using 1
    ring
  have h := h1.mul ((hr.log (rG_pos a hδ s t).ne').add_const 1)
  unfold rΦ1 rΦ2
  convert h using 1
  have := (rG_pos a hδ s t).ne'
  field_simp

theorem continuous_rG (a δ : ℝ) : Continuous fun p : ℝ × ℝ => rG a δ p.1 p.2 := by
  unfold rG; fun_prop

theorem continuous_log_rG (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => Real.log (rG a δ p.1 p.2) :=
  (continuous_rG a δ).log fun p => (rG_pos a hδ p.1 p.2).ne'

theorem continuous_rΦ0 (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => rΦ0 a δ p.1 p.2 :=
  (continuous_rG a δ).mul (continuous_log_rG a hδ)

theorem continuous_rΦ1 (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => rΦ1 a δ p.1 p.2 := by
  have h := continuous_log_rG a hδ
  unfold rΦ1
  fun_prop

theorem continuous_rΦ2 (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => rΦ2 a δ p.1 p.2 := by
  have h := continuous_log_rG a hδ
  have h2 : Continuous fun p : ℝ × ℝ => (2 * (a + p.1 * p.2) * p.2) ^ 2 / rG a δ p.1 p.2 :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * (a + p.1 * p.2) * p.2) ^ 2).div
      (continuous_rG a δ) fun p => (rG_pos a hδ p.1 p.2).ne'
  unfold rΦ2
  fun_prop

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bounded continuous transforms of a bounded variable are integrable. -/
theorem integrable_comp_of_bounded {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {z : Ω → ℝ}
    (hz : Measurable z) {B : ℝ} (hB : ∀ x, |z x| ≤ B) : Integrable (fun x => Φ (z x)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hΦ.continuousOn
  exact Integrable.of_bound (hΦ.measurable.comp hz).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC _ (abs_le.1 (hB x)))

/-- Differentiation under the integral for jointly continuous integrands of a bounded variable. -/
theorem hasDerivAt_integral_comp {Φ Φ' : ℝ → ℝ → ℝ}
    (hΦ : Continuous fun p : ℝ × ℝ => Φ p.1 p.2) (hΦ' : Continuous fun p : ℝ × ℝ => Φ' p.1 p.2)
    (hd : ∀ s t, HasDerivAt (fun s => Φ s t) (Φ' s t) s) {z : Ω → ℝ} (hz : Measurable z)
    {B : ℝ} (hB : ∀ x, |z x| ≤ B) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ x, Φ s (z x) ∂μ) (∫ x, Φ' s₀ (z x) ∂μ) s₀ := by
  have hK : IsCompact (Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ'.continuousOn
  have hcomp : ∀ {Ψ : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) → ∀ s,
      Continuous fun t => Ψ s t := fun hΨ s =>
    hΨ.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ => C)
    (F := fun s x => Φ s (z x)) (F' := fun s x => Φ' s (z x))
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => ((hcomp hΦ s).measurable.comp hz).aestronglyMeasurable)
    (integrable_comp_of_bounded (hcomp hΦ s₀) hz hB)
    ((hcomp hΦ' s₀).measurable.comp hz).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => ?_) (integrable_const C)
    (Eventually.of_forall fun x s _ => hd s (z x))).2
  have hs' : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hs1 := abs_lt.1 hs'
  exact hC (s, z x) ⟨⟨by linarith, by linarith⟩, abs_le.1 (hB x)⟩

end Integral

/-- Second-order Taylor bound from a nonpositive second derivative. -/
theorem le_of_deriv2_nonpos {k k' k'' : ℝ → ℝ} (hk : ∀ s, HasDerivAt k (k' s) s)
    (hk' : ∀ s, HasDerivAt k' (k'' s) s) (h2 : ∀ s, k'' s ≤ 0) : k 1 ≤ k 0 + k' 0 := by
  have hanti : Antitone k' := antitone_of_deriv_nonpos
    (fun s => (hk' s).differentiableAt) fun s => by rw [(hk' s).deriv]; exact h2 s
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope k k' (zero_lt_one' ℝ)
    (fun s _ => (hk s).continuousAt.continuousWithinAt) fun s _ => hk s
  have hle : k' c ≤ k' 0 := hanti hc.1.le
  rw [hslope] at hle
  simp only [sub_zero, div_one] at hle
  linarith

section Bounded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_rG {z : Ω → ℝ} (hz : Measurable z) {B : ℝ} (hB : ∀ x, |z x| ≤ B)
    (a δ s : ℝ) :
    ∫ x, rG a δ s (z x) ∂μ = a ^ 2 + δ ^ 2 + 2 * a * s * (∫ x, z x ∂μ) +
      s ^ 2 * ∫ x, z x ^ 2 ∂μ := by
  have hz1 : Integrable z μ := integrable_comp_of_bounded (Φ := id) continuous_id hz hB
  have hz2 : Integrable (fun x => z x ^ 2) μ :=
    integrable_comp_of_bounded (Φ := fun t => t ^ 2) (by fun_prop) hz hB
  have h : ∀ x, rG a δ s (z x) = (a ^ 2 + δ ^ 2) + ((2 * a * s) * z x + s ^ 2 * z x ^ 2) :=
    fun x => by unfold rG; ring
  simp only [h]
  have e1 : Integrable (fun x => (2 * a * s) * z x) μ := hz1.const_mul _
  have e2 : Integrable (fun x => s ^ 2 * z x ^ 2) μ := hz2.const_mul _
  have e3 : Integrable (fun x => (2 * a * s) * z x + s ^ 2 * z x ^ 2) μ := e1.add e2
  rw [integral_add (integrable_const _) e3, integral_add e1 e2, integral_const_mul,
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

theorem entR_sq_add_le {z : Ω → ℝ} (hz : Measurable z) {B : ℝ} (hB : ∀ x, |z x| ≤ B) (a : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    entR μ (fun x => (a + z x) ^ 2 + δ ^ 2) ≤
      entR μ (fun x => z x ^ 2) + 2 * ∫ x, z x ^ 2 ∂μ := by
  set Z1 := ∫ x, z x ∂μ with hZ1
  set Z2 := ∫ x, z x ^ 2 ∂μ with hZ2
  have hz2 : Integrable (fun x => z x ^ 2) μ :=
    integrable_comp_of_bounded (Φ := fun t => t ^ 2) (by fun_prop) hz hB
  -- the mass `m(s) = μ g_s`
  set m : ℝ → ℝ := fun s => a ^ 2 + δ ^ 2 + 2 * a * s * Z1 + s ^ 2 * Z2 with hm
  set m' : ℝ → ℝ := fun s => 2 * a * Z1 + 2 * s * Z2 with hm'
  have hmint : ∀ s, ∫ x, rG a δ s (z x) ∂μ = m s := fun s => integral_rG hz hB a δ s
  have hmpos : ∀ s, 0 < m s := fun s => by
    rw [← hmint s]
    exact integral_pos_iff_support_of_nonneg (fun x => (rG_pos a hδ s (z x)).le)
      (integrable_comp_of_bounded ((continuous_rG a δ).comp
        (continuous_const.prodMk continuous_id)) hz hB) |>.2 (by
        rw [Function.support_eq_univ fun x => (rG_pos a hδ s (z x)).ne']; simp)
  have hmd : ∀ s, HasDerivAt m (m' s) s := fun s => by
    have := ((((hasDerivAt_id' s).const_mul (2 * a)).mul_const Z1).const_add
      (a ^ 2 + δ ^ 2)).add (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).mul_const Z2)
    have hf : m = fun s => a ^ 2 + δ ^ 2 + 2 * a * s * Z1 + s * s * Z2 := by
      funext s; simp only [hm]; ring
    rw [hf]
    convert this using 1
    simp only [hm']; ring
  have hmd' : ∀ s, HasDerivAt m' (2 * Z2) s := fun s => by
    have := ((hasDerivAt_id' s).const_mul 2).mul_const Z2 |>.const_add (2 * a * Z1)
    convert this using 1
    ring
  -- `W1(s) = μ(g_s log g_s)` and its derivatives
  set W1 : ℝ → ℝ := fun s => ∫ x, rΦ0 a δ s (z x) ∂μ with hW1
  set V1 : ℝ → ℝ := fun s => ∫ x, rΦ1 a δ s (z x) ∂μ with hV1
  set V2 : ℝ → ℝ := fun s => ∫ x, rΦ2 a δ s (z x) ∂μ with hV2
  have hW1d : ∀ s, HasDerivAt W1 (V1 s) s := fun s =>
    hasDerivAt_integral_comp (continuous_rΦ0 a hδ) (continuous_rΦ1 a hδ) (hasDerivAt_rΦ0 a hδ)
      hz hB s
  have hV1d : ∀ s, HasDerivAt V1 (V2 s) s := fun s =>
    hasDerivAt_integral_comp (continuous_rΦ1 a hδ) (continuous_rΦ2 a hδ) (hasDerivAt_rΦ1 a hδ)
      hz hB s
  -- `w = W1 - m log m`
  set w : ℝ → ℝ := fun s => W1 s - m s * Real.log (m s) with hw
  set w' : ℝ → ℝ := fun s => V1 s - m' s * (Real.log (m s) + 1) with hw'
  set w'' : ℝ → ℝ := fun s =>
    V2 s - (2 * Z2 * (Real.log (m s) + 1) + m' s ^ 2 / m s) with hw''
  have hwd : ∀ s, HasDerivAt w (w' s) s := fun s => by
    have h := (hW1d s).sub ((hmd s).mul ((hmd s).log (hmpos s).ne'))
    convert h using 1
    simp only [hw']
    have := (hmpos s).ne'
    field_simp
  have hwd' : ∀ s, HasDerivAt w' (w'' s) s := fun s => by
    have h := (hV1d s).sub ((hmd' s).mul (((hmd s).log (hmpos s).ne').add_const 1))
    convert h using 1
    simp only [hw'']
    have := (hmpos s).ne'
    field_simp
  -- bound on `w''`
  set C := entR μ (fun x => z x ^ 2) + 2 * Z2 with hC
  have hw''le : ∀ s, w'' s ≤ 2 * C := by
    intro s
    have hms := hmpos s
    set h : Ω → ℝ := fun x => Real.log (rG a δ s (z x)) - Real.log (m s) with hh
    have hcl : Continuous fun t => Real.log (rG a δ s t) :=
      (continuous_log_rG a hδ).comp (continuous_const.prodMk continuous_id)
    have hhm : Measurable h := (hcl.measurable.comp hz).sub_const _
    have hhb : ∃ C, ∀ x, |h x| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
        (hcl.sub continuous_const (g := fun _ => Real.log (m s))).continuousOn
      exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC (z x) (abs_le.1 (hB x))⟩
    have hh1 : ∫ x, Real.exp (h x) ∂μ ≤ 1 := by
      have : ∀ x, Real.exp (h x) = rG a δ s (z x) / m s := fun x => by
        simp only [hh]
        rw [Real.exp_sub, Real.exp_log (rG_pos a hδ s (z x)), Real.exp_log hms]
      simp only [this]
      rw [integral_div, hmint s, div_self hms.ne']
    have hdual := integral_mul_le_entR μ (F := fun x => z x ^ 2) (hz.pow_const 2)
      (fun x => sq_nonneg _) (K := B ^ 2) (fun x => by
        have := hB x
        nlinarith [abs_nonneg (z x), sq_abs (z x)]) h hhm hhb hh1
    -- pointwise bound for `rΦ2`
    have hpt : ∀ x, rΦ2 a δ s (z x) ≤
        2 * (z x ^ 2 * h x) + (6 + 2 * Real.log (m s)) * z x ^ 2 := by
      intro x
      have hr := rG_pos a hδ s (z x)
      have hfrac : (2 * (a + s * z x) * z x) ^ 2 / rG a δ s (z x) ≤ 4 * z x ^ 2 := by
        rw [div_le_iff₀ hr]
        unfold rG
        nlinarith [sq_nonneg (z x), sq_nonneg δ, sq_nonneg (z x * δ),
          sq_nonneg ((a + s * z x) * z x)]
      simp only [rΦ2, hh]
      nlinarith [hfrac]
    have hI2 : Integrable (fun x => rΦ2 a δ s (z x)) μ :=
      integrable_comp_of_bounded ((continuous_rΦ2 a hδ).comp
        (continuous_const.prodMk continuous_id)) hz hB
    have hIh : Integrable (fun x => z x ^ 2 * h x) μ := by
      obtain ⟨Ch, hCh⟩ := hhb
      refine hz2.mul_bdd (c := Ch) hhm.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]; exact hCh x
    have e1 : Integrable (fun x => 2 * (z x ^ 2 * h x)) μ := hIh.const_mul 2
    have e2 : Integrable (fun x => (6 + 2 * Real.log (m s)) * z x ^ 2) μ := hz2.const_mul _
    have e3 : Integrable (fun x => 2 * (z x ^ 2 * h x) + (6 + 2 * Real.log (m s)) * z x ^ 2) μ :=
      e1.add e2
    have hint := integral_mono hI2 e3 hpt
    rw [integral_add e1 e2, integral_const_mul,
      integral_const_mul] at hint
    have hsq : 0 ≤ m' s ^ 2 / m s := div_nonneg (sq_nonneg _) hms.le
    simp only [hw'', hV2, hC]
    nlinarith [hint, hdual, hsq]
  -- Taylor
  set k : ℝ → ℝ := fun s => w s - C * s ^ 2 with hk
  have hkd : ∀ s, HasDerivAt k (w' s - C * (2 * s)) s := fun s => by
    have := (hwd s).sub (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul C)
    have hf : k = fun s => w s - C * (s * s) := by funext s; simp only [hk]; ring
    rw [hf]
    convert this using 1
    ring
  have hkd' : ∀ s, HasDerivAt (fun s => w' s - C * (2 * s)) (w'' s - 2 * C) s := fun s => by
    have := (hwd' s).sub (((hasDerivAt_id' s).const_mul 2).const_mul C)
    convert this using 1
    ring
  have hT := le_of_deriv2_nonpos hkd hkd' fun s => by linarith [hw''le s]
  -- values at `0`
  have hW10 : W1 0 = (a ^ 2 + δ ^ 2) * Real.log (a ^ 2 + δ ^ 2) := by
    simp [hW1, rΦ0, rG]
  have hV10 : V1 0 = 2 * a * Z1 * (Real.log (a ^ 2 + δ ^ 2) + 1) := by
    simp only [hV1, rΦ1, rG, zero_mul, add_zero]
    have : ∀ x, 2 * a * z x * (Real.log (a ^ 2 + δ ^ 2) + 1) =
        (2 * a * (Real.log (a ^ 2 + δ ^ 2) + 1)) * z x := fun x => by ring
    simp only [this, integral_const_mul]
    ring
  have hm0 : m 0 = a ^ 2 + δ ^ 2 := by simp [hm]
  have hk0 : k 0 = 0 := by simp [hk, hw, hW10, hm0]
  have hk'0 : w' 0 - C * (2 * 0) = 0 := by simp [hw', hV10, hm0, hm']
  -- value at `1`
  have hk1 : k 1 = entR μ (fun x => (a + z x) ^ 2 + δ ^ 2) - C := by
    simp only [hk, hw, hW1, entR, rΦ0, rG, one_mul, one_pow, mul_one]
    rw [show (∫ x, ((a + z x) ^ 2 + δ ^ 2) ∂μ) = m 1 by
      rw [← hmint 1]; simp [rG]]
  rw [hk0, hk'0, hk1] at hT
  linarith

end Bounded

end UniformLSI.Lib.GroundState

end
