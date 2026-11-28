import RieszPoincare.Providers.WholeRmeso.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false

/-!
# The radial profile of the first-order field (`sec:Rlocal#newtonian-field`, L3001–L3010)

For the radial bump `ψ(y) = Φ(|y|²)` (`Φ = bumpProfile d`), the field
`W₀(y) = G(|y|²) y` with
`G(t) = ½ t^{-d/2} ∫₀ᵗ Φ(σ) σ^{d/2-1} dσ` (`= 1/d` for `t ≤ (d+1)²`)
has `div W₀ = d G + 2t G' = Φ`.  This file proves, for `d ≥ 2`: `G` is `C^∞` on `ℝ`;
`d G(t) + 2t G'(t) = Φ(t)` for `t ≥ 0`; `0 ≤ G`; and `(G + 2t|G'|)(1+t)^{d/2}` is bounded.
**Route:** the source's Newtonian field `∇Δ^{-1}ψ_Q` (fundamental solution) is replaced by this
explicit radial field, which has the same divergence and the same decay bounds; only those
properties are used.
-/

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.WholeRmeso

/-- `Φ(σ) σ^{d/2-1}`. -/
noncomputable def fieldIntegrand (d : ℕ) (σ : ℝ) : ℝ := bumpProfile d σ * σ ^ ((d : ℝ) / 2 - 1)

/-- `F(t) = ∫₀ᵗ Φ(σ) σ^{d/2-1} dσ`. -/
noncomputable def fieldPrim (d : ℕ) (t : ℝ) : ℝ := ∫ σ in (0 : ℝ)..t, fieldIntegrand d σ

/-- `G(t) = 1/d` for `t < (d+1)²`, `½ t^{-d/2} F(t)` otherwise. -/
noncomputable def fieldG (d : ℕ) (t : ℝ) : ℝ :=
  if t < ((d : ℝ) + 1) ^ 2 then 1 / d else 1 / 2 * t ^ (-(d : ℝ) / 2) * fieldPrim d t

variable {d : ℕ}

lemma continuous_fieldIntegrand (hd : 2 ≤ d) : Continuous (fieldIntegrand d) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact (contDiff_bumpProfile d (n := 0)).continuous.mul
    (Real.continuous_rpow_const (by linarith))

lemma hasDerivAt_fieldPrim (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (fieldPrim d) (fieldIntegrand d t) t :=
  ((continuous_fieldIntegrand hd).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma deriv_fieldPrim (hd : 2 ≤ d) : deriv (fieldPrim d) = fieldIntegrand d :=
  funext fun t => (hasDerivAt_fieldPrim hd t).deriv

lemma fieldIntegrand_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ fieldIntegrand d σ :=
  mul_nonneg (bumpProfile_nonneg _ _) (Real.rpow_nonneg hσ _)

lemma fieldIntegrand_le {σ : ℝ} (hσ : 0 ≤ σ) : fieldIntegrand d σ ≤ σ ^ ((d : ℝ) / 2 - 1) := by
  unfold fieldIntegrand
  have := Real.rpow_nonneg hσ ((d : ℝ) / 2 - 1)
  nlinarith [bumpProfile_le_one d σ]

lemma integral_rpow_half (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ σ in (0 : ℝ)..t, σ ^ ((d : ℝ) / 2 - 1) = t ^ ((d : ℝ) / 2) / ((d : ℝ) / 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [integral_rpow (Or.inl (by linarith))]
  have h1 : (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 := by ring
  rw [h1, Real.zero_rpow (by positivity), sub_zero]

lemma fieldPrim_small (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ((d : ℝ) + 1) ^ 2) :
    fieldPrim d t = t ^ ((d : ℝ) / 2) / ((d : ℝ) / 2) := by
  unfold fieldPrim
  rw [← integral_rpow_half hd ht0]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le ht0] at hσ
  simp only [fieldIntegrand]
  rw [bumpProfile_eq_one (hσ.2.trans ht), one_mul]

lemma fieldPrim_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fieldPrim d t :=
  intervalIntegral.integral_nonneg ht fun σ hσ => fieldIntegrand_nonneg hσ.1

lemma fieldPrim_le_small (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    fieldPrim d t ≤ t ^ ((d : ℝ) / 2) / ((d : ℝ) / 2) := by
  rw [← integral_rpow_half hd ht]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine intervalIntegral.integral_mono_on ht ((continuous_fieldIntegrand hd).intervalIntegrable _ _)
    ((Real.continuous_rpow_const (by linarith)).intervalIntegrable _ _) fun σ hσ => ?_
  exact fieldIntegrand_le hσ.1

lemma fieldPrim_le_large (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    fieldPrim d t ≤ (((d : ℝ) + 2) ^ 2) ^ ((d : ℝ) / 2) / ((d : ℝ) / 2) := by
  set T₂ := ((d : ℝ) + 2) ^ 2
  have hT₂ : 0 ≤ T₂ := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rcases le_total t T₂ with h | h
  · refine (fieldPrim_le_small hd ht).trans ?_
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht h (by positivity)) (by positivity)
  · have hsplit : fieldPrim d t = fieldPrim d T₂ + ∫ σ in T₂..t, fieldIntegrand d σ := by
      unfold fieldPrim
      rw [intervalIntegral.integral_add_adjacent_intervals
        ((continuous_fieldIntegrand hd).intervalIntegrable _ _)
        ((continuous_fieldIntegrand hd).intervalIntegrable _ _)]
    have hzero : ∫ σ in T₂..t, fieldIntegrand d σ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun σ hσ => ?_]
      · simp
      · rw [uIcc_of_le h] at hσ
        simp only [fieldIntegrand]
        rw [bumpProfile_eq_zero hσ.1, zero_mul]
    rw [hsplit, hzero, add_zero]
    exact fieldPrim_le_small hd hT₂

lemma fieldIntegrand_contDiffOn (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (fieldIntegrand d) (Ioi 0) := by
  intro t ht
  refine (((contDiff_bumpProfile d).contDiffAt).mul ?_).contDiffWithinAt
  exact Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)

lemma fieldPrim_contDiffOn (hd : 2 ≤ d) : ContDiffOn ℝ ∞ (fieldPrim d) (Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi, deriv_fieldPrim hd]
  exact ⟨fun t _ => (hasDerivAt_fieldPrim hd t).differentiableAt.differentiableWithinAt,
    fieldIntegrand_contDiffOn hd⟩

/-- The formula branch `½ t^{-d/2} F(t)`. -/
noncomputable def fieldGf (d : ℕ) (t : ℝ) : ℝ := 1 / 2 * t ^ (-(d : ℝ) / 2) * fieldPrim d t

lemma fieldG_eq_f (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) : fieldG d t = fieldGf d t := by
  unfold fieldG fieldGf
  split_ifs with h
  · rw [fieldPrim_small hd ht.le h.le]
    have hd0 : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
    rw [mul_div_assoc', mul_assoc, ← Real.rpow_add ht]
    simp only [neg_div, neg_add_cancel, Real.rpow_zero]
    field_simp
  · rfl

lemma fieldG_eq_const {t : ℝ} (ht : t < ((d : ℝ) + 1) ^ 2) : fieldG d t = 1 / d := by
  unfold fieldG; rw [if_pos ht]

lemma contDiff_fieldG (hd : 2 ≤ d) : ContDiff ℝ ∞ (fieldG d) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (((d : ℝ) + 1) ^ 2) with h | h
  · have hev : fieldG d =ᶠ[𝓝 t] fun _ => 1 / (d : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun u hu => fieldG_eq_const hu
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have ht : 1 < t := by
      have : (1 : ℝ) < ((d : ℝ) + 1) ^ 2 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      linarith
    have hev : fieldG d =ᶠ[𝓝 t] fieldGf d :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u (hu : 1 < u) => fieldG_eq_f hd (by linarith)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    unfold fieldGf
    refine (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (by linarith))).mul ?_
    exact (fieldPrim_contDiffOn hd).contDiffAt (Ioi_mem_nhds (by linarith : (0 : ℝ) < t))

/-- `d G(t) + 2t G'(t) = Φ(t)` for `t ≥ 0`. -/
theorem fieldG_ode (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    d * fieldG d t + 2 * t * deriv (fieldG d) t = bumpProfile d t := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  rcases lt_or_ge t (((d : ℝ) + 1) ^ 2) with h | h
  · have hev : fieldG d =ᶠ[𝓝 t] fun _ => 1 / (d : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun u hu => fieldG_eq_const hu
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const, fieldG_eq_const h, bumpProfile_eq_one h.le,
      mul_zero, add_zero, mul_one_div_cancel hd0.ne']
  · have ht1 : 1 < t := by nlinarith
    have htp : 0 < t := by linarith
    have hev : fieldG d =ᶠ[𝓝 t] fieldGf d :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun u (hu : 1 < u) => fieldG_eq_f hd (by linarith)
    have hder : HasDerivAt (fieldGf d) (1 / 2 * ((-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 - 1) *
        fieldPrim d t + t ^ (-(d : ℝ) / 2) * fieldIntegrand d t)) t := by
      have h1 := Real.hasDerivAt_rpow_const (x := t) (p := -(d : ℝ) / 2) (Or.inl htp.ne')
      have h2 := (h1.mul (hasDerivAt_fieldPrim hd t)).const_mul (1 / 2 : ℝ)
      have e : fieldGf d = fun y => 1 / 2 * (y ^ (-(d : ℝ) / 2) * fieldPrim d y) := by
        funext y; unfold fieldGf; ring
      rw [e]; exact h2
    rw [Filter.EventuallyEq.deriv_eq hev, hder.deriv, fieldG_eq_f hd htp]
    unfold fieldGf fieldIntegrand
    have e1 : t * t ^ (-(d : ℝ) / 2 - 1) = t ^ (-(d : ℝ) / 2) := by
      have := Real.rpow_add htp 1 (-(d : ℝ) / 2 - 1)
      rw [Real.rpow_one] at this
      rw [← this]; congr 1; ring
    have e2 : t * (t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2 - 1)) = 1 := by
      rw [← Real.rpow_add htp, show -(d : ℝ) / 2 + ((d : ℝ) / 2 - 1) = -1 by ring,
        Real.rpow_neg_one, mul_inv_cancel₀ htp.ne']
    have : 2 * t * (1 / 2 * ((-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 - 1) * fieldPrim d t +
        t ^ (-(d : ℝ) / 2) * (bumpProfile d t * t ^ ((d : ℝ) / 2 - 1)))) =
        (-(d : ℝ) / 2) * (t * t ^ (-(d : ℝ) / 2 - 1)) * fieldPrim d t +
          bumpProfile d t * (t * (t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2 - 1))) := by ring
    rw [this, e1, e2]
    ring

lemma fieldG_nonneg (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fieldG d t := by
  unfold fieldG
  split_ifs
  · positivity
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht _)) (fieldPrim_nonneg ht)

/-- `G(t) (1+t)^{d/2} ≤ C_G` for `t ≥ 0`. -/
theorem fieldG_decay (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    fieldG d t * (1 + t) ^ ((d : ℝ) / 2) ≤ C := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set T₁ := ((d : ℝ) + 1) ^ 2
  set A := (((d : ℝ) + 2) ^ 2) ^ ((d : ℝ) / 2) / ((d : ℝ) / 2)
  have hA : 0 ≤ A := by positivity
  refine ⟨1 / d * (1 + T₁) ^ ((d : ℝ) / 2) + 1 / 2 * A * 2 ^ ((d : ℝ) / 2), by positivity, ?_⟩
  intro t ht
  have hp : 0 ≤ (d : ℝ) / 2 := by positivity
  rcases lt_or_ge t T₁ with h | h
  · rw [fieldG_eq_const h]
    have : (1 + t) ^ ((d : ℝ) / 2) ≤ (1 + T₁) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp
    have : 0 ≤ 1 / 2 * A * 2 ^ ((d : ℝ) / 2) := by positivity
    have : 1 / (d : ℝ) * (1 + t) ^ ((d : ℝ) / 2) ≤ 1 / d * (1 + T₁) ^ ((d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by assumption) (by positivity)
    linarith
  · have ht1 : 1 ≤ t := by
      have : (1 : ℝ) ≤ T₁ := by simp only [T₁]; nlinarith
      linarith
    have htp : 0 < t := by linarith
    unfold fieldG; rw [if_neg (not_lt.2 h)]
    have hF := fieldPrim_le_large hd ht
    -- `(1+t)^{d/2} ≤ 2^{d/2} t^{d/2}`
    have h1 : (1 + t) ^ ((d : ℝ) / 2) ≤ 2 ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) htp.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hp
    have h2 : t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add htp, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hpos : 0 ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_nonneg htp.le _
    have hF0 := fieldPrim_nonneg (d := d) ht
    calc 1 / 2 * t ^ (-(d : ℝ) / 2) * fieldPrim d t * (1 + t) ^ ((d : ℝ) / 2)
        ≤ 1 / 2 * t ^ (-(d : ℝ) / 2) * A * (2 ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) := by
          gcongr
      _ = 1 / 2 * A * 2 ^ ((d : ℝ) / 2) * (t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) := by ring
      _ = 1 / 2 * A * 2 ^ ((d : ℝ) / 2) := by rw [h2, mul_one]
      _ ≤ _ := by
          have : 0 ≤ 1 / (d : ℝ) * (1 + T₁) ^ ((d : ℝ) / 2) := by positivity
          linarith

/-- `(G + 2t|G'|)(1+t)^{d/2} ≤ C` for `t ≥ 0`. -/
theorem fieldG_deriv_decay (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    (fieldG d t + 2 * t * |deriv (fieldG d) t|) * (1 + t) ^ ((d : ℝ) / 2) ≤ C := by
  obtain ⟨CG, hCG, hG⟩ := fieldG_decay hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set T₂ := ((d : ℝ) + 2) ^ 2
  refine ⟨(d + 1) * CG + (1 + T₂) ^ ((d : ℝ) / 2), by positivity, ?_⟩
  intro t ht
  have hode := fieldG_ode hd ht
  have hG0 := fieldG_nonneg hd ht
  have hp : 0 ≤ (d : ℝ) / 2 := by positivity
  have hw : 0 ≤ (1 + t) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  -- `2t|G'| ≤ Φ + d G`
  have h1 : 2 * t * |deriv (fieldG d) t| ≤ bumpProfile d t + d * fieldG d t := by
    have e : 2 * t * |deriv (fieldG d) t| = |2 * t * deriv (fieldG d) t| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t)]
    rw [e, show 2 * t * deriv (fieldG d) t = bumpProfile d t - d * fieldG d t by linarith]
    have := bumpProfile_nonneg d t
    have : 0 ≤ (d : ℝ) * fieldG d t := mul_nonneg (by positivity) hG0
    rw [abs_le]; constructor <;> linarith
  -- `Φ(t)(1+t)^{d/2} ≤ (1+T₂)^{d/2}`
  have h2 : bumpProfile d t * (1 + t) ^ ((d : ℝ) / 2) ≤ (1 + T₂) ^ ((d : ℝ) / 2) := by
    rcases le_total T₂ t with h | h
    · rw [bumpProfile_eq_zero h, zero_mul]; positivity
    · calc bumpProfile d t * (1 + t) ^ ((d : ℝ) / 2) ≤ 1 * (1 + t) ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (bumpProfile_le_one d t) hw
        _ ≤ (1 + T₂) ^ ((d : ℝ) / 2) := by
            rw [one_mul]; exact Real.rpow_le_rpow (by linarith) (by linarith) hp
  have h3 := hG t ht
  calc (fieldG d t + 2 * t * |deriv (fieldG d) t|) * (1 + t) ^ ((d : ℝ) / 2)
      ≤ (fieldG d t + (bumpProfile d t + d * fieldG d t)) * (1 + t) ^ ((d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hw
    _ = (d + 1) * (fieldG d t * (1 + t) ^ ((d : ℝ) / 2)) +
          bumpProfile d t * (1 + t) ^ ((d : ℝ) / 2) := by ring
    _ ≤ (d + 1) * CG + (1 + T₂) ^ ((d : ℝ) / 2) := by
        gcongr

end RieszPoincare.Providers.WholeRmeso
