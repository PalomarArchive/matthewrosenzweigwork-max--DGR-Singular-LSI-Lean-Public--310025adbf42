module

public import RieszPoincare.Providers.AnnContinuum.Upstream.Darboux
public import RieszPoincare.Providers.AnnContinuum.Upstream.Polar
public import RieszPoincare.Providers.AnnContinuum.Upstream.Rotation

@[expose] public section

/-!
# The continuum annular integral in zonal coordinates

Adapted from E-15's `work/eu-limreg/RieszPoincare/Providers/EuclidLimReg/Annulus.lean`
(sha256 74c889791021f1d83839f231e5f36be13dcbcee1ae0b75a3832e2da370801535): identical
proofs, with the import of `EuclidMacroCore.Interfaces` replaced by a local definition of the
frequency annulus `freqAnnulus`, and the namespace changed to `RieszPoincare.Providers.AnnContinuum`.

The annular integral of `|(I−k̂⊗k̂)ℓ|² [|ℓ+k|^{-p} + |ℓ−k|^{-p} − 2|ℓ|^{-p}]` (with `d = n + 2`)
is rewritten, after rotating `ℓ` onto the first axis and passing to cylindrical–polar
coordinates `k = (r cos θ, r sin θ · ω)`, as an `r`-integral over `[R, 2R]` of the zonal integrals
`|ℓ|² ∫₀^π sin^{d}θ [Q(r,θ)^{-p/2} + Q(r,π-θ)^{-p/2} - 2|ℓ|^{-p}] dθ`
(the transverse factor `|ℓ|² sin²θ` turning the `S^{d-1}` weight `sin^{d-2}` into the
`S^{d+1}` weight `sin^d`: the dimension shift of `lem:ann#continuum-angular-sign`).
-/

open Real MeasureTheory Set Function WithLp
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.AnnContinuum

open RieszPoincare.EuclidLimReg

/-- The frequency annulus `R ≤ |k| ≤ 2R`. -/
def freqAnnulus {d : ℕ} (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {k | R ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * R}


lemma norm_rpow_neg_eq {E : Type*} [SeminormedAddCommGroup E] (v : E) (p : ℝ) :
    ‖v‖ ^ (-p) = (‖v‖ ^ 2) ^ (-p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg v)]; congr 1; push_cast; ring

/-- The annulus `R² ≤ x² + ρ² ≤ 4R²` in the half-plane variables. -/
def inAnn (R : ℝ) (z : ℝ × ℝ) : Prop := R ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ 4 * R ^ 2

noncomputable instance (R : ℝ) : DecidablePred (inAnn R) := fun _ => Classical.dec _

lemma measurableSet_inAnn (R : ℝ) : MeasurableSet {z : ℝ × ℝ | inAnn R z} := by
  show MeasurableSet ({z : ℝ × ℝ | R ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2} ∩ {z | z.1 ^ 2 + z.2 ^ 2 ≤ 4 * R ^ 2})
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) measurable_const)

/-- Indicator of the annulus in the half-plane variables. -/
noncomputable def fOne (R : ℝ) (z : ℝ × ℝ) : ℝ := if inAnn R z then 1 else 0

/-- The annular-multiplier integrand in the half-plane variables `(x, ρ) = (k·ℓ̂, |k_⊥|)`. -/
noncomputable def fT (p a R : ℝ) (z : ℝ × ℝ) : ℝ :=
  if inAnn R z then
    (a ^ 2 - (z.1 * a) ^ 2 / (z.1 ^ 2 + z.2 ^ 2)) *
      (((a + z.1) ^ 2 + z.2 ^ 2) ^ (-p / 2) + ((a - z.1) ^ 2 + z.2 ^ 2) ^ (-p / 2) - 2 * a ^ (-p))
  else 0

lemma measurable_fOne (R : ℝ) : Measurable (fOne R) :=
  Measurable.ite (measurableSet_inAnn R) measurable_const measurable_const

lemma measurable_fT (p a R : ℝ) : Measurable (fT p a R) :=
  Measurable.ite (measurableSet_inAnn R) (by fun_prop) measurable_const

lemma fOne_supp (R : ℝ) (z : ℝ × ℝ) (hz : 4 * R ^ 2 < z.1 ^ 2 + z.2 ^ 2) : fOne R z = 0 := by
  simp [fOne, inAnn, not_le.2 hz]

lemma fT_supp (p a R : ℝ) (z : ℝ × ℝ) (hz : 4 * R ^ 2 < z.1 ^ 2 + z.2 ^ 2) : fT p a R z = 0 := by
  simp [fT, inAnn, not_le.2 hz]

lemma fOne_bdd (R : ℝ) (z : ℝ × ℝ) : |fOne R z| ≤ 1 := by
  unfold fOne; split_ifs <;> simp

/-- `ρ² Q^{-p/2} ≤ M^{1-p/2}` when `ρ² ≤ Q ≤ M`, `0 < p < 2`. -/
lemma sq_mul_rpow_le {ρ Q M p : ℝ} (hp : 0 < p) (hp2 : p < 2) (hρQ : ρ ^ 2 ≤ Q) (hQM : Q ≤ M) :
    ρ ^ 2 * Q ^ (-p / 2) ≤ M ^ (1 - p / 2) := by
  have hQ0 : 0 ≤ Q := (sq_nonneg ρ).trans hρQ
  rcases hQ0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), mul_zero]; exact Real.rpow_nonneg (hQ0.trans hQM) _
  · calc ρ ^ 2 * Q ^ (-p / 2) ≤ Q * Q ^ (-p / 2) :=
          mul_le_mul_of_nonneg_right hρQ (Real.rpow_nonneg hQ0 _)
      _ = Q ^ (1 - p / 2) := by
          rw [show (1 : ℝ) - p / 2 = 1 + -p / 2 by ring, Real.rpow_add h, Real.rpow_one]
      _ ≤ M ^ (1 - p / 2) := Real.rpow_le_rpow hQ0 hQM (by linarith)

lemma fT_bdd {p a R : ℝ} (hp : 0 < p) (hp2 : p < 2) (ha : 0 < a) (hR : 0 < R) (z : ℝ × ℝ) :
    |fT p a R z| ≤ 2 * (a ^ 2 / R ^ 2) * ((a + 2 * R) ^ 2 + 4 * R ^ 2) ^ (1 - p / 2) +
      2 * a ^ 2 * a ^ (-p) := by
  set M := ((a + 2 * R) ^ 2 + 4 * R ^ 2)
  have hM0 : 0 ≤ M ^ (1 - p / 2) := Real.rpow_nonneg (by positivity) _
  have hap : 0 ≤ a ^ (-p) := Real.rpow_nonneg ha.le _
  unfold fT
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    set x := z.1; set ρ := z.2
    have hq : 0 < x ^ 2 + ρ ^ 2 := lt_of_lt_of_le (by positivity) h1
    have htr : a ^ 2 - (x * a) ^ 2 / (x ^ 2 + ρ ^ 2) = a ^ 2 * ρ ^ 2 / (x ^ 2 + ρ ^ 2) := by
      field_simp; ring
    have hx : |x| ≤ 2 * R := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.elim (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
      nlinarith [sq_nonneg ρ]
    have hρ2 : ρ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [sq_nonneg x]
    have hQp : (a + x) ^ 2 + ρ ^ 2 ≤ M := by
      have : (a + x) ^ 2 ≤ (a + 2 * R) ^ 2 := by
        apply sq_le_sq' <;> nlinarith [abs_le.1 hx]
      simp only [M]; linarith
    have hQm : (a - x) ^ 2 + ρ ^ 2 ≤ M := by
      have : (a - x) ^ 2 ≤ (a + 2 * R) ^ 2 := by
        apply sq_le_sq' <;> nlinarith [abs_le.1 hx]
      simp only [M]; linarith
    have hAp := sq_mul_rpow_le hp hp2 (le_add_of_nonneg_left (sq_nonneg (a + x))) hQp
    have hAm := sq_mul_rpow_le hp hp2 (le_add_of_nonneg_left (sq_nonneg (a - x))) hQm
    have hGp : 0 ≤ ((a + x) ^ 2 + ρ ^ 2) ^ (-p / 2) := Real.rpow_nonneg (by positivity) _
    have hGm : 0 ≤ ((a - x) ^ 2 + ρ ^ 2) ^ (-p / 2) := Real.rpow_nonneg (by positivity) _
    have hfrac : a ^ 2 / (x ^ 2 + ρ ^ 2) ≤ a ^ 2 / R ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    have htr_le : a ^ 2 * ρ ^ 2 / (x ^ 2 + ρ ^ 2) ≤ a ^ 2 := by
      rw [div_le_iff₀ hq]; nlinarith [sq_nonneg x, sq_nonneg a]
    have htr0 : 0 ≤ a ^ 2 * ρ ^ 2 / (x ^ 2 + ρ ^ 2) := by positivity
    rw [htr, abs_le]
    have e1 : a ^ 2 * ρ ^ 2 / (x ^ 2 + ρ ^ 2) * ((a + x) ^ 2 + ρ ^ 2) ^ (-p / 2) =
        a ^ 2 / (x ^ 2 + ρ ^ 2) * (ρ ^ 2 * ((a + x) ^ 2 + ρ ^ 2) ^ (-p / 2)) := by ring
    have e2 : a ^ 2 * ρ ^ 2 / (x ^ 2 + ρ ^ 2) * ((a - x) ^ 2 + ρ ^ 2) ^ (-p / 2) =
        a ^ 2 / (x ^ 2 + ρ ^ 2) * (ρ ^ 2 * ((a - x) ^ 2 + ρ ^ 2) ^ (-p / 2)) := by ring
    have b1 : a ^ 2 * ρ ^ 2 / (x ^ 2 + ρ ^ 2) * ((a + x) ^ 2 + ρ ^ 2) ^ (-p / 2) ≤
        a ^ 2 / R ^ 2 * M ^ (1 - p / 2) := by
      rw [e1]; exact mul_le_mul hfrac hAp (by positivity) (by positivity)
    have b2 : a ^ 2 * ρ ^ 2 / (x ^ 2 + ρ ^ 2) * ((a - x) ^ 2 + ρ ^ 2) ^ (-p / 2) ≤
        a ^ 2 / R ^ 2 * M ^ (1 - p / 2) := by
      rw [e2]; exact mul_le_mul hfrac hAm (by positivity) (by positivity)
    have b3 := mul_le_mul_of_nonneg_right htr_le hap
    have c1 := mul_nonneg htr0 hGp
    have c2 := mul_nonneg htr0 hGm
    have c3 := mul_nonneg htr0 hap
    constructor <;> nlinarith
  · simp only [abs_zero]; positivity

/-! ### Identification of the integrand in rotated coordinates -/

/-- The integrand of `annularMultiplier` with `p = d - s`. -/
noncomputable def annIntegrand {d : ℕ} (p : ℝ) (ℓ k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖ℓ‖ ^ 2 - ⟪k, ℓ⟫ ^ 2 / ‖k‖ ^ 2) * (‖ℓ + k‖ ^ (-p) + ‖ℓ - k‖ ^ (-p) - 2 * ‖ℓ‖ ^ (-p))

lemma mem_freqAnnulus_iff {d : ℕ} {R : ℝ} (hR : 0 < R) (k : EuclideanSpace ℝ (Fin d)) :
    k ∈ freqAnnulus R ↔ R ^ 2 ≤ ‖k‖ ^ 2 ∧ ‖k‖ ^ 2 ≤ 4 * R ^ 2 := by
  show R ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * R ↔ _
  rw [← sq_le_sq₀ hR.le (norm_nonneg k), show 4 * R ^ 2 = (2 * R) ^ 2 by ring,
    sq_le_sq₀ (norm_nonneg k) (by positivity)]

section Ident

variable {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin (n + 2))}
  {U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] Cyl n}

lemma indicator_annIntegrand_eq {p R : ℝ} (hR : 0 < R) (hU : U ℓ = toLp 2 (‖ℓ‖, 0)) (x : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (freqAnnulus R).indicator (annIntegrand p ℓ) (U.symm (toLp 2 (x, y))) =
      fT p ‖ℓ‖ R (x, ‖y‖) := by
  have hk := rot_norm_sq (U := U) x y
  have hcond : U.symm (toLp 2 (x, y)) ∈ freqAnnulus R ↔ inAnn R (x, ‖y‖) := by
    rw [mem_freqAnnulus_iff hR, hk]; rfl
  by_cases h : inAnn R (x, ‖y‖)
  · rw [indicator_of_mem (hcond.2 h), fT, if_pos h, annIntegrand, norm_rpow_neg_eq (ℓ + _),
      norm_rpow_neg_eq (ℓ - _), rot_add_norm_sq hU, rot_sub_norm_sq hU, rot_inner hU, hk]
  · rw [indicator_of_notMem (fun h' => h (hcond.1 h')), fT, if_neg h]

lemma indicator_one_eq {R : ℝ} (hR : 0 < R) (x : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (freqAnnulus R).indicator (fun _ => (1 : ℝ)) (U.symm (toLp 2 (x, y))) = fOne R (x, ‖y‖) := by
  have hk := rot_norm_sq (U := U) x y
  have hcond : U.symm (toLp 2 (x, y)) ∈ freqAnnulus R ↔ inAnn R (x, ‖y‖) := by
    rw [mem_freqAnnulus_iff hR, hk]; rfl
  by_cases h : inAnn R (x, ‖y‖)
  · rw [indicator_of_mem (hcond.2 h), fOne, if_pos h]
  · rw [indicator_of_notMem (fun h' => h (hcond.1 h')), fOne, if_neg h]

end Ident

/-! ### Evaluation in polar coordinates -/

lemma polar_eval (n : ℕ) (f : ℝ × ℝ → ℝ) {r : ℝ} (hr : 0 < r) (h : ℝ → ℝ)
    (hh : ∀ θ ∈ Ioo 0 π, r ^ (n + 1) * sin θ ^ n * f (r * cos θ, r * sin θ) = h θ) :
    ∫ θ in Ioo (-π) π, polarInt n f r θ = ∫ θ in (0)..π, h θ := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo_left (by linarith [pi_pos]) : Ioo 0 π ⊆ Ioo (-π) π)]
  · rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    rw [← hh θ hθ]
    simp only [polarInt, halfPlane, if_pos (mul_pos hr (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))]
    ring
  · intro θ ⟨hθ1, hθ2⟩
    have hθ0 : θ ≤ 0 := by
      by_contra h0; exact hθ2 ⟨lt_of_not_ge h0, hθ1.2⟩
    have hs : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ1.1.le
    simp [polarInt, halfPlane, not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr.le hs)]

lemma inAnn_polar_iff {R r θ : ℝ} (hR : 0 < R) (hr : 0 < r) :
    inAnn R (r * cos θ, r * sin θ) ↔ R ≤ r ∧ r ≤ 2 * R := by
  have e : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  simp only [inAnn, e]
  rw [sq_le_sq₀ hR.le hr.le, show 4 * R ^ 2 = (2 * R) ^ 2 by ring, sq_le_sq₀ hr.le (by positivity)]

lemma fT_polar {p a R r θ : ℝ} (hR : 0 < R) (hr : 0 < r) :
    fT p a R (r * cos θ, r * sin θ) =
      if R ≤ r ∧ r ≤ 2 * R then
        a ^ 2 * sin θ ^ 2 * (qf a r θ ^ (-p / 2) + qf a r (π - θ) ^ (-p / 2) - 2 * a ^ (-p))
      else 0 := by
  have e : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  unfold fT
  by_cases h : R ≤ r ∧ r ≤ 2 * R
  · rw [if_pos ((inAnn_polar_iff hR hr).2 h), if_pos h]
    simp only
    have e1 : (a + r * cos θ) ^ 2 + (r * sin θ) ^ 2 = qf a r θ := by
      unfold qf; linear_combination r ^ 2 * sin_sq_add_cos_sq θ
    have e2 : (a - r * cos θ) ^ 2 + (r * sin θ) ^ 2 = qf a r (π - θ) := by
      unfold qf; rw [cos_pi_sub]; linear_combination r ^ 2 * sin_sq_add_cos_sq θ
    have e3 : a ^ 2 - (r * cos θ * a) ^ 2 / ((r * cos θ) ^ 2 + (r * sin θ) ^ 2) =
        a ^ 2 * sin θ ^ 2 := by
      rw [e]; field_simp; linear_combination (-(a ^ 2)) * sin_sq_add_cos_sq θ
    rw [e1, e2, e3]
  · rw [if_neg (fun h' => h ((inAnn_polar_iff hR hr).1 h')), if_neg h]

lemma fOne_polar {R r θ : ℝ} (hR : 0 < R) (hr : 0 < r) :
    fOne R (r * cos θ, r * sin θ) = if R ≤ r ∧ r ≤ 2 * R then 1 else 0 := by
  unfold fOne
  by_cases h : R ≤ r ∧ r ≤ 2 * R
  · rw [if_pos ((inAnn_polar_iff hR hr).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((inAnn_polar_iff hR hr).1 h')), if_neg h]

lemma sinInt_le_pi (n : ℕ) : sinInt n ≤ π := by
  unfold sinInt
  calc ∫ θ in (0)..π, sin θ ^ n ≤ ∫ θ in (0)..π, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on pi_pos.le
          ((by fun_prop : Continuous fun θ => sin θ ^ n).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro θ hθ
        exact pow_le_one₀ (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (sin_le_one θ)
    _ = π := by simp

end RieszPoincare.Providers.AnnContinuum
