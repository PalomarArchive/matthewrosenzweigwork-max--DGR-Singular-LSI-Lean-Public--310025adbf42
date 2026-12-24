module

public import RieszPoincare.Providers.TorusPair.Continuum.RieszPowHessian

@[expose] public section

/-!
# Pilot: Kraichnan–Riesz contraction (FROZEN statements)


They are byte-identical to the elaborated declarations that passed the independent statement
audit; see `FROZEN_STATEMENTS.md` for the recorded text and hashes.
The `_DRAFT` suffix is part of the frozen names and is kept unchanged.

Source: main manuscript `eq:covariance-contraction` (L462–470), general exponent `t`
(L534–537), manuscript range (L71, L232); companion `eq:contraction` (L446–456).
-/

/-- **FROZEN 2026-11-23.** Kraichnan–Riesz contraction identity (helper form, no range).
`Q z i j` is the source's `Q(z) = c|z|^ξ (I − ξ/(d+ξ−1) ẑ⊗ẑ)`; the double sum is the
Frobenius pairing `Q : D²(|·|^{−s})(z)`. The frozen binder `hd : 2 ≤ d` matches the source and
is not needed by the algebra (an unused-variable lint warning is expected). -/
theorem kraichnanRiesz_contraction_DRAFT
    (d : ℕ) (hd : 2 ≤ d) (s t ξ c : ℝ)
    (hξ : ξ = 2 + s - t)
    (hden : (d : ℝ) + ξ - 1 ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z ≠ 0) :
    let Q : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      c * ‖z‖ ^ ξ *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j
          - ξ / ((d : ℝ) + ξ - 1) * (z i / ‖z‖) * (z j / ‖z‖))
    let D2 : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-s))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    ∑ i, ∑ j, Q i j * D2 i j
      = -(c * s * ((d : ℝ) - 1) * ((d : ℝ) - t) / ((d : ℝ) + ξ - 1)) * ‖z‖ ^ (-t) := by
    intro Q D2
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set r := ‖z‖ with hr_def
    set w : Fin d → ℝ := fun i => z i / r with hw_def
    have hw : ∑ i, w i ^ 2 = 1 := by
      simp only [hw_def, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
      exact div_self (by positivity)
    have hQ : ∀ i j, Q i j = c * r ^ ξ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j
        - ξ / ((d : ℝ) + ξ - 1) * w i * w j) := fun i j => by
      simp only [Q, hw_def]; ring
    have hD2 : ∀ i j, D2 i j = -s * r ^ (-s - 2) * (1 : Matrix (Fin d) (Fin d) ℝ) i j
        + -s * (-s - 2) * (r ^ (-s - 4) * r ^ 2) * w i * w j := fun i j => by
      simp only [D2]
      rw [RieszPilot.fderiv_fderiv_norm_rpow_apply (-s) hz, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, Matrix.one_apply,
        PiLp.single_apply]
      simp only [hw_def, ← hr_def, map_one, one_mul, starRingEnd_apply, star_trivial]
      field_simp
    simp_rw [hQ, hD2]
    rw [RieszPilot.sum_sum_proj_pairing d w hw]
    have h1 : r ^ (-s - 4) * r ^ 2 = r ^ (-s - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hr]; congr 1; ring
    have h2 : r ^ ξ * r ^ (-s - 2) = r ^ (-t) := by
      rw [← Real.rpow_add hr]; congr 1; rw [hξ]; ring
    rw [h1, ← h2]
    field_simp
    rw [hξ]
    ring

/-- **FROZEN 2026-11-23.** Source-facing strict negativity of the Kraichnan–Riesz contraction
on the manuscript range `d−2 < s < d`, `s < t < d`, with `c > 0`. -/
theorem kraichnanRiesz_contraction_neg_DRAFT
    (d : ℕ) (hd : 2 ≤ d) (s t ξ c : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (hst : s < t) (htd : t < (d : ℝ))
    (hξ : ξ = 2 + s - t) (hc : 0 < c)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z ≠ 0) :
    let Q : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      c * ‖z‖ ^ ξ *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j
          - ξ / ((d : ℝ) + ξ - 1) * (z i / ‖z‖) * (z j / ‖z‖))
    let D2 : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-s))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    ∑ i, ∑ j, Q i j * D2 i j < 0 := by
    intro Q D2
    -- `hsd : s < d` is part of the frozen manuscript range; it is implied by `hst` and `htd`
    -- and is therefore not used (an unused-variable lint warning on a frozen binder is expected).
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hden : 0 < (d : ℝ) + ξ - 1 := by rw [hξ]; linarith
    have h : ∑ i, ∑ j, Q i j * D2 i j
        = -(c * s * ((d : ℝ) - 1) * ((d : ℝ) - t) / ((d : ℝ) + ξ - 1)) * ‖z‖ ^ (-t) :=
      kraichnanRiesz_contraction_DRAFT d hd s t ξ c hξ hden.ne' z hz
    rw [h, neg_mul, neg_lt_zero]
    have hs0 : 0 < s := by linarith
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hd1 : 0 < (d : ℝ) - 1 := by linarith
    have hdt : 0 < (d : ℝ) - t := by linarith
    have := Real.rpow_pos_of_pos hr (-t)
    positivity
