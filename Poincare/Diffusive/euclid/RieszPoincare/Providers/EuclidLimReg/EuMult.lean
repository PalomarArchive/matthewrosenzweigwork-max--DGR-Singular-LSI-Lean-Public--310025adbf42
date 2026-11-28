import RieszPoincare.Providers.EuclidLimReg.Annulus

/-!
# `eq:eumult` (source L2612–L2654)

`euMult : EuMultStmt`:  `-annularMultiplier d s R ℓ ≥ c min(|ℓ|², R²) |ℓ|^{-p}`.

Route (deviation from the source's compactness argument, same mathematics): after the zonal
reduction (`Annulus.lean`), the superharmonic mean-value inequality in dimension `d + 2` is used
in the *quantitative* form `zonal_mean_le` (`Darboux.lean`), which gives an explicit bound in the
middle and large ranges at once; the small range `|ℓ| ≤ R/3` uses only `|ℓ ± k| ≥ 3|ℓ|`-type
monotonicity (here: the mean-value bound at centre `r` and `r^{-p} ≤ (3|ℓ|)^{-p}`).
-/

open Real MeasureTheory Set Function WithLp
open scoped RealInnerProductSpace

namespace RieszPoincare.EuclidLimReg

open RieszPoincare.EuclidMacroCore

lemma measurableSet_freqAnnulus {d : ℕ} (R : ℝ) : MeasurableSet (freqAnnulus (d := d) R) := by
  show MeasurableSet ({k : EuclideanSpace ℝ (Fin d) | R ≤ ‖k‖} ∩ {k | ‖k‖ ≤ 2 * R})
  exact (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

lemma volume_freqAnnulus_pos {d : ℕ} {R : ℝ} (hR : 0 < R) {ℓ : EuclideanSpace ℝ (Fin d)}
    (hℓ : ℓ ≠ 0) : 0 < volume.real (freqAnnulus (d := d) R) := by
  have hl : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set c₀ : EuclideanSpace ℝ (Fin d) := ((3 * R / 2) / ‖ℓ‖) • ℓ
  have hc : ‖c₀‖ = 3 * R / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have hsub : Metric.ball c₀ (R / 2) ⊆ freqAnnulus R := by
    intro k hk
    rw [Metric.mem_ball, dist_eq_norm] at hk
    have h1 := norm_sub_norm_le c₀ k
    have h2 := norm_le_insert' k c₀
    rw [norm_sub_rev] at h1
    exact ⟨by linarith, by linarith⟩
  have hfin : volume (freqAnnulus (d := d) R) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := 2 * R)).ne (measure_mono (fun k hk => ?_))
    simpa [Metric.mem_closedBall] using hk.2
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume c₀
    (by linarith)) (measure_mono hsub))) hfin

/-- **Reduction of `eq:eumult` to zonal bounds.**  If for all `r ∈ [R, 2R]`, `r ≠ |ℓ|`, the
`(d+2)`-dimensional zonal mean satisfies `∫₀^π sin^{d}θ Q^{-p/2} ≤ |ℓ|^{-p} S_d - β`, then
`annularMultiplier d s R ℓ ≤ -2|ℓ|²β/π`. -/
theorem annularMultiplier_le (n : ℕ) (s R : ℝ) (hp : 0 < ((n + 2 : ℕ) : ℝ) - s)
    (hp2 : ((n + 2 : ℕ) : ℝ) - s < 2) (hR : 0 < R) (ℓ : EuclideanSpace ℝ (Fin (n + 2)))
    (hℓ : ℓ ≠ 0) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ r, R ≤ r → r ≤ 2 * R → r ≠ ‖ℓ‖ →
      ∫ θ in (0)..π, sin θ ^ (n + 2) * qf ‖ℓ‖ r θ ^ (-(((n + 2 : ℕ) : ℝ) - s) / 2) ≤
        ‖ℓ‖ ^ (-(((n + 2 : ℕ) : ℝ) - s)) * sinInt (n + 2) - β) :
    annularMultiplier (n + 2) s R ℓ ≤ -(2 * ‖ℓ‖ ^ 2 * β / π) := by
  set p := ((n + 2 : ℕ) : ℝ) - s with hpdef
  set a := ‖ℓ‖ with hadef
  have ha : 0 < a := norm_pos_iff.2 hℓ
  obtain ⟨U, hU⟩ := exists_rotation ℓ
  have hAm := measurableSet_freqAnnulus (d := n + 2) R
  have hT : ∫ k in freqAnnulus R, annIntegrand p ℓ k =
      ∫ q : ℝ × EuclideanSpace ℝ (Fin (n + 1)), fT p a R (q.1, ‖q.2‖) := by
    rw [← integral_indicator hAm, integral_rotation U]
    congr 1; funext q; exact indicator_annIntegrand_eq hR hU q.1 q.2
  have h1 : volume.real (freqAnnulus (d := n + 2) R) =
      ∫ q : ℝ × EuclideanSpace ℝ (Fin (n + 1)), fOne R (q.1, ‖q.2‖) := by
    have e : ∫ k in freqAnnulus (d := n + 2) R, (1 : ℝ) = volume.real (freqAnnulus (d := n + 2) R) := by
      simp
    rw [← e, ← integral_indicator hAm, integral_rotation U]
    congr 1; funext q; exact indicator_one_eq hR q.1 q.2
  obtain ⟨hTp, hTi⟩ := cyl_polar n hR (measurable_fT p a R) (fT_bdd hp hp2 ha hR) (fT_supp p a R)
  obtain ⟨h1p, h1i⟩ := cyl_polar n hR (measurable_fOne R) (fOne_bdd R) (fOne_supp R)
  set κ := 2 * a ^ 2 * β / π with hκdef
  have hκS : κ * sinInt n ≤ 2 * a ^ 2 * β := by
    rw [hκdef, div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    exact mul_le_mul_of_nonneg_left (sinInt_le_pi n) (by positivity)
  have hpt : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      (∫ θ in Ioo (-π) π, polarInt n (fT p a R) r θ) ≤
        -κ * ∫ θ in Ioo (-π) π, polarInt n (fOne R) r θ := by
    have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ a := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with r hr hra
    have hr : 0 < r := hr
    rw [polar_eval n (fOne R) hr (fun θ => (if R ≤ r ∧ r ≤ 2 * R then r ^ (n + 1) else 0) *
      sin θ ^ n) (by intro θ _; rw [fOne_polar hR hr]; split_ifs <;> ring),
      intervalIntegral.integral_const_mul]
    by_cases hann : R ≤ r ∧ r ≤ 2 * R
    · have hQ : ∀ θ, 0 < qf a r θ := fun θ =>
        lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _)
          (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hra.symm)))) (qf_ge θ ha.le hr.le)
      have hc1 : Continuous fun θ => sin θ ^ (n + 2) * qf a r θ ^ (-p / 2) :=
        continuous_iff_continuousAt.2 fun θ => by
          have := (hQ θ).ne'
          fun_prop (disch := exact Or.inl this)
      have hc2 : Continuous fun θ => sin θ ^ (n + 2) * qf a r (π - θ) ^ (-p / 2) :=
        continuous_iff_continuousAt.2 fun θ => by
          have := (hQ (π - θ)).ne'
          fun_prop (disch := exact Or.inl this)
      have hc3 : Continuous fun θ => 2 * a ^ (-p) * sin θ ^ (n + 2) := by fun_prop
      rw [polar_eval n (fT p a R) hr (fun θ => r ^ (n + 1) * a ^ 2 *
        (sin θ ^ (n + 2) * qf a r θ ^ (-p / 2) + sin θ ^ (n + 2) * qf a r (π - θ) ^ (-p / 2) -
          2 * a ^ (-p) * sin θ ^ (n + 2)))
        (by intro θ _; rw [fT_polar hR hr, if_pos hann]; ring)]
      have hneg : ∫ θ in (0)..π, sin θ ^ (n + 2) * qf a r (π - θ) ^ (-p / 2) =
          ∫ θ in (0)..π, sin θ ^ (n + 2) * qf a r θ ^ (-p / 2) := by
        have := intervalIntegral.integral_comp_sub_left
          (fun θ => sin θ ^ (n + 2) * qf a r θ ^ (-p / 2)) π (a := 0) (b := π)
        simp only [sub_self, sub_zero, sin_pi_sub] at this
        exact this
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((show Continuous (fun θ => sin θ ^ (n + 2) *
          qf a r θ ^ (-p / 2) + sin θ ^ (n + 2) * qf a r (π - θ) ^ (-p / 2)) from
          hc1.add hc2).intervalIntegrable _ _)
          (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        hneg, intervalIntegral.integral_const_mul, if_pos hann]
      have hF := hβ r hann.1 hann.2 hra
      have hrn : 0 < r ^ (n + 1) := pow_pos hr _
      have hS : sinInt (n + 2) = ∫ θ in (0)..π, sin θ ^ (n + 2) := rfl
      rw [← hS]
      have key : r ^ (n + 1) * a ^ 2 *
          ((∫ θ in (0)..π, sin θ ^ (n + 2) * qf a r θ ^ (-p / 2)) +
            (∫ θ in (0)..π, sin θ ^ (n + 2) * qf a r θ ^ (-p / 2)) -
            2 * a ^ (-p) * sinInt (n + 2)) ≤ r ^ (n + 1) * (-(2 * a ^ 2 * β)) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hrn.le
        nlinarith [sq_nonneg a]
      have key2 : r ^ (n + 1) * (-(2 * a ^ 2 * β)) ≤ -κ * (r ^ (n + 1) * sinInt n) := by
        nlinarith [mul_le_mul_of_nonneg_left hκS hrn.le]
      exact key.trans key2
    · rw [polar_eval n (fT p a R) hr (fun _ => 0)
        (by intro θ _; rw [fT_polar hR hr, if_neg hann]; ring), if_neg hann]
      simp
  have hmono := integral_mono_ae hTi (h1i.const_mul (-κ)) hpt
  have hkey : ∫ k in freqAnnulus R, annIntegrand p ℓ k ≤
      -κ * volume.real (freqAnnulus (d := n + 2) R) := by
    rw [hT, hTp, h1, h1p]
    calc cylConst n * ∫ r in Ioi 0, ∫ θ in Ioo (-π) π, polarInt n (fT p a R) r θ
        ≤ cylConst n * ∫ r in Ioi 0, -κ * ∫ θ in Ioo (-π) π, polarInt n (fOne R) r θ :=
          mul_le_mul_of_nonneg_left hmono (cylConst_nonneg n)
      _ = -κ * (cylConst n * ∫ r in Ioi 0, ∫ θ in Ioo (-π) π, polarInt n (fOne R) r θ) := by
          rw [integral_const_mul]; ring
  have hvol := volume_freqAnnulus_pos (d := n + 2) hR hℓ
  calc annularMultiplier (n + 2) s R ℓ
      = (volume.real (freqAnnulus (d := n + 2) R))⁻¹ *
          ∫ k in freqAnnulus R, annIntegrand p ℓ k := rfl
    _ ≤ (volume.real (freqAnnulus (d := n + 2) R))⁻¹ *
          (-κ * volume.real (freqAnnulus (d := n + 2) R)) :=
        mul_le_mul_of_nonneg_left hkey (inv_nonneg.2 hvol.le)
    _ = -κ := by field_simp

/-- The zonal mean with centre and radius swapped (`Q` is symmetric in `a`, `r`). -/
lemma zonal_swap (d : ℕ) (p a r : ℝ) :
    ∫ θ in (0)..π, sin θ ^ d * qf a r θ ^ (-p / 2) =
      ∫ θ in (0)..π, sin θ ^ d * qf r a θ ^ (-p / 2) := by
  simp_rw [qf_symm a r]

/-- `a² ((c a)²)^{-p/2-1} = (c²)^{-p/2-1} a^{-p}`. -/
lemma sq_mul_rpow_eq {a c p : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a ^ 2 * ((c * a) ^ 2) ^ (-p / 2 - 1) = (c ^ 2) ^ (-p / 2 - 1) * a ^ (-p) := by
  rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast a 2,
    ← Real.rpow_mul ha.le]
  have : a ^ ((2 : ℕ) : ℝ) = a ^ (2 : ℝ) := by norm_num
  rw [this, mul_left_comm, ← Real.rpow_add ha]
  congr 2; ring

/-- **`eq:eumult`** (source L2612–L2654). -/
theorem euMult : EuMultStmt := by
  intro d s hd hs1 hs2
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  set D : ℝ := ((n + 2 : ℕ) : ℝ) with hD
  set p := D - s with hpdef
  have hp : 0 < p := by simp only [hpdef]; linarith
  have hp2 : p < 2 := by simp only [hpdef]; linarith
  have hD2 : (2 : ℝ) ≤ D := by simp only [hD]; push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hpd : p < D := by linarith
  set S := sinInt (n + 2)
  have hS : 0 < S := sinInt_pos _
  set w := -p / 2 - 1
  have hw : w ≤ 0 := by simp only [w]; linarith
  set c₂ := p * (D - p) * S / (2 * (D + 2))
  have hc₂ : 0 < c₂ := by
    have : 0 < D - p := by linarith
    have : 0 < D + 2 := by linarith
    positivity
  have h3 : (3 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set cA := 2 * (1 - (3 : ℝ) ^ (-p)) * S / π
  set cB := 2 * c₂ * ((12 : ℝ) ^ 2) ^ w / (9 * π)
  have hcA : 0 < cA := by
    have : 0 < 1 - (3 : ℝ) ^ (-p) := by linarith
    positivity
  have hcB : 0 < cB := by
    have : 0 < ((12 : ℝ) ^ 2) ^ w := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨min cA cB, lt_min hcA hcB, fun R hR ℓ hℓ => ?_⟩
  set a := ‖ℓ‖ with hadef
  have ha : 0 < a := norm_pos_iff.2 hℓ
  have hap : 0 < a ^ (-p) := Real.rpow_pos_of_pos ha _
  -- zonal bound at `0 < r < a`, written with the constant `c₂`
  have hz : ∀ {b r : ℝ}, 0 < b → 0 ≤ r → r < b →
      ∫ θ in (0)..π, sin θ ^ (n + 2) * qf b r θ ^ (-p / 2) ≤
        b ^ (-p) * S - c₂ * ((2 * b) ^ 2) ^ w * r ^ 2 := by
    intro b r hb hr0 hrb
    have := zonal_mean_le (d := n + 2) (p := p) hp hpd hb hr0 hrb
    have e : p * (↑(n + 2) - p) * ((2 * b) ^ 2) ^ (-p / 2 - 1) * sinInt (n + 2) / (2 * (↑(n + 2) + 2))
        * r ^ 2 = c₂ * ((2 * b) ^ 2) ^ w * r ^ 2 := by
      simp only [c₂, w, hD, S]; ring
    linarith
  have hmain : ∀ β : ℝ, 0 ≤ β → (∀ r, R ≤ r → r ≤ 2 * R → r ≠ a →
      ∫ θ in (0)..π, sin θ ^ (n + 2) * qf a r θ ^ (-p / 2) ≤ a ^ (-p) * S - β) →
      2 * a ^ 2 * β / π ≤ -annularMultiplier (n + 2) s R ℓ := by
    intro β hβ0 hβ
    have := annularMultiplier_le n s R hp hp2 hR ℓ hℓ β hβ0 hβ
    linarith
  by_cases hsmall : a ≤ R / 3
  · -- small range: `r ≥ 3a`
    set β := (1 - (3 : ℝ) ^ (-p)) * a ^ (-p) * S
    have hβ0 : 0 ≤ β := by have : 0 < 1 - (3 : ℝ) ^ (-p) := by linarith
                           positivity
    have h := hmain β hβ0 (fun r hr1 hr2 hra => by
      have hr3 : 3 * a ≤ r := by linarith
      have har : a < r := by linarith
      rw [zonal_swap]
      have hr0 : 0 < r := by linarith
      have hz' := hz (b := r) (r := a) hr0 ha.le har
      have hpos : 0 ≤ c₂ * ((2 * r) ^ 2) ^ w * a ^ 2 := by
        have : 0 < ((2 * r) ^ 2) ^ w := Real.rpow_pos_of_pos (by positivity) _
        positivity
      have hr_le : r ^ (-p) ≤ (3 * a) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hr3 (by linarith)
      rw [Real.mul_rpow (by norm_num) ha.le] at hr_le
      have : r ^ (-p) * S ≤ 3 ^ (-p) * a ^ (-p) * S := mul_le_mul_of_nonneg_right hr_le hS.le
      simp only [β]; nlinarith)
    have hmin : min (a ^ 2) (R ^ 2) ≤ a ^ 2 := min_le_left _ _
    calc min cA cB * min (a ^ 2) (R ^ 2) * a ^ (-p) ≤ cA * a ^ 2 * a ^ (-p) := by
          apply mul_le_mul_of_nonneg_right _ hap.le
          exact mul_le_mul (min_le_left _ _) hmin (by positivity) hcA.le
      _ = 2 * a ^ 2 * β / π := by simp only [cA, β]; ring
      _ ≤ _ := h
  · -- middle and large ranges: `a > R/3`
    push Not at hsmall
    set β := c₂ * ((12 * a) ^ 2) ^ w * R ^ 2 / 9
    have hK : 0 < ((12 * a) ^ 2) ^ w := Real.rpow_pos_of_pos (by positivity) _
    have hβ0 : 0 ≤ β := by positivity
    have h := hmain β hβ0 (fun r hr1 hr2 hra => by
      have hr0 : 0 < r := by linarith
      rcases lt_or_gt_of_ne hra with hlt | hgt
      · have hz' := hz (b := a) (r := r) ha hr0.le hlt
        have hmono : ((12 * a) ^ 2) ^ w ≤ ((2 * a) ^ 2) ^ w :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hw
        have hRr : R ^ 2 / 9 ≤ r ^ 2 := by nlinarith
        have : c₂ * ((12 * a) ^ 2) ^ w * (R ^ 2 / 9) ≤ c₂ * ((2 * a) ^ 2) ^ w * r ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmono hc₂.le) hRr (by positivity)
            (by have : 0 < ((2 * a) ^ 2) ^ w := Real.rpow_pos_of_pos (by positivity) _
                positivity)
        simp only [β]; linarith
      · rw [zonal_swap]
        have hz' := hz (b := r) (r := a) hr0 ha.le hgt
        have hmono : ((12 * a) ^ 2) ^ w ≤ ((2 * r) ^ 2) ^ w :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hw
        have hRa : R ^ 2 / 9 ≤ a ^ 2 := by nlinarith
        have : c₂ * ((12 * a) ^ 2) ^ w * (R ^ 2 / 9) ≤ c₂ * ((2 * r) ^ 2) ^ w * a ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmono hc₂.le) hRa (by positivity)
            (by have : 0 < ((2 * r) ^ 2) ^ w := Real.rpow_pos_of_pos (by positivity) _
                positivity)
        have hrp : r ^ (-p) ≤ a ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos ha hgt.le (by linarith)
        have : r ^ (-p) * S ≤ a ^ (-p) * S := mul_le_mul_of_nonneg_right hrp hS.le
        simp only [β]; linarith)
    have hmin : min (a ^ 2) (R ^ 2) ≤ R ^ 2 := min_le_right _ _
    have hid : a ^ 2 * ((12 * a) ^ 2) ^ w = ((12 : ℝ) ^ 2) ^ w * a ^ (-p) :=
      sq_mul_rpow_eq ha (by norm_num)
    calc min cA cB * min (a ^ 2) (R ^ 2) * a ^ (-p) ≤ cB * R ^ 2 * a ^ (-p) := by
          apply mul_le_mul_of_nonneg_right _ hap.le
          exact mul_le_mul (min_le_right _ _) hmin (by positivity) hcB.le
      _ = 2 * a ^ 2 * β / π := by
          simp only [cB, β]
          rw [show 2 * a ^ 2 * (c₂ * ((12 * a) ^ 2) ^ w * R ^ 2 / 9) / π =
            2 * c₂ * (a ^ 2 * ((12 * a) ^ 2) ^ w) * R ^ 2 / (9 * π) by ring, hid]
          ring
      _ ≤ _ := h

end RieszPoincare.EuclidLimReg
