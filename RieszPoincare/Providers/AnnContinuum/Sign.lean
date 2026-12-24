module

public import RieszPoincare.Providers.AnnContinuum.Reduction
public import RieszPoincare.Providers.AnnLattice.Far

@[expose] public section

/-!
# `lem:ann#continuum-angular-sign` (manuscript L578–L646)

`continuumAngularSign : ContinuumAngularSignStmt`, the integrated continuum angular sign consumed
by T-S9's `lem:ann#middle-frequency`; hence `ann : AnnStmt` via `ann_of_continuum`.

Route (proof-route deviation, same mathematics as the source): the annular integral is reduced to
zonal integrals in dimension `d + 2` (`Reduction.lean`, the `1 - v²` dimension shift), and the
strict superharmonic mean-value inequality for `|x|^{-p}` in `ℝ^{d+2}` is used in E-15's
quantitative zonal form `zonal_mean_le` (`Upstream/Darboux.lean`: a 2D divergence identity
integrated by the 1D FTC and Fubini, avoiding the divergence theorem on balls).
`measurableSet_freqAnnulus`, `volume_freqAnnulus_pos`, `integral_annIntegrand_le` and
`zonal_swap'` are adapted from E-15's `EuclidLimReg/EuMult.lean`
(sha256 8a7d7c535e316d385cde62e38f097c68badd1344ce3e950195b94e1c4adad9c6).
-/

open Real MeasureTheory Set Function WithLp
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.AnnContinuum

open RieszPoincare.EuclidLimReg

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

/-- **Reduction to zonal bounds** (adapted from E-15's `annularMultiplier_le`).  If for all
`r ∈ [R, 2R]`, `r ≠ |ℓ|`, the `(d+2)`-dimensional zonal mean satisfies
`∫₀^π sin^{d}θ Q^{-p/2} ≤ |ℓ|^{-p} S_d - β`, then the annular integral is at most
`-(2|ℓ|²β/π) |annulus|`. -/
theorem integral_annIntegrand_le (n : ℕ) {p R : ℝ} (hp : 0 < p) (hp2 : p < 2) (hR : 0 < R)
    (ℓ : EuclideanSpace ℝ (Fin (n + 2))) (hℓ : ℓ ≠ 0) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ r, R ≤ r → r ≤ 2 * R → r ≠ ‖ℓ‖ →
      ∫ θ in (0)..π, sin θ ^ (n + 2) * qf ‖ℓ‖ r θ ^ (-p / 2) ≤
        ‖ℓ‖ ^ (-p) * sinInt (n + 2) - β) :
    ∫ k in freqAnnulus R, annIntegrand p ℓ k ≤
      -(2 * ‖ℓ‖ ^ 2 * β / π) * volume.real (freqAnnulus (d := n + 2) R) := by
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
  exact hkey

/-- The zonal mean with centre and radius swapped (`Q` is symmetric in `a`, `r`). -/
lemma zonal_swap' (d : ℕ) (p a r : ℝ) :
    ∫ θ in (0)..π, sin θ ^ d * qf a r θ ^ (-p / 2) =
      ∫ θ in (0)..π, sin θ ^ d * qf r a θ ^ (-p / 2) := by
  simp_rw [qf_symm a r]

/-- **Strict zonal gap.**  The superharmonic mean-value inequality in dimension `n + 4`, in the
zonal form `zonal_mean_le`, gives a uniform positive gap for `r ∈ [R, 2R]`, `r ≠ a`. -/
lemma zonal_gap (n : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∃ β : ℝ, 0 < β ∧ ∀ r, R ≤ r → r ≤ 2 * R → r ≠ a →
      ∫ θ in (0)..π, sin θ ^ (n + 2) * qf a r θ ^ (-p / 2) ≤ a ^ (-p) * sinInt (n + 2) - β := by
  have hpd : p < ((n + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set S := sinInt (n + 2) with hSdef
  have hS : 0 < S := sinInt_pos _
  set w := -p / 2 - 1 with hwdef
  have hw : w ≤ 0 := by simp only [w]; linarith
  set c₂ := p * (((n + 2 : ℕ) : ℝ) - p) * S / (2 * (((n + 2 : ℕ) : ℝ) + 2)) with hc₂def
  have hc₂ : 0 < c₂ := by
    have : 0 < ((n + 2 : ℕ) : ℝ) - p := by linarith
    have : 0 < ((n + 2 : ℕ) : ℝ) + 2 := by positivity
    positivity
  have hz : ∀ {b r : ℝ}, 0 < b → 0 ≤ r → r < b →
      ∫ θ in (0)..π, sin θ ^ (n + 2) * qf b r θ ^ (-p / 2) ≤
        b ^ (-p) * S - c₂ * ((2 * b) ^ 2) ^ w * r ^ 2 := by
    intro b r hb hr0 hrb
    have := zonal_mean_le (d := n + 2) (p := p) hp hpd hb hr0 hrb
    have e : p * (↑(n + 2) - p) * ((2 * b) ^ 2) ^ (-p / 2 - 1) * sinInt (n + 2) /
        (2 * (↑(n + 2) + 2)) * r ^ 2 = c₂ * ((2 * b) ^ 2) ^ w * r ^ 2 := by
      simp only [c₂, w, S]; ring
    linarith
  have hK1 : 0 < ((2 * a) ^ 2) ^ w := Real.rpow_pos_of_pos (by positivity) _
  have hK2 : 0 < ((4 * R) ^ 2) ^ w := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c₂ * min (((2 * a) ^ 2) ^ w * R ^ 2) (((4 * R) ^ 2) ^ w * a ^ 2),
    mul_pos hc₂ (lt_min (by positivity) (by positivity)), fun r hr1 hr2 hra => ?_⟩
  have hr0 : 0 < r := by linarith
  rcases lt_or_gt_of_ne hra with hlt | hgt
  · have hz' := hz ha hr0.le hlt
    have hRr : R ^ 2 ≤ r ^ 2 := by nlinarith
    have : c₂ * min (((2 * a) ^ 2) ^ w * R ^ 2) (((4 * R) ^ 2) ^ w * a ^ 2) ≤
        c₂ * ((2 * a) ^ 2) ^ w * r ^ 2 := by
      calc c₂ * min (((2 * a) ^ 2) ^ w * R ^ 2) (((4 * R) ^ 2) ^ w * a ^ 2)
          ≤ c₂ * (((2 * a) ^ 2) ^ w * R ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hc₂.le
        _ ≤ c₂ * (((2 * a) ^ 2) ^ w * r ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRr hK1.le) hc₂.le
        _ = c₂ * ((2 * a) ^ 2) ^ w * r ^ 2 := by ring
    linarith
  · rw [zonal_swap']
    have hz' := hz hr0 ha.le hgt
    have hmono : ((4 * R) ^ 2) ^ w ≤ ((2 * r) ^ 2) ^ w :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hw
    have : c₂ * min (((2 * a) ^ 2) ^ w * R ^ 2) (((4 * R) ^ 2) ^ w * a ^ 2) ≤
        c₂ * ((2 * r) ^ 2) ^ w * a ^ 2 := by
      calc c₂ * min (((2 * a) ^ 2) ^ w * R ^ 2) (((4 * R) ^ 2) ^ w * a ^ 2)
          ≤ c₂ * (((4 * R) ^ 2) ^ w * a ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hc₂.le
        _ ≤ c₂ * (((2 * r) ^ 2) ^ w * a ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono (sq_nonneg a)) hc₂.le
        _ = c₂ * ((2 * r) ^ 2) ^ w * a ^ 2 := by ring
    have hrp : r ^ (-p) ≤ a ^ (-p) := Real.rpow_le_rpow_of_nonpos ha hgt.le (by linarith)
    have : r ^ (-p) * S ≤ a ^ (-p) * S := mul_le_mul_of_nonneg_right hrp hS.le
    linarith

lemma annE_eq_freqAnnulus (d : ℕ) :
    RieszPoincare.Providers.AnnLattice.annE d = freqAnnulus (d := d) 1 := by
  ext y
  simp [RieszPoincare.Providers.AnnLattice.annE, freqAnnulus]

/-- **`lem:ann#continuum-angular-sign`**, integrated form (`ContinuumAngularSignStmt`): for
`d ≥ 2`, `0 < p < 2`, `a ≠ 0`,
`0 < ∫_{1≤|y|≤2} |P_y a|² (2|a|^{-p} - |a+y|^{-p} - |a-y|^{-p}) dy`. -/
theorem continuumAngularSign : RieszPoincare.Providers.AnnLattice.ContinuumAngularSignStmt := by
  intro d p hd hp hp2 a ha
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hR : (0 : ℝ) < 1 := one_pos
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  obtain ⟨β, hβ, hz⟩ := zonal_gap n hp hp2 hR hna
  have hle := integral_annIntegrand_le n hp hp2 hR a ha β hβ.le hz
  have hvol := volume_freqAnnulus_pos (d := n + 2) hR ha
  have heq : ∫ y in RieszPoincare.Providers.AnnLattice.annE (n + 2),
      ‖RieszPoincare.Providers.TorusPair.projPerp y a‖ ^ 2 *
        (2 * ‖a‖ ^ (-p) - ‖a + y‖ ^ (-p) - ‖a - y‖ ^ (-p)) =
      -∫ k in freqAnnulus 1, annIntegrand p a k := by
    rw [annE_eq_freqAnnulus, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_freqAnnulus 1) fun y _ => ?_
    rw [RieszPoincare.Providers.TorusPair.norm_projPerp_apply_sq, annIntegrand,
      real_inner_comm a y]
    ring
  rw [heq]
  have : 0 < 2 * ‖a‖ ^ 2 * β / π * volume.real (freqAnnulus (d := n + 2) 1) := by positivity
  linarith

/-- The far range of `lem:ann` (the input of `fourierSobolev_of_far`), via T-S9's
`annLatticeFar_of_continuum`. -/
theorem annLatticeFar : RieszPoincare.Providers.Ann.AnnLatticeFarStmt :=
  RieszPoincare.Providers.AnnLattice.annLatticeFar_of_continuum continuumAngularSign

/-- **`lem:ann`** (manuscript L582–L646), via T-S9's `ann_of_continuum`. -/
theorem ann : RieszPoincare.Providers.Ann.AnnStmt :=
  RieszPoincare.Providers.AnnLattice.ann_of_continuum continuumAngularSign

end RieszPoincare.Providers.AnnContinuum
