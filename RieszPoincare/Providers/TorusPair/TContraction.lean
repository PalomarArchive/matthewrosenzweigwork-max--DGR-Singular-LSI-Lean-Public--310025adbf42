module

public import RieszPoincare.Providers.TorusPair.LatticeLimit
public import RieszPoincare.Providers.TorusPair.Continuum.KraichnanRieszContraction
public import RieszPoincare.Providers.TorusCrs.PeriodicRieszLocalExpansion

@[expose] public section

/-!
# Pair contraction with general exponent `t` (`sec:pair#t-contraction`, manuscript L528–L535)

For `d ≥ 2`, `d-2 < s < d`, `s < t < d`, `ξ = 2+s-t`, `w_k = |k|^{-d-ξ}` and the periodic Riesz
kernel `g = RieszKernel d s a 0` (lifted, `G = g ∘ torusProj`):
`S_w(z) : D²G(z) ≤ -c|z|^{-t} + C` for every nonzero shortest lift `z` (`|z_j| ≤ 1/2`).
Route: lattice limit `lattice_limit`, closed form `Q_structure`, the frozen pilot identity
`kraichnanRiesz_contraction_DRAFT`, the local expansion `periodicRiesz_localBounds`, and
compactness off zero.
-/

open MeasureTheory Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The Frobenius pairing `S : B = ∑_{i,j} ⟨e_i, S e_j⟩ B(e_i, e_j)` of a linear map with a
bilinear form (in the source, `B = D²g(z)`). -/
noncomputable def hessPair (S : (E d) →L[ℝ] (E d)) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, ⟪EuclideanSpace.single i (1 : ℝ), S (EuclideanSpace.single j 1)⟫ *
    B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma abs_hessPair_le (S : (E d) →L[ℝ] (E d)) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    |hessPair S B| ≤ d ^ 2 * (‖S‖ * ‖B‖) := by
  unfold hessPair
  have h1 : ∀ i j : Fin d, |⟪EuclideanSpace.single i (1 : ℝ), S (EuclideanSpace.single j 1)⟫ *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖S‖ * ‖B‖ := fun i j => by
    rw [abs_mul]
    have hs : |⟪EuclideanSpace.single i (1 : ℝ), S (EuclideanSpace.single j 1)⟫| ≤ ‖S‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      simpa using S.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    have hb : |B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)| ≤ ‖B‖ := by
      rw [← Real.norm_eq_abs]
      refine (B.le_opNorm₂ _ _).trans ?_
      simp
    exact mul_le_mul hs hb (abs_nonneg _) (norm_nonneg _)
  calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, |⟪EuclideanSpace.single i (1 : ℝ),
        S (EuclideanSpace.single j 1)⟫ * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖S‖ * ‖B‖ := sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = d ^ 2 * (‖S‖ * ‖B‖) := by simp; ring

lemma hessPair_add (S : (E d) →L[ℝ] (E d)) (B₁ B₂ : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (c : ℝ) :
    hessPair S (c • B₁ + B₂) = c * hessPair S B₁ + hessPair S B₂ := by
  simp only [hessPair, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- The open region `0 < |y|`, `|y_j| < 3/4`, inside the off-lattice set. -/
def nearCell (d : ℕ) : Set (E d) := {y | 0 < ‖y‖ ∧ ∀ j, |y j| < 3 / 4}

lemma isOpen_nearCell : IsOpen (nearCell d) := by
  have : nearCell d = {y : E d | 0 < ‖y‖} ∩ ⋂ j, {y : E d | |y j| < 3 / 4} := by
    ext y; simp [nearCell]
  rw [this]
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous)) continuous_const)

lemma nearCell_subset : nearCell d ⊆
    {y : E d | ∀ n : Fin d → ℤ, y ≠ WithLp.toLp 2 (fun j => (n j : ℝ))} := by
  rintro y ⟨hy0, hy⟩ n rfl
  apply hy0.ne'
  have : ∀ j, n j = 0 := fun j => by
    have h := hy j
    simp only [PiLp.toLp_apply] at h
    have : |(n j : ℝ)| < 1 := by linarith
    have : |n j| < 1 := by exact_mod_cast this
    have := abs_lt.1 this
    omega
  have : (WithLp.toLp 2 (fun j => (n j : ℝ)) : E d) = 0 := by ext j; simp [this j]
  rw [this, norm_zero]

lemma contDiffOn_kernel_nearCell {s a : ℝ} (hsd : s < (d : ℝ)) :
    ContDiffOn ℝ ∞ (fun y : E d => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y))
      (nearCell d) :=
  (RieszPoincare.Providers.TorusCrs.periodicRiesz_smooth_offLattice d s a hsd).mono nearCell_subset

lemma abs_D2_norm_rpow_le {s : ℝ} (hs : 0 < s) {z : E d} (hz : z ≠ 0) (i j : Fin d) :
    |fderiv ℝ (fderiv ℝ (fun y : E d => ‖y‖ ^ (-s))) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ s * (s + 3) * ‖z‖ ^ (-s - 2) := by
  rw [RieszPilot.fderiv_fderiv_norm_rpow_apply (-s) hz]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzi : |⟪z, EuclideanSpace.single i (1 : ℝ)⟫| ≤ ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (by simp)
  have hzj : |⟪z, EuclideanSpace.single j (1 : ℝ)⟫| ≤ ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (by simp)
  have hij : |⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by simp)
  have e1 : ‖z‖ ^ (-s - 2 - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-s - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring
  have hp : 0 < ‖z‖ ^ (-s - 2) := Real.rpow_pos_of_pos hr _
  have hp4 : 0 < ‖z‖ ^ (-s - 4) := Real.rpow_pos_of_pos hr _
  rw [show -s - 4 = -s - 2 - 2 by ring] at hp4 ⊢
  have t1 : |-s * ‖z‖ ^ (-s - 2) * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫| ≤
      s * ‖z‖ ^ (-s - 2) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos hp]
    exact mul_le_of_le_one_right (mul_pos hs hp).le hij
  have t2 : |-s * (-s - 2) * ‖z‖ ^ (-s - 2 - 2) * ⟪z, EuclideanSpace.single i (1 : ℝ)⟫ *
      ⟪z, EuclideanSpace.single j (1 : ℝ)⟫| ≤ s * (s + 2) * ‖z‖ ^ (-s - 2 - 2) * ‖z‖ * ‖z‖ := by
    rw [abs_mul, abs_mul, abs_mul, show |-s * (-s - 2)| = s * (s + 2) by
      rw [abs_of_pos (by nlinarith)]; ring, abs_of_pos hp4]
    gcongr
  calc _ ≤ |-s * ‖z‖ ^ (-s - 2) * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫| +
        |-s * (-s - 2) * ‖z‖ ^ (-s - 2 - 2) * ⟪z, EuclideanSpace.single i (1 : ℝ)⟫ *
          ⟪z, EuclideanSpace.single j (1 : ℝ)⟫| := abs_add_le _ _
    _ ≤ s * ‖z‖ ^ (-s - 2) + s * (s + 2) * ‖z‖ ^ (-s - 2 - 2) * ‖z‖ * ‖z‖ := add_le_add t1 t2
    _ = s * (s + 3) * ‖z‖ ^ (-s - 2) := by
        rw [mul_assoc (s * (s + 2) * ‖z‖ ^ (-s - 2 - 2)), ← sq, mul_assoc (s * (s + 2)), e1]; ring

/-- Entry form of the continuum covariance: `Q(z)_{ij}` is the pilot's matrix. -/
lemma contQform_single (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) {z : E d} (hz : z ≠ 0)
    (i j : Fin d) :
    contQform d ξ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      qConst d ξ * ‖z‖ ^ ξ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j -
        ξ / ((d : ℝ) + ξ - 1) * (z i / ‖z‖) * (z j / ‖z‖)) := by
  rw [(Q_structure hd hξ0 hξ2).2 z hz]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, Matrix.one_apply,
    PiLp.single_apply, eq_comm]

/-- The continuum pairing `Q(z) : D²|z|^{-s} = -κ|z|^{-t}` with
`κ = c s(d-1)(d-t)/(d+ξ-1) > 0` (the frozen pilot identity, `c = qConst d ξ`). -/
lemma continuum_pairing (hd : 2 ≤ d) {s t : ℝ} (hs : (d : ℝ) - 2 < s) (hst : s < t)
    (htd : t < (d : ℝ)) {z : E d} (hz : z ≠ 0) :
    ∑ i, ∑ j, contQform d (2 + s - t) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
      fderiv ℝ (fderiv ℝ (fun y : E d => ‖y‖ ^ (-s))) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
      -(qConst d (2 + s - t) * s * ((d : ℝ) - 1) * ((d : ℝ) - t) / ((d : ℝ) + (2 + s - t) - 1)) *
        ‖z‖ ^ (-t) := by
  have hξ0 : 0 < 2 + s - t := by linarith
  have hξ2 : 2 + s - t < 2 := by linarith
  simp_rw [contQform_single hd hξ0 hξ2 hz]
  have hden : (d : ℝ) + (2 + s - t) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact kraichnanRiesz_contraction_DRAFT d hd s t (2 + s - t) (qConst d (2 + s - t)) rfl hden z hz

lemma abs_hessPair_le' (S : (E d) →L[ℝ] (E d)) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) {M : ℝ}
    (hB : ∀ i j, |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M) :
    |hessPair S B| ≤ d ^ 2 * (‖S‖ * M) := by
  unfold hessPair
  have h1 : ∀ i j : Fin d, |⟪EuclideanSpace.single i (1 : ℝ), S (EuclideanSpace.single j 1)⟫ *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖S‖ * M := fun i j => by
    rw [abs_mul]
    have hs : |⟪EuclideanSpace.single i (1 : ℝ), S (EuclideanSpace.single j 1)⟫| ≤ ‖S‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      simpa using S.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    exact mul_le_mul hs (hB i j) (abs_nonneg _) (norm_nonneg _)
  calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, |⟪EuclideanSpace.single i (1 : ℝ),
        S (EuclideanSpace.single j 1)⟫ * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖S‖ * M := sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = d ^ 2 * (‖S‖ * M) := by simp; ring

lemma norm_le_sqrt_of_half {z : E d} (hz : ∀ j, |z j| ≤ 1 / 2) : ‖z‖ ≤ √d := by
  have hsq : ‖z‖ ^ 2 ≤ d := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖z j‖ ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := sum_le_sum fun j _ => by
          rw [Real.norm_eq_abs, sq_abs]
          have := hz j
          nlinarith [abs_nonneg (z j), sq_abs (z j)]
      _ = d := by simp
  exact Real.le_sqrt_of_sq_le hsq

/-- **sec:pair#t-contraction.**  For `d ≥ 2`, `d-2 < s < d`, `s < t < d`, `ξ = 2+s-t`,
`w_k = |k|^{-d-ξ}` and the periodic Riesz kernel `g = RieszKernel d s a 0` (`a > 0`), with
`G = g ∘ torusProj`: there are `c > 0`, `C` (depending only on `d, s, a, t`) such that
`S_w(z) : D²G(z) ≤ -c|z|^{-t} + C` for every nonzero `z` with `|z_j| ≤ 1/2` (the shortest lift
of a nonzero torus displacement, `|z| = ρ`).  The partial-sum covariance bound
`‖S^F_w(z)‖ ≤ C|z|^ξ` is `covariance_norm`. -/
theorem t_contraction (hd : 2 ≤ d) {s t a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (hst : s < t) (htd : t < (d : ℝ)) (ha : 0 < a) :
    ∃ c > 0, ∃ C : ℝ, ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      hessPair (covS (rieszWeight d (2 + s - t)) z)
        (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y)))
          z) ≤ -c * ‖z‖ ^ (-t) + C := by
  set ξ := 2 + s - t with hξ
  have hξ0 : 0 < ξ := by linarith
  have hξ2 : ξ < 2 := by linarith
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set G : (E d) → ℝ := fun y => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y) with hGdef
  set N : (E d) → ℝ := fun y => ‖y‖ ^ (-s) with hNdef
  obtain ⟨c₀, hc₀, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs0 hsd ha
  obtain ⟨CS, hCS, hcov⟩ := covariance_norm hd hξ0 hξ2
  have hqc := (Q_structure hd hξ0 hξ2).1
  set κ := qConst d ξ * s * ((d : ℝ) - 1) * ((d : ℝ) - t) / ((d : ℝ) + ξ - 1) with hκ
  have hκ0 : 0 < κ := by
    have h1 : 0 < (d : ℝ) - 1 := by linarith
    have h2 : 0 < (d : ℝ) - t := by linarith
    have h3 : 0 < (d : ℝ) + ξ - 1 := by linarith
    positivity
  set Dd : ℝ := (d : ℝ) ^ 2 * (s * (s + 3))
  have hDd : 0 ≤ Dd := by positivity
  set ε := κ / (2 * (Dd + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨r₀, hr₀, hlim⟩ := lattice_limit hd hξ0 hξ2 ε hε
  set ρ := min r₀ (1 / 2)
  have hρ : 0 < ρ := by positivity
  -- covariance size on the cell
  set Sb := CS * (√d) ^ ξ
  have hSb : ∀ z : E d, (∀ j, |z j| ≤ 1 / 2) → ‖covS (rieszWeight d ξ) z‖ ≤ Sb := fun z hz =>
    ((hcov z).2.2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_le_sqrt_of_half hz) hξ0.le) hCS)
  have hSb0 : 0 ≤ Sb := by positivity
  -- smoothness on the near cell
  have hG := contDiffOn_kernel_nearCell (d := d) (s := s) (a := a) hsd
  have hD2c : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ G) y) (nearCell d) :=
    (hG.fderiv_of_isOpen isOpen_nearCell (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen
      isOpen_nearCell (by norm_num)
  -- compact region `ρ ≤ |z|`
  set Kset := {y : E d | ρ ≤ ‖y‖ ∧ ∀ j, |y j| ≤ 1 / 2}
  have hKsub : Kset ⊆ nearCell d := fun y hy =>
    ⟨lt_of_lt_of_le hρ hy.1, fun j => lt_of_le_of_lt (hy.2 j) (by norm_num)⟩
  have hKc : IsCompact Kset := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : Kset = {y : E d | ρ ≤ ‖y‖} ∩ ⋂ j, {y : E d | |y j| ≤ 1 / 2} := by
        ext y; simp [Kset]
      rw [this]
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_iInter fun j =>
        isClosed_le (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous))
          continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : E d)) (r := √d)).subset fun y hy => ?_
      simpa using norm_le_sqrt_of_half hy.2
  obtain ⟨B₂, hB₂⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => fderiv ℝ (fderiv ℝ G) y) (hD2c.mono hKsub)
  set c := c₀ * κ / 2
  refine ⟨c, by positivity, (d : ℝ) ^ 2 * (Sb * (C₀ + |B₂|)) + c * ρ ^ (-t), ?_⟩
  intro z hz hzc
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set r := ‖z‖
  have hrt : 0 < r ^ (-t) := Real.rpow_pos_of_pos hr _
  have hC1 : 0 ≤ (d : ℝ) ^ 2 * (Sb * (C₀ + |B₂|)) := by positivity
  have hcρ : 0 ≤ c * ρ ^ (-t) := by positivity
  by_cases hzr : ρ ≤ r
  · -- compact region
    have hzK : z ∈ Kset := ⟨hzr, hzc⟩
    have hb := abs_hessPair_le (covS (rieszWeight d ξ) z) (fderiv ℝ (fderiv ℝ G) z)
    have h1 : ‖covS (rieszWeight d ξ) z‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ Sb * (C₀ + |B₂|) :=
      mul_le_mul (hSb z hzc) ((hB₂ z hzK).trans (by linarith [le_abs_self B₂]))
        (norm_nonneg (fderiv ℝ (fderiv ℝ G) z)) hSb0
    have h2 : c * r ^ (-t) ≤ c * ρ ^ (-t) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hzr (by linarith)) (by positivity)
    have h3 := (le_abs_self _).trans hb
    have h4 : (d : ℝ) ^ 2 * (‖covS (rieszWeight d ξ) z‖ * ‖fderiv ℝ (fderiv ℝ G) z‖) ≤
        (d : ℝ) ^ 2 * (Sb * (C₀ + |B₂|)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · -- singular region: local expansion + lattice limit + pilot contraction
    push_neg at hzr
    have hr12 : r < 1 / 2 := lt_of_lt_of_le hzr (min_le_right _ _)
    have hrr₀ : r < r₀ := lt_of_lt_of_le hzr (min_le_left _ _)
    have hzN : z ∈ nearCell d := ⟨hr, fun j => by
      have := PiLp.norm_apply_le z j
      rw [Real.norm_eq_abs] at this
      linarith⟩
    have hGz : ContDiffAt ℝ ∞ G z := hG.contDiffAt (isOpen_nearCell.mem_nhds hzN)
    have hNz : ∀ y : E d, y ≠ 0 → ContDiffAt ℝ ∞ N y := fun y hy =>
      (contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)
    set R' : (E d) → ℝ := fun y => G y - c₀ * N y with hR'
    have hR'z : ContDiffAt ℝ ∞ R' z := hGz.sub ((hNz z hz).const_smul c₀)
    -- decomposition of the Hessian
    have hfd : fderiv ℝ G =ᶠ[𝓝 z] fun y => c₀ • fderiv ℝ N y + fderiv ℝ R' y := by
      filter_upwards [isOpen_nearCell.mem_nhds hzN] with y hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp hy.1
      have hGy : DifferentiableAt ℝ G y :=
        (hG.contDiffAt (isOpen_nearCell.mem_nhds hy)).differentiableAt (by simp)
      have hNy : DifferentiableAt ℝ N y := (hNz y hy0).differentiableAt (by simp)
      have hR'y : DifferentiableAt ℝ R' y := hGy.sub (hNy.const_mul c₀)
      have : G = fun y => c₀ * N y + R' y := funext fun y => by simp only [hR']; ring
      rw [this]
      exact ((hNy.hasFDerivAt.const_mul c₀).add hR'y.hasFDerivAt).fderiv
    have hD2 : fderiv ℝ (fderiv ℝ G) z =
        c₀ • fderiv ℝ (fderiv ℝ N) z + fderiv ℝ (fderiv ℝ R') z := by
      rw [hfd.fderiv_eq]
      have hN1 : DifferentiableAt ℝ (fderiv ℝ N) z :=
        ((hNz z hz).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
      have hR1 : DifferentiableAt ℝ (fderiv ℝ R') z :=
        (hR'z.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
      exact ((hN1.hasFDerivAt.const_smul c₀).add hR1.hasFDerivAt).fderiv
    rw [hD2, hessPair_add]
    -- remainder term
    have hrem : |hessPair (covS (rieszWeight d ξ) z) (fderiv ℝ (fderiv ℝ R') z)| ≤
        (d : ℝ) ^ 2 * (Sb * C₀) := by
      refine (abs_hessPair_le' _ _ fun i j => ?_).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hSb z hzc) hC₀) (by positivity))
      have hK3 := (hloc z hr hr12).2.2
      have e2 := iteratedFDeriv_two_apply (𝕜 := ℝ) R' z ![EuclideanSpace.single i 1,
        EuclideanSpace.single j 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e2
      rw [← e2, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ 2 R' z).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.norm_single, norm_one, mul_one]
      exact hK3
    -- main term
    set e : E d := r⁻¹ • z
    have he1 : ‖e‖ = 1 := by
      show ‖r⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    have hre : r • e = z := by simp only [e, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hQhom := (Q_integral_formula hd hξ0 hξ2).2.1 z hz
    have hentry : ∀ i j : Fin d,
        |⟪EuclideanSpace.single i (1 : ℝ), covS (rieszWeight d ξ) z (EuclideanSpace.single j 1)⟫ -
          contQform d ξ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ r ^ ξ * ε := by
      intro i j
      have h := hlim r hr hrr₀ e (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) he1
        (by simp) (by simp)
      rw [hre] at h
      rw [hQhom]
      have hrξ : 0 < r ^ ξ := Real.rpow_pos_of_pos hr _
      have : ⟪EuclideanSpace.single i (1 : ℝ), covS (rieszWeight d ξ) z (EuclideanSpace.single j 1)⟫
          - r ^ ξ * contQform d ξ e (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          r ^ ξ * (r ^ (-ξ) * ⟪EuclideanSpace.single i (1 : ℝ),
            covS (rieszWeight d ξ) z (EuclideanSpace.single j 1)⟫ -
            contQform d ξ e (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        rw [mul_sub, ← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [this, abs_mul, abs_of_pos hrξ]
      exact mul_le_mul_of_nonneg_left h hrξ.le
    have hcont := continuum_pairing hd hs hst htd hz
    have hmain : hessPair (covS (rieszWeight d ξ) z) (fderiv ℝ (fderiv ℝ N) z) ≤
        -(κ / 2) * r ^ (-t) := by
      have hsplit : hessPair (covS (rieszWeight d ξ) z) (fderiv ℝ (fderiv ℝ N) z) =
          ∑ i, ∑ j, contQform d ξ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            fderiv ℝ (fderiv ℝ N) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, ∑ j, (⟪EuclideanSpace.single i (1 : ℝ),
              covS (rieszWeight d ξ) z (EuclideanSpace.single j 1)⟫ -
            contQform d ξ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
            fderiv ℝ (fderiv ℝ N) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        simp only [hessPair, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      have herr : |∑ i, ∑ j, (⟪EuclideanSpace.single i (1 : ℝ),
              covS (rieszWeight d ξ) z (EuclideanSpace.single j 1)⟫ -
            contQform d ξ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
            fderiv ℝ (fderiv ℝ N) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
          (κ / 2) * r ^ (-t) := by
        have hterm : ∀ i j : Fin d, |(⟪EuclideanSpace.single i (1 : ℝ),
              covS (rieszWeight d ξ) z (EuclideanSpace.single j 1)⟫ -
            contQform d ξ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
            fderiv ℝ (fderiv ℝ N) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
            r ^ ξ * ε * (s * (s + 3) * r ^ (-s - 2)) := fun i j => by
          rw [abs_mul]
          exact mul_le_mul (hentry i j) (abs_D2_norm_rpow_le hs0 hz i j) (abs_nonneg _)
            (by positivity)
        have hpow : r ^ ξ * r ^ (-s - 2) = r ^ (-t) := by
          rw [← Real.rpow_add hr]; congr 1; simp only [hξ]; ring
        calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, r ^ ξ * ε * (s * (s + 3) * r ^ (-s - 2)) :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
                (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hterm i j))
          _ = Dd * ε * r ^ (-t) := by
              simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Dd]
              rw [← hpow]; ring
          _ ≤ (κ / 2) * r ^ (-t) := by
              refine mul_le_mul_of_nonneg_right ?_ hrt.le
              simp only [ε]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      rw [hsplit, hcont]
      have := (le_abs_self _).trans herr
      have hκeq : qConst d ξ * s * ((d : ℝ) - 1) * ((d : ℝ) - t) / ((d : ℝ) + ξ - 1) = κ := rfl
      rw [hκeq]
      linarith
    have h1 := (le_abs_self _).trans hrem
    have h2 : c₀ * hessPair (covS (rieszWeight d ξ) z) (fderiv ℝ (fderiv ℝ N) z) ≤
        c₀ * (-(κ / 2) * r ^ (-t)) := mul_le_mul_of_nonneg_left hmain hc₀.le
    have h3 : (d : ℝ) ^ 2 * (Sb * C₀) ≤ (d : ℝ) ^ 2 * (Sb * (C₀ + |B₂|)) := by
      gcongr; linarith [abs_nonneg B₂]
    have h4 : c₀ * (-(κ / 2) * r ^ (-t)) = -c * r ^ (-t) := by simp only [c]; ring
    linarith

end RieszPoincare.Providers.TorusPair
