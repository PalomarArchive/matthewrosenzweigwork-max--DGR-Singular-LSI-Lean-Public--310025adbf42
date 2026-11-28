import RieszPoincare.Providers.EuclidFourier.Pair

/-!
# Gaussian Fourier representation of the straight-shear pair kernel (fixed frequency)

For `k ≠ 0` write `proj k ℓ = |ℓ|² − ⟨k,ℓ⟩²/|k|² = |P_k ℓ|²`.  For `τ > 0`, the Gaussian
straight-shear kernel

  `phiT τ k z = 2(1 − cos⟨k,z⟩)(2τ(d−1) − 4τ² |P_k z|²) e^{−τ|z|²}`
  (`= −2(1 − cos⟨k,z⟩) P_k : D² e^{−τ|z|²}`)

has the integrable Fourier multiplier

  `mT τ k ℓ = (4πτ)^{−d/2} |P_k ℓ|² (2γ(ℓ) − γ(ℓ+k) − γ(ℓ−k))`, `γ(ξ) = e^{−|ξ|²/(4τ)}`

(`phiT_eq_integral`): `phiT τ k z = ∫ mT τ k ℓ cos⟨z,ℓ⟩ dℓ`.
-/

open MeasureTheory Real Filter
open scoped RealInnerProductSpace

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- `|P_k ℓ|² = |ℓ|² − ⟨k,ℓ⟩²/|k|²`. -/
noncomputable def proj (k ℓ : OneParticle d) : ℝ := ‖ℓ‖ ^ 2 - ⟪k, ℓ⟫ ^ 2 / ‖k‖ ^ 2

lemma proj_nonneg (k ℓ : OneParticle d) : 0 ≤ proj k ℓ := by
  unfold proj
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk2 : 0 < ‖k‖ ^ 2 := by positivity
    have h := abs_real_inner_le_norm k ℓ
    have h2 : ⟪k, ℓ⟫ ^ 2 ≤ ‖k‖ ^ 2 * ‖ℓ‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sub_nonneg, div_le_iff₀ hk2]; linarith

lemma proj_le (k ℓ : OneParticle d) : proj k ℓ ≤ ‖ℓ‖ ^ 2 := by
  unfold proj
  have : 0 ≤ ⟪k, ℓ⟫ ^ 2 / ‖k‖ ^ 2 := by positivity
  linarith

lemma proj_sub (k ξ : OneParticle d) (hk : k ≠ 0) : proj k (ξ - k) = proj k ξ := by
  unfold proj
  have hk2 : ‖k‖ ^ 2 ≠ 0 := by positivity
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm ξ k]
  field_simp
  ring

lemma proj_add (k ξ : OneParticle d) (hk : k ≠ 0) : proj k (ξ + k) = proj k ξ := by
  have := proj_sub k (ξ + k) hk
  rw [add_sub_cancel_right] at this
  exact this.symm

lemma continuous_proj (k : OneParticle d) : Continuous (proj k) := by
  unfold proj; fun_prop

/-- `⟨v,ℓ⟩² e^{-b|ℓ|²} cos⟨z,ℓ⟩` is integrable. -/
lemma integrable_inner_sq_gauss_cos {b : ℝ} (hb : 0 < b) (v z : OneParticle d) :
    Integrable (fun ℓ : OneParticle d => ⟪v, ℓ⟫ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫) := by
  refine ((integrable_sq_mul_gauss (d := d) hb).const_mul (‖v‖ ^ 2)).mono'
    (by fun_prop : Continuous fun ℓ : OneParticle d =>
      ⟪v, ℓ⟫ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫).aestronglyMeasurable
    (Eventually.of_forall fun ℓ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.exp_pos _).le]
  have h1 : ⟪v, ℓ⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖ℓ‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v ℓ) 2
  have h2 := Real.abs_cos_le_one ⟪z, ℓ⟫
  have h3 : 0 ≤ Real.exp (-b * ‖ℓ‖ ^ 2) := (Real.exp_pos _).le
  calc ⟪v, ℓ⟫ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * |Real.cos ⟪z, ℓ⟫|
      ≤ ‖v‖ ^ 2 * ‖ℓ‖ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * 1 := by gcongr
    _ = ‖v‖ ^ 2 * (‖ℓ‖ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2)) := by ring

/-- `proj k ℓ · e^{-b|ℓ|²} · cos⟨z, ℓ⟩` is integrable. -/
lemma integrable_proj_gauss_cos {b : ℝ} (hb : 0 < b) (k z : OneParticle d) :
    Integrable (fun ℓ : OneParticle d => proj k ℓ * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫) := by
  refine (integrable_sq_mul_gauss (d := d) hb).mono'
    (((continuous_proj k).mul (by fun_prop : Continuous fun ℓ : OneParticle d =>
      Real.exp (-b * ‖ℓ‖ ^ 2))).mul (by fun_prop : Continuous fun ℓ : OneParticle d =>
        Real.cos ⟪z, ℓ⟫)).aestronglyMeasurable
    (Eventually.of_forall fun ℓ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (proj_nonneg _ _),
    abs_of_nonneg (Real.exp_pos _).le]
  have h2 := Real.abs_cos_le_one ⟪z, ℓ⟫
  have h3 : 0 ≤ Real.exp (-b * ‖ℓ‖ ^ 2) := (Real.exp_pos _).le
  calc proj k ℓ * Real.exp (-b * ‖ℓ‖ ^ 2) * |Real.cos ⟪z, ℓ⟫|
      ≤ ‖ℓ‖ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * 1 := by
        gcongr
        · exact proj_le k ℓ
    _ = _ := by ring

lemma sum_inner_single_sq (z : OneParticle d) :
    ∑ j : Fin d, ⟪z, EuclideanSpace.single j (1 : ℝ)⟫ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_single_right]; simp

lemma sum_single_inner_sq (z : OneParticle d) :
    ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), z⟫ ^ 2 = ‖z‖ ^ 2 := by
  rw [← sum_inner_single_sq z]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]

/-- **`|P_k ℓ|²`-weighted Gaussian Fourier transform.** -/
theorem integral_proj_gauss_cos {b : ℝ} (hb : 0 < b) {k : OneParticle d} (hk : k ≠ 0)
    (z : OneParticle d) :
    ∫ ℓ, proj k ℓ * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ =
      (π / b) ^ ((d : ℝ) / 2) * (((d : ℝ) - 1) / (2 * b) - proj k z / (4 * b ^ 2)) *
        Real.exp (-‖z‖ ^ 2 / (4 * b)) := by
  set u : OneParticle d := ‖k‖⁻¹ • k with hu
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0]
  have hprojv : ∀ ℓ : OneParticle d, proj k ℓ =
      ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), ℓ⟫ ^ 2 - ⟪u, ℓ⟫ ^ 2 := by
    intro ℓ
    have h1 : ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), ℓ⟫ ^ 2 = ‖ℓ‖ ^ 2 := by
      rw [← sum_inner_single_sq ℓ]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
    rw [h1, proj, hu, inner_smul_left]
    simp only [conj_trivial]
    field_simp
  have hsplit : ∀ ℓ : OneParticle d,
      proj k ℓ * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ =
      ∑ j : Fin d, (⟪EuclideanSpace.single j (1 : ℝ), ℓ⟫ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) *
        Real.cos ⟪z, ℓ⟫) - ⟪u, ℓ⟫ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ := by
    intro ℓ; rw [hprojv, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [hsplit]
  rw [integral_sub (integrable_finsetSum _ fun j _ => integrable_inner_sq_gauss_cos hb _ z)
      (integrable_inner_sq_gauss_cos hb u z),
    integral_finsetSum _ fun j _ => integrable_inner_sq_gauss_cos hb _ z]
  simp_rw [integral_gauss_sq_cos hb]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_sub]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hn : ∀ j : Fin d, ‖(EuclideanSpace.single j (1 : ℝ) : OneParticle d)‖ ^ 2 = 1 := by
    intro j; simp
  simp_rw [hn]
  rw [sum_inner_single_sq, hu1, hu, inner_smul_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold proj
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  rw [real_inner_comm z k]
  ring

/-- Gaussian `γ_τ(ξ) = e^{-|ξ|²/(4τ)}` (written as in `gauss_energy`). -/
noncomputable def gam (τ : ℝ) (ξ : OneParticle d) : ℝ := Real.exp (-(1 / (4 * τ)) * ‖ξ‖ ^ 2)

/-- The Fourier multiplier of the Gaussian straight-shear kernel. -/
noncomputable def mT (τ : ℝ) (k ℓ : OneParticle d) : ℝ :=
  (4 * π * τ) ^ (-((d : ℝ) / 2)) * proj k ℓ * (2 * gam τ ℓ - gam τ (ℓ + k) - gam τ (ℓ - k))

/-- The Gaussian straight-shear kernel `−2(1−cos⟨k,z⟩) P_k : D² e^{−τ|z|²}`. -/
noncomputable def phiT (τ : ℝ) (k z : OneParticle d) : ℝ :=
  2 * (1 - Real.cos ⟪k, z⟫) * (2 * τ * ((d : ℝ) - 1) - 4 * τ ^ 2 * proj k z) *
    Real.exp (-τ * ‖z‖ ^ 2)

lemma integrable_mT {τ : ℝ} (hτ : 0 < τ) {k : OneParticle d} (hk : k ≠ 0) (z : OneParticle d) :
    Integrable (fun ℓ => mT τ k ℓ * Real.cos ⟪z, ℓ⟫) := by
  have hb : 0 < 1 / (4 * τ) := by positivity
  have h0 := integrable_proj_gauss_cos (d := d) hb k z
  -- shifted pieces
  have hp : Integrable (fun ℓ : OneParticle d =>
      proj k ℓ * gam τ (ℓ + k) * Real.cos ⟪z, ℓ⟫) := by
    have := (integrable_proj_gauss_cos (d := d) hb k z).comp_sub_right k
    -- uses translation of the bound; argue via domination
    refine ((integrable_sq_mul_gauss (d := d) hb).comp_add_right k).mono'
      (((continuous_proj k).mul (by unfold gam; fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun ℓ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (proj_nonneg _ _), gam,
      abs_of_nonneg (Real.exp_pos _).le]
    have h2 := Real.abs_cos_le_one ⟪z, ℓ⟫
    have hpr : proj k ℓ ≤ ‖ℓ + k‖ ^ 2 := by rw [← proj_add k ℓ hk]; exact proj_le _ _
    calc proj k ℓ * Real.exp (-(1 / (4 * τ)) * ‖ℓ + k‖ ^ 2) * |Real.cos ⟪z, ℓ⟫|
        ≤ ‖ℓ + k‖ ^ 2 * Real.exp (-(1 / (4 * τ)) * ‖ℓ + k‖ ^ 2) * 1 := by gcongr
      _ = _ := by ring
  have hm : Integrable (fun ℓ : OneParticle d =>
      proj k ℓ * gam τ (ℓ - k) * Real.cos ⟪z, ℓ⟫) := by
    refine ((integrable_sq_mul_gauss (d := d) hb).comp_sub_right k).mono'
      (((continuous_proj k).mul (by unfold gam; fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun ℓ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (proj_nonneg _ _), gam,
      abs_of_nonneg (Real.exp_pos _).le]
    have h2 := Real.abs_cos_le_one ⟪z, ℓ⟫
    have hpr : proj k ℓ ≤ ‖ℓ - k‖ ^ 2 := by rw [← proj_sub k ℓ hk]; exact proj_le _ _
    calc proj k ℓ * Real.exp (-(1 / (4 * τ)) * ‖ℓ - k‖ ^ 2) * |Real.cos ⟪z, ℓ⟫|
        ≤ ‖ℓ - k‖ ^ 2 * Real.exp (-(1 / (4 * τ)) * ‖ℓ - k‖ ^ 2) * 1 := by gcongr
      _ = _ := by ring
  have hsum := ((h0.const_mul 2).sub hp).sub hm
  refine (hsum.const_mul ((4 * π * τ) ^ (-((d : ℝ) / 2)))).congr
    (Eventually.of_forall fun ℓ => ?_)
  simp only [mT, gam, Pi.sub_apply]; ring

/-- **Fourier representation of the Gaussian straight-shear kernel.** -/
theorem phiT_eq_integral {τ : ℝ} (hτ : 0 < τ) {k : OneParticle d} (hk : k ≠ 0)
    (z : OneParticle d) :
    phiT τ k z = ∫ ℓ, mT τ k ℓ * Real.cos ⟪z, ℓ⟫ := by
  have hb : 0 < 1 / (4 * τ) := by positivity
  set Q : ℝ := ∫ ℓ, proj k ℓ * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ with hQ
  have hQv : Q = (4 * π * τ) ^ ((d : ℝ) / 2) * (2 * τ * ((d : ℝ) - 1) - 4 * τ ^ 2 * proj k z) *
      Real.exp (-τ * ‖z‖ ^ 2) := by
    rw [hQ, integral_proj_gauss_cos hb hk z]
    have e1 : π / (1 / (4 * τ)) = 4 * π * τ := by field_simp
    have e2 : -‖z‖ ^ 2 / (4 * (1 / (4 * τ))) = -τ * ‖z‖ ^ 2 := by field_simp
    rw [e1, e2]
    congr 2
    field_simp
    ring
  -- the shifted Gaussians
  have hshift : ∫ ℓ, proj k ℓ * (gam τ (ℓ + k) + gam τ (ℓ - k)) * Real.cos ⟪z, ℓ⟫ =
      2 * Real.cos ⟪k, z⟫ * Q := by
    have h1 : ∫ ℓ, proj k ℓ * gam τ (ℓ + k) * Real.cos ⟪z, ℓ⟫ =
        ∫ ξ, proj k ξ * gam τ ξ * Real.cos (⟪z, ξ⟫ - ⟪z, k⟫) := by
      rw [← integral_sub_right_eq_self (fun ℓ => proj k ℓ * gam τ (ℓ + k) * Real.cos ⟪z, ℓ⟫) k]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [sub_add_cancel, proj_sub k ξ hk, inner_sub_right]
    have h2 : ∫ ℓ, proj k ℓ * gam τ (ℓ - k) * Real.cos ⟪z, ℓ⟫ =
        ∫ ξ, proj k ξ * gam τ ξ * Real.cos (⟪z, ξ⟫ + ⟪z, k⟫) := by
      rw [← integral_add_right_eq_self (fun ℓ => proj k ℓ * gam τ (ℓ - k) * Real.cos ⟪z, ℓ⟫) k]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [add_sub_cancel_right, proj_add k ξ hk, inner_add_right]
    have hint := integrable_mT hτ hk z
    have hip : Integrable (fun ξ : OneParticle d =>
        proj k ξ * gam τ ξ * Real.cos (⟪z, ξ⟫ - ⟪z, k⟫)) := by
      refine (integrable_sq_mul_gauss (d := d) hb).mono'
        (((continuous_proj k).mul (by unfold gam; fun_prop)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ℓ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (proj_nonneg _ _), gam,
        abs_of_nonneg (Real.exp_pos _).le]
      have h2 := Real.abs_cos_le_one (⟪z, ℓ⟫ - ⟪z, k⟫)
      calc proj k ℓ * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) * |Real.cos (⟪z, ℓ⟫ - ⟪z, k⟫)|
          ≤ ‖ℓ‖ ^ 2 * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) * 1 := by
            gcongr; exact proj_le k ℓ
        _ = _ := by ring
    have hiq : Integrable (fun ξ : OneParticle d =>
        proj k ξ * gam τ ξ * Real.cos (⟪z, ξ⟫ + ⟪z, k⟫)) := by
      refine (integrable_sq_mul_gauss (d := d) hb).mono'
        (((continuous_proj k).mul (by unfold gam; fun_prop)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ℓ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (proj_nonneg _ _), gam,
        abs_of_nonneg (Real.exp_pos _).le]
      have h2 := Real.abs_cos_le_one (⟪z, ℓ⟫ + ⟪z, k⟫)
      calc proj k ℓ * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) * |Real.cos (⟪z, ℓ⟫ + ⟪z, k⟫)|
          ≤ ‖ℓ‖ ^ 2 * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) * 1 := by
            gcongr; exact proj_le k ℓ
        _ = _ := by ring
    have hpk : Integrable (fun ℓ : OneParticle d => proj k ℓ * gam τ (ℓ + k) * Real.cos ⟪z, ℓ⟫) := by
      have := hip.comp_add_right k
      refine this.congr (Eventually.of_forall fun ℓ => ?_)
      simp only [proj_add k ℓ hk, inner_add_right, add_sub_cancel_right]
    have hmk : Integrable (fun ℓ : OneParticle d => proj k ℓ * gam τ (ℓ - k) * Real.cos ⟪z, ℓ⟫) := by
      have := hiq.comp_sub_right k
      refine this.congr (Eventually.of_forall fun ℓ => ?_)
      simp only [proj_sub k ℓ hk, inner_sub_right, sub_add_cancel]
    have e : (fun ℓ => proj k ℓ * (gam τ (ℓ + k) + gam τ (ℓ - k)) * Real.cos ⟪z, ℓ⟫) =
        fun ℓ => proj k ℓ * gam τ (ℓ + k) * Real.cos ⟪z, ℓ⟫ +
          proj k ℓ * gam τ (ℓ - k) * Real.cos ⟪z, ℓ⟫ := by funext ℓ; ring
    rw [e, integral_add hpk hmk, h1, h2, ← integral_add hip hiq]
    have e2 : ∀ ξ : OneParticle d, proj k ξ * gam τ ξ * Real.cos (⟪z, ξ⟫ - ⟪z, k⟫) +
        proj k ξ * gam τ ξ * Real.cos (⟪z, ξ⟫ + ⟪z, k⟫) =
        2 * Real.cos ⟪k, z⟫ * (proj k ξ * Real.exp (-(1 / (4 * τ)) * ‖ξ‖ ^ 2) *
          Real.cos ⟪z, ξ⟫) := by
      intro ξ; rw [Real.cos_sub, Real.cos_add, real_inner_comm k z, gam]; ring
    simp_rw [e2]
    rw [integral_const_mul]
  have hmain : ∫ ℓ, mT τ k ℓ * Real.cos ⟪z, ℓ⟫ = (4 * π * τ) ^ (-((d : ℝ) / 2)) *
      (2 * Q - ∫ ℓ, proj k ℓ * (gam τ (ℓ + k) + gam τ (ℓ - k)) * Real.cos ⟪z, ℓ⟫) := by
    have hi0 := integrable_proj_gauss_cos (d := d) hb k z
    have hi1 : Integrable (fun ℓ : OneParticle d =>
        proj k ℓ * (gam τ (ℓ + k) + gam τ (ℓ - k)) * Real.cos ⟪z, ℓ⟫) := by
      have := ((integrable_mT hτ hk z).const_mul (-(4 * π * τ) ^ ((d : ℝ) / 2))).add
        (hi0.const_mul 2)
      refine this.congr (Eventually.of_forall fun ℓ => ?_)
      simp only [mT, gam, Pi.add_apply]
      have hc : (4 * π * τ) ^ ((d : ℝ) / 2) * (4 * π * τ) ^ (-((d : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add (by positivity)]; simp
      linear_combination (-(proj k ℓ * Real.cos ⟪z, ℓ⟫) *
        (2 * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) - Real.exp (-(1 / (4 * τ)) * ‖ℓ + k‖ ^ 2) -
          Real.exp (-(1 / (4 * τ)) * ‖ℓ - k‖ ^ 2))) * hc
    rw [hQ, ← integral_const_mul, ← integral_sub (hi0.const_mul 2) hi1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ℓ => ?_)
    simp only [mT, gam]; ring
  rw [hmain, hshift, hQv, phiT]
  have hc : (4 * π * τ) ^ (-((d : ℝ) / 2)) * (4 * π * τ) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; simp
  linear_combination (-(2 * (1 - Real.cos ⟪k, z⟫) * (2 * τ * ((d : ℝ) - 1) -
    4 * τ ^ 2 * proj k z) * Real.exp (-τ * ‖z‖ ^ 2))) * hc

end RieszPoincare.EuclidFourier
