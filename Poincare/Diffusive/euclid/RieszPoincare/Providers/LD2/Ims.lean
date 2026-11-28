import RieszPoincare.Providers.LD2.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

set_option autoImplicit false

/-!
# LD-2b, part 1: localisation (IMS) of a Fourier-weighted energy (E-62)

For an integrable weight `w ≥ 0` with physical kernel `ŵ(z) = ∫ w(ζ) cos⟨z,ζ⟩ dζ`
(`wHat`, bounded by `‖w‖₁` and `→ 0` at infinity by Riemann–Lebesgue, `wHat_small`) and the
partition `χ_L = cos θ_L`, `χ_L' = sin θ_L` (`θ_L = 0` on `|x| ≤ L`, `= π/2` on `|x| ≥ 2L`,
Lipschitz `π/(2L)`):

  `∫ w |(χ_L μ)^|² ≤ (∫ w |μ̂|²) + 2η + ‖w‖₁ (π/(2L))² r²/2`     (`ims_le`)

for every finite `μ` of mass `≤ 1`, whenever `|ŵ| ≤ η` off the ball of radius `r`.  This is the
IMS identity `χχ + χ'χ' = cos(θ(x) − θ(y))` together with `∫ w |(χ'μ)^|² ≥ 0`.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace RieszPoincare.Providers.LD2

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

/-! ### The physical kernel of a weight -/

/-- `ŵ(z) = ∫ w(ζ) cos⟨z, ζ⟩ dζ`. -/
noncomputable def wHat (w : OneParticle d → ℝ) (z : OneParticle d) : ℝ :=
  ∫ ζ, w ζ * Real.cos ⟪z, ζ⟫

lemma abs_wHat_le {w : OneParticle d → ℝ} (hw : Integrable w) (z : OneParticle d) :
    |wHat w z| ≤ ∫ ζ, |w ζ| := by
  unfold wHat
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hw.abs (Eventually.of_forall fun ζ => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma continuous_wHat {w : OneParticle d → ℝ} (hw : Integrable w) : Continuous (wHat w) := by
  unfold wHat
  refine continuous_of_dominated (bound := fun ζ => |w ζ|)
    (fun z => hw.1.mul (by fun_prop : Continuous fun ζ : OneParticle d =>
      Real.cos ⟪z, ζ⟫).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun ζ => ?_) hw.abs (Eventually.of_forall fun ζ => by fun_prop)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **Riemann–Lebesgue** for `ŵ`. -/
lemma wHat_small {w : OneParticle d → ℝ} (hw : Integrable w) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, ∀ z : OneParticle d, r ≤ ‖z‖ → |wHat w z| ≤ η := by
  have hRL := tendsto_integral_exp_inner_smul_cocompact (V := OneParticle d) (E := ℂ)
    (fun v => (w v : ℂ))
  rw [← comap_dist_left_atTop_eq_cocompact (0 : OneParticle d)] at hRL
  have hev := hRL.eventually (Metric.ball_mem_nhds (0 : ℂ) hη)
  rw [eventually_comap, eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  refine ⟨2 * π * max T 0, fun z hz => ?_⟩
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set u : OneParticle d := (2 * π)⁻¹ • z with hu
  have hdu : T ≤ dist (0 : OneParticle d) u := by
    rw [dist_comm, dist_zero_right, hu, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 h2π)]
    rw [le_inv_mul_iff₀ h2π]
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_left T 0) h2π.le) hz
  have h := hT _ hdu u rfl
  rw [dist_zero_right] at h
  have hint : Integrable (fun v : OneParticle d => 𝐞 (-⟪v, u⟫) • (w v : ℂ)) :=
    (Real.fourierIntegral_convergent_iff u).2 hw.ofReal
  have hre : wHat w z = (∫ v, 𝐞 (-⟪v, u⟫) • (w v : ℂ)).re := by
    rw [← RCLike.re_to_complex, ← integral_re hint]
    unfold wHat
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have e1 : 2 * π * -⟪v, u⟫ = -⟪z, v⟫ := by
      rw [hu, inner_smul_right, real_inner_comm]; field_simp
    simp only [Circle.smul_def, Real.fourierChar_apply, e1, RCLike.re_to_complex]
    rw [smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.cos_neg, mul_comm]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans h.le

/-! ### The partition `χ_L² + χ_L'² = 1` -/

/-- `θ_L(x) = (π/2) min(1, max(0, |x|/L − 1))`. -/
noncomputable def thL (L : ℝ) (x : OneParticle d) : ℝ := π / 2 * min 1 (max 0 (‖x‖ / L - 1))

lemma thL_nonneg (L : ℝ) (x : OneParticle d) : 0 ≤ thL L x := by
  unfold thL
  have : 0 ≤ min 1 (max 0 (‖x‖ / L - 1)) := le_min zero_le_one (le_max_left _ _)
  positivity

lemma thL_le (L : ℝ) (x : OneParticle d) : thL L x ≤ π / 2 := by
  unfold thL
  have : min 1 (max 0 (‖x‖ / L - 1)) ≤ 1 := min_le_left _ _
  have := Real.pi_pos
  nlinarith

lemma continuous_thL (L : ℝ) : Continuous (thL (d := d) L) := by unfold thL; fun_prop

lemma thL_eq_zero {L : ℝ} (hL : 0 < L) {x : OneParticle d} (hx : ‖x‖ ≤ L) : thL L x = 0 := by
  unfold thL
  have : ‖x‖ / L - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hL]; exact hx
  rw [max_eq_left this, min_eq_right zero_le_one, mul_zero]

lemma thL_eq_pi {L : ℝ} (hL : 0 < L) {x : OneParticle d} (hx : 2 * L ≤ ‖x‖) :
    thL L x = π / 2 := by
  unfold thL
  have : 1 ≤ ‖x‖ / L - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hL]; linarith
  rw [max_eq_right (by linarith), min_eq_left this, mul_one]

lemma abs_thL_sub_le {L : ℝ} (hL : 0 < L) (x y : OneParticle d) :
    |thL L x - thL L y| ≤ π / (2 * L) * ‖x - y‖ := by
  unfold thL
  have hl : ∀ a b : ℝ, |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    intro a b
    have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 a) 1 (max 0 b)
    have h2 := abs_max_sub_max_le_abs a b 0
    rw [max_comm 0 a, max_comm 0 b] at h1 ⊢
    simp only [sub_self, abs_zero] at h1
    exact h1.trans (max_le (abs_nonneg _) h2)
  have h1 := hl (‖x‖ / L - 1) (‖y‖ / L - 1)
  have h2 : |(‖x‖ / L - 1) - (‖y‖ / L - 1)| ≤ ‖x - y‖ / L := by
    rw [show (‖x‖ / L - 1) - (‖y‖ / L - 1) = (‖x‖ - ‖y‖) / L by ring, abs_div,
      abs_of_pos hL]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hL.le
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
  calc π / 2 * |_| ≤ π / 2 * (‖x - y‖ / L) := by gcongr; exact h1.trans h2
    _ = π / (2 * L) * ‖x - y‖ := by field_simp

/-- `χ_L = cos θ_L`. -/
noncomputable def chiL (L : ℝ) (x : OneParticle d) : ℝ := Real.cos (thL L x)

/-- `χ_L' = sin θ_L`. -/
noncomputable def chiL' (L : ℝ) (x : OneParticle d) : ℝ := Real.sin (thL L x)

lemma chiL_nonneg (L : ℝ) (x : OneParticle d) : 0 ≤ chiL L x :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [thL_nonneg L x, Real.pi_pos], thL_le L x⟩

lemma chiL_le_one (L : ℝ) (x : OneParticle d) : chiL L x ≤ 1 := Real.cos_le_one _

lemma chiL'_nonneg (L : ℝ) (x : OneParticle d) : 0 ≤ chiL' L x :=
  Real.sin_nonneg_of_nonneg_of_le_pi (thL_nonneg L x) (by linarith [thL_le L x, Real.pi_pos])

lemma chiL'_le_one (L : ℝ) (x : OneParticle d) : chiL' L x ≤ 1 := Real.sin_le_one _

lemma continuous_chiL (L : ℝ) : Continuous (chiL (d := d) L) :=
  Real.continuous_cos.comp (continuous_thL L)

lemma continuous_chiL' (L : ℝ) : Continuous (chiL' (d := d) L) :=
  Real.continuous_sin.comp (continuous_thL L)

lemma chiL_eq_one {L : ℝ} (hL : 0 < L) {x : OneParticle d} (hx : ‖x‖ ≤ L) : chiL L x = 1 := by
  rw [chiL, thL_eq_zero hL hx, Real.cos_zero]

lemma hasCompactSupport_chiL {L : ℝ} (hL : 0 < L) : HasCompactSupport (chiL (d := d) L) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : OneParticle d) (2 * L))
    fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [chiL, thL_eq_pi hL hx.le, Real.cos_pi_div_two]

/-! ### Fourier-weighted energies as pair integrals -/

/-- `Q_f(μ, ζ) = (∫ f cos⟨x,ζ⟩ dμ)² + (∫ f sin⟨x,ζ⟩ dμ)²` (`= |(fμ)^(ζ)|²`). -/
noncomputable def Qf (f : OneParticle d → ℝ) (μ : Measure (OneParticle d)) (ζ : OneParticle d) :
    ℝ :=
  (∫ x, f x * Real.cos ⟪x, ζ⟫ ∂μ) ^ 2 + (∫ x, f x * Real.sin ⟪x, ζ⟫ ∂μ) ^ 2

lemma Qf_nonneg (f : OneParticle d → ℝ) (μ : Measure (OneParticle d)) (ζ : OneParticle d) :
    0 ≤ Qf f μ ζ := by unfold Qf; positivity

lemma integrable_mul_trig (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    {f : OneParticle d → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {g : ℝ → ℝ}
    (hg : Continuous g) (hg1 : ∀ u, |g u| ≤ 1) (ζ : OneParticle d) :
    Integrable (fun x => f x * g ⟪x, ζ⟫) μ := by
  refine (integrable_const M).mono' (hf.mul (hg.comp (by fun_prop :
    Continuous fun x : OneParticle d => ⟪x, ζ⟫)).measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |f x| * |g ⟪x, ζ⟫| ≤ M * 1 :=
        mul_le_mul (hM x) (hg1 _) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
    _ = M := mul_one M

lemma Qf_eq_prod (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {f : OneParticle d → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (ζ : OneParticle d) :
    Qf f μ ζ = ∫ p, f p.1 * f p.2 * Real.cos ⟪p.1 - p.2, ζ⟫ ∂(μ.prod μ) := by
  have hc := integrable_mul_trig μ hf hM Real.continuous_cos Real.abs_cos_le_one ζ
  have hs := integrable_mul_trig μ hf hM Real.continuous_sin Real.abs_sin_le_one ζ
  have e : ∀ p : OneParticle d × OneParticle d, f p.1 * f p.2 * Real.cos ⟪p.1 - p.2, ζ⟫ =
      (f p.1 * Real.cos ⟪p.1, ζ⟫) * (f p.2 * Real.cos ⟪p.2, ζ⟫) +
      (f p.1 * Real.sin ⟪p.1, ζ⟫) * (f p.2 * Real.sin ⟪p.2, ζ⟫) := by
    intro p; rw [inner_sub_left, Real.cos_sub]; ring
  simp_rw [e]
  rw [integral_add (hc.mul_prod hc) (hs.mul_prod hs),
    integral_prod_mul (fun x : OneParticle d => f x * Real.cos ⟪x, ζ⟫)
      (fun x => f x * Real.cos ⟪x, ζ⟫),
    integral_prod_mul (fun x : OneParticle d => f x * Real.sin ⟪x, ζ⟫)
      (fun x => f x * Real.sin ⟪x, ζ⟫), Qf]
  ring

/-- `∫ w Q_f(μ, ·) = ∬ f(x) f(y) ŵ(x − y) dμ dμ`. -/
lemma integral_wQf (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {w : OneParticle d → ℝ}
    (hw : Integrable w) {f : OneParticle d → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    ∫ ζ, w ζ * Qf f μ ζ = ∫ p, f p.1 * f p.2 * wHat w (p.1 - p.2) ∂(μ.prod μ) := by
  have hF : Integrable (Function.uncurry fun (p : OneParticle d × OneParticle d)
      (ζ : OneParticle d) => w ζ * (f p.1 * f p.2 * Real.cos ⟪p.1 - p.2, ζ⟫))
      ((μ.prod μ).prod volume) := by
    refine ((integrable_const (M ^ 2)).mul_prod hw.norm).mono' ?_ ?_
    · exact hw.1.comp_snd.mul ((by fun_prop : Measurable fun q : (OneParticle d ×
        OneParticle d) × OneParticle d => f q.1.1 * f q.1.2 *
          Real.cos ⟪q.1.1 - q.1.2, q.2⟫)).aestronglyMeasurable
    · refine Eventually.of_forall fun q => ?_
      show ‖w q.2 * (f q.1.1 * f q.1.2 * Real.cos ⟪q.1.1 - q.1.2, q.2⟫)‖ ≤ M ^ 2 * ‖w q.2‖
      rw [norm_mul, mul_comm (M ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hM q.1.1
      have h2 := hM q.1.2
      have h3 := Real.abs_cos_le_one ⟪q.1.1 - q.1.2, q.2⟫
      have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
      calc |f q.1.1| * |f q.1.2| * |Real.cos ⟪q.1.1 - q.1.2, q.2⟫| ≤ M * M * 1 := by
            gcongr
        _ = M ^ 2 := by ring
  have e1 : ∀ ζ, w ζ * Qf f μ ζ =
      ∫ p, w ζ * (f p.1 * f p.2 * Real.cos ⟪p.1 - p.2, ζ⟫) ∂(μ.prod μ) := by
    intro ζ; rw [Qf_eq_prod μ hf hM ζ, integral_const_mul]
  simp_rw [e1]
  rw [← integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [wHat]
  rw [← integral_const_mul]
  congr 1; funext ζ; ring

/-! ### The IMS bound -/

lemma measurable_chiL (L : ℝ) : Measurable (chiL (d := d) L) := (continuous_chiL L).measurable

/-- Pointwise IMS inequality. -/
lemma ims_pt {w : OneParticle d → ℝ} {L W η r : ℝ} (hL : 0 < L) (hη : 0 ≤ η) (hW0 : 0 ≤ W)
    (hbnd : ∀ z, |wHat w z| ≤ W) (hr : ∀ z : OneParticle d, r ≤ ‖z‖ → |wHat w z| ≤ η)
    (p : OneParticle d × OneParticle d) :
    chiL L p.1 * chiL L p.2 * wHat w (p.1 - p.2) +
        chiL' L p.1 * chiL' L p.2 * wHat w (p.1 - p.2) ≤
      wHat w (p.1 - p.2) + (2 * η + W * (π / (2 * L)) ^ 2 * r ^ 2 / 2) := by
  set c := Real.cos (thL L p.1 - thL L p.2) with hcdef
  set v := wHat w (p.1 - p.2) with hv
  have hc : chiL L p.1 * chiL L p.2 + chiL' L p.1 * chiL' L p.2 = c := by
    rw [hcdef, Real.cos_sub]; rfl
  have hc0 : 0 ≤ 1 - c := by linarith [Real.cos_le_one (thL L p.1 - thL L p.2)]
  have hE0 : 0 ≤ W * (π / (2 * L)) ^ 2 * r ^ 2 / 2 := by positivity
  have hkey : (1 - c) * |v| ≤ 2 * η + W * (π / (2 * L)) ^ 2 * r ^ 2 / 2 := by
    by_cases hz : r ≤ ‖p.1 - p.2‖
    · have hc2 : 1 - c ≤ 2 := by linarith [Real.neg_one_le_cos (thL L p.1 - thL L p.2)]
      have : (1 - c) * |v| ≤ 2 * η := mul_le_mul hc2 (hr _ hz) (abs_nonneg _) zero_le_two
      linarith
    · push Not at hz
      have hu := abs_thL_sub_le hL p.1 p.2
      have hcos := RieszPoincare.EuclidFourier.one_sub_cos_le (thL L p.1 - thL L p.2)
      have hsq : (thL L p.1 - thL L p.2) ^ 2 ≤ (π / (2 * L)) ^ 2 * r ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu.trans
          (mul_le_mul_of_nonneg_left hz.le (by positivity))) 2
      have h1c : 1 - c ≤ (π / (2 * L)) ^ 2 * r ^ 2 / 2 := by rw [hcdef]; linarith
      have : (1 - c) * |v| ≤ ((π / (2 * L)) ^ 2 * r ^ 2 / 2) * W :=
        mul_le_mul h1c (hbnd _) (abs_nonneg _) (by positivity)
      have e2 : ((π / (2 * L)) ^ 2 * r ^ 2 / 2) * W = W * (π / (2 * L)) ^ 2 * r ^ 2 / 2 := by
        ring
      linarith
  have hm := mul_le_mul_of_nonneg_left (neg_abs_le v) hc0
  have e1 : chiL L p.1 * chiL L p.2 * v + chiL' L p.1 * chiL' L p.2 * v = c * v := by
    rw [← hc]; ring
  rw [e1]
  linarith

/-- **IMS localisation bound.** -/
theorem ims_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {w : OneParticle d → ℝ} (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ) {L : ℝ} (hL : 0 < L)
    {η r : ℝ} (hη : 0 ≤ η) (hr : ∀ z : OneParticle d, r ≤ ‖z‖ → |wHat w z| ≤ η) :
    ∫ ζ, w ζ * Qf (chiL L) μ ζ ≤ (∫ ζ, w ζ * Qf (fun _ => 1) μ ζ) +
      (2 * η + (∫ ζ, |w ζ|) * (π / (2 * L)) ^ 2 * r ^ 2 / 2) := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ ζ, |w ζ| := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := hW ▸ integral_nonneg fun ζ => abs_nonneg _
  obtain ⟨e, he⟩ : ∃ e, e = 2 * η + W * (π / (2 * L)) ^ 2 * r ^ 2 / 2 := ⟨_, rfl⟩
  rw [← he]
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hb1 : ∀ x : OneParticle d, |chiL L x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (chiL_nonneg L x)]; exact chiL_le_one L x
  have hb1' : ∀ x : OneParticle d, |chiL' L x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (chiL'_nonneg L x)]; exact chiL'_le_one L x
  have hb0 : ∀ _x : OneParticle d, |(fun _ : OneParticle d => (1 : ℝ)) _x| ≤ 1 := fun _ =>
    (abs_one).le
  have hχ := integral_wQf μ hw (measurable_chiL L) hb1
  have hχ' := integral_wQf μ hw (continuous_chiL' L).measurable hb1'
  have h1 : ∫ ζ, w ζ * Qf (fun _ => 1) μ ζ = ∫ p, wHat w (p.1 - p.2) ∂(μ.prod μ) := by
    refine (integral_wQf μ hw (measurable_const (a := (1 : ℝ))) hb0).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show 1 * 1 * wHat w (p.1 - p.2) = wHat w (p.1 - p.2)
    ring
  have hpos : 0 ≤ ∫ ζ, w ζ * Qf (chiL' L) μ ζ :=
    integral_nonneg fun ζ => mul_nonneg (hw0 ζ) (Qf_nonneg _ _ _)
  have hwc := continuous_wHat hw
  have hbnd : ∀ z, |wHat w z| ≤ W := fun z => hW ▸ abs_wHat_le hw z
  have hint : ∀ {f : OneParticle d → ℝ}, Continuous f → (∀ x, |f x| ≤ 1) →
      Integrable (fun p : OneParticle d × OneParticle d => f p.1 * f p.2 * wHat w (p.1 - p.2))
        (μ.prod μ) := by
    intro f hf hf1
    refine (integrable_const W).mono' (((hf.comp continuous_fst).mul
      (hf.comp continuous_snd)).mul (hwc.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f p.1| * |f p.2| * |wHat w (p.1 - p.2)| ≤ 1 * 1 * W :=
          mul_le_mul (mul_le_mul (hf1 _) (hf1 _) (abs_nonneg _) zero_le_one) (hbnd _)
            (abs_nonneg _) (by norm_num)
      _ = W := by ring
  have I1 := hint (continuous_chiL L) hb1
  have I2 := hint (continuous_chiL' L) hb1'
  have I3 : Integrable (fun p : OneParticle d × OneParticle d => wHat w (p.1 - p.2)) (μ.prod μ) :=
    (integrable_const W).mono' (hwc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hbnd _)
  have hpt : ∀ p : OneParticle d × OneParticle d,
      chiL L p.1 * chiL L p.2 * wHat w (p.1 - p.2) +
        chiL' L p.1 * chiL' L p.2 * wHat w (p.1 - p.2) ≤ wHat w (p.1 - p.2) + e := by
    intro p; rw [he]; exact ims_pt hL hη hW0 hbnd hr p
  have hA : ∫ p, (chiL L p.1 * chiL L p.2 * wHat w (p.1 - p.2) +
        chiL' L p.1 * chiL' L p.2 * wHat w (p.1 - p.2)) ∂(μ.prod μ) =
      ∫ p, chiL L p.1 * chiL L p.2 * wHat w (p.1 - p.2) ∂(μ.prod μ) +
        ∫ p, chiL' L p.1 * chiL' L p.2 * wHat w (p.1 - p.2) ∂(μ.prod μ) := integral_add I1 I2
  have hB : ∫ p, (wHat w (p.1 - p.2) + e) ∂(μ.prod μ) =
      ∫ p, wHat w (p.1 - p.2) ∂(μ.prod μ) + (μ.prod μ).real Set.univ * e := by
    rw [integral_add I3 (integrable_const e), integral_const, smul_eq_mul]
  have hsum : ∫ p, (chiL L p.1 * chiL L p.2 * wHat w (p.1 - p.2) +
        chiL' L p.1 * chiL' L p.2 * wHat w (p.1 - p.2)) ∂(μ.prod μ) ≤
      ∫ p, (wHat w (p.1 - p.2) + e) ∂(μ.prod μ) :=
    integral_mono (I1.add I2) (I3.add (integrable_const e)) hpt
  rw [hA, hB] at hsum
  have hm : (μ.prod μ).real Set.univ ≤ 1 := by
    have h' : (μ.prod μ) Set.univ ≤ 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      calc μ Set.univ * μ Set.univ ≤ 1 * 1 := mul_le_mul' hμ1 hμ1
        _ = 1 := one_mul 1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hme : (μ.prod μ).real Set.univ * e ≤ e := by
    have := mul_le_mul_of_nonneg_right hm he0; linarith
  rw [hχ'] at hpos
  calc ∫ ζ, w ζ * Qf (chiL L) μ ζ
      = ∫ p, chiL L p.1 * chiL L p.2 * wHat w (p.1 - p.2) ∂(μ.prod μ) := hχ
    _ ≤ ∫ p, wHat w (p.1 - p.2) ∂(μ.prod μ) + e := by linarith
    _ = _ := by rw [← h1]

end RieszPoincare.Providers.LD2
