import RieszPoincare.Providers.EuclidFourier.ShearGauss
import RieszPoincare.Providers.EuclidFourier.Energy

/-!
# Gaussian subordination of the straight-shear kernel and its multiplier

* physical side: `∫₀^∞ τ^{s/2−1} phiT τ k z dτ = Γ(s/2) shearK s k z` with
  `shearK s k z = 2(1−cos⟨k,z⟩)(s(d−1)|z|^{−s−2} − s(s+2)|P_k z|²|z|^{−s−4})`
  (`= −2(1−cos⟨k,z⟩) P_k : D²|z|^{−s}`), and the absolute bound
  `∫₀^∞ τ^{s/2−1}|phiT τ k z| dτ ≤ C |k|² |z|^{−s}`;
* Fourier side: `∫₀^∞ τ^{s/2−1} mT τ k ℓ dτ = shearF s k ℓ`,
  `shearF s k ℓ = c_{d,s}|P_kℓ|²(2|ℓ|^{−p} − |ℓ+k|^{−p} − |ℓ−k|^{−p})`, `p = d − s`, for
  `ℓ ∉ {0, ±k}`, with the absolute bound `shearDom` (second-difference cancellation for
  `|ℓ| ≥ 4|k|`).
-/

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace ENNReal

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- `−2(1 − cos⟨k,z⟩) P_k : D²|z|^{-s}`. -/
noncomputable def shearK (s : ℝ) (k z : OneParticle d) : ℝ :=
  2 * (1 - Real.cos ⟪k, z⟫) * (s * ((d : ℝ) - 1) * ‖z‖ ^ (-s - 2) -
    s * (s + 2) * proj k z * ‖z‖ ^ (-s - 4))

/-- `c_{d,s}|P_kℓ|²(2|ℓ|^{s−d} − |ℓ+k|^{s−d} − |ℓ−k|^{s−d})`. -/
noncomputable def shearF (s : ℝ) (k ℓ : OneParticle d) : ℝ :=
  cRiesz d s * proj k ℓ * (2 * ‖ℓ‖ ^ (s - d) - ‖ℓ + k‖ ^ (s - d) - ‖ℓ - k‖ ^ (s - d))

/-- Physical constant. -/
noncomputable def cPhys (d : ℕ) (s : ℝ) : ℝ :=
  2 * ((d : ℝ) - 1) * Real.Gamma (s / 2 + 1) + 4 * Real.Gamma (s / 2 + 2)

lemma cPhys_nonneg {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) : 0 ≤ cPhys d s := by
  unfold cPhys
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (by linarith : 0 < s / 2 + 1)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < s / 2 + 2)
  have : 0 ≤ (d : ℝ) - 1 := by linarith
  positivity

lemma one_sub_cos_le (x : ℝ) : 2 * (1 - Real.cos x) ≤ x ^ 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := x); linarith

lemma two_one_sub_cos_le (k z : OneParticle d) :
    2 * (1 - Real.cos ⟪k, z⟫) ≤ ‖k‖ ^ 2 * ‖z‖ ^ 2 := by
  refine (one_sub_cos_le _).trans ?_
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm k z) 2

lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]

/-- Integral over `Ioi 0` of `τ^{a−1}e^{−rτ}` after the change `τ^{s/2−1}·τ^j`. -/
lemma integral_tpow_gauss {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (j : ℕ) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (s / 2 - 1) * (τ ^ j * Real.exp (-τ * r)) =
      Real.Gamma (s / 2 + j) * r ^ (-(s / 2 + j)) := by
  rw [← integral_gammaIoi (by positivity) hr]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  have hτ0 : 0 < τ := hτ
  rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hτ0]
  congr 2
  · ring
  · ring

lemma integrableOn_tpow_gauss {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (j : ℕ) :
    IntegrableOn (fun τ : ℝ => τ ^ (s / 2 - 1) * (τ ^ j * Real.exp (-τ * r))) (Ioi 0) := by
  refine (integrableOn_gammaIoi (a := s / 2 + j) (by positivity) hr).congr_fun
    (fun τ hτ => ?_) measurableSet_Ioi
  have hτ0 : 0 < τ := hτ
  simp only
  rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hτ0]
  congr 2
  · ring
  · ring

lemma norm_sq_rpow {z : OneParticle d} (hz : 0 < ‖z‖) (a : ℝ) :
    (‖z‖ ^ 2) ^ (-a) = ‖z‖ ^ (-2 * a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hz.le]; ring_nf

/-- **Physical subordination.** -/
theorem integral_phiT_sub {s : ℝ} (hs : 0 < s) (k z : OneParticle d) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (s / 2 - 1) * phiT τ k z = Real.Gamma (s / 2) * shearK s k z := by
  by_cases hz : z = 0
  · subst hz; simp [phiT, shearK]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hr : 0 < ‖z‖ ^ 2 := by positivity
  set A : ℝ := 2 * (1 - Real.cos ⟪k, z⟫) with hA
  have e : ∀ τ : ℝ, τ ^ (s / 2 - 1) * phiT τ k z =
      A * (2 * ((d : ℝ) - 1)) * (τ ^ (s / 2 - 1) * (τ ^ 1 * Real.exp (-τ * ‖z‖ ^ 2))) -
        A * (4 * proj k z) * (τ ^ (s / 2 - 1) * (τ ^ 2 * Real.exp (-τ * ‖z‖ ^ 2))) := by
    intro τ; simp only [phiT, hA]; ring
  simp_rw [e]
  rw [integral_sub ((integrableOn_tpow_gauss hs hr 1).const_mul _)
      ((integrableOn_tpow_gauss hs hr 2).const_mul _), integral_const_mul, integral_const_mul,
    integral_tpow_gauss hs hr, integral_tpow_gauss hs hr, norm_sq_rpow hz0, norm_sq_rpow hz0]
  have g1 : Real.Gamma (s / 2 + (1 : ℕ)) = s / 2 * Real.Gamma (s / 2) := by
    push_cast; exact Real.Gamma_add_one (by positivity)
  have g2 : Real.Gamma (s / 2 + (2 : ℕ)) = (s / 2 + 1) * (s / 2 * Real.Gamma (s / 2)) := by
    push_cast
    rw [show s / 2 + 2 = (s / 2 + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (by positivity)]
  rw [g1, g2, shearK, ← hA]
  have e1 : -2 * (s / 2 + ((1 : ℕ) : ℝ)) = -s - 2 := by push_cast; ring
  have e2 : -2 * (s / 2 + ((2 : ℕ) : ℝ)) = -s - 4 := by push_cast; ring
  rw [e1, e2]; ring

/-- **Physical absolute bound.** -/
theorem lintegral_abs_phiT_le {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (k z : OneParticle d) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * phiT τ k z| ≤
      ENNReal.ofReal (cPhys d s * ‖k‖ ^ 2 * ‖z‖ ^ (-s)) := by
  by_cases hz : z = 0
  · subst hz; simp [phiT]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hr : 0 < ‖z‖ ^ 2 := by positivity
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set A : ℝ := 2 * (1 - Real.cos ⟪k, z⟫) with hA
  have hA0 : 0 ≤ A := by have := one_sub_cos_nonneg ⟪k, z⟫; rw [hA]; positivity
  set g : ℝ → ℝ := fun τ => A * (2 * ((d : ℝ) - 1)) *
      (τ ^ (s / 2 - 1) * (τ ^ 1 * Real.exp (-τ * ‖z‖ ^ 2))) +
      A * (4 * ‖z‖ ^ 2) * (τ ^ (s / 2 - 1) * (τ ^ 2 * Real.exp (-τ * ‖z‖ ^ 2))) with hg
  have hgi : IntegrableOn g (Ioi 0) :=
    ((integrableOn_tpow_gauss hs hr 1).const_mul _).add
      ((integrableOn_tpow_gauss hs hr 2).const_mul _)
  have hle : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * phiT τ k z| ≤
      ENNReal.ofReal (g τ) := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ
    refine ENNReal.ofReal_le_ofReal ?_
    have hp0 := proj_nonneg k z
    have hp1 := proj_le k z
    have he : 0 < Real.exp (-τ * ‖z‖ ^ 2) := Real.exp_pos _
    have ht : 0 < τ ^ (s / 2 - 1) := Real.rpow_pos_of_pos hτ0 _
    rw [abs_mul, abs_of_pos ht, phiT, ← hA, abs_mul, abs_mul, abs_of_nonneg hA0,
      abs_of_pos he]
    have hb : |2 * τ * ((d : ℝ) - 1) - 4 * τ ^ 2 * proj k z| ≤
        2 * τ * ((d : ℝ) - 1) + 4 * τ ^ 2 * ‖z‖ ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg τ]
    simp only [hg, pow_one]
    calc τ ^ (s / 2 - 1) * (A * |2 * τ * ((d : ℝ) - 1) - 4 * τ ^ 2 * proj k z| *
          Real.exp (-τ * ‖z‖ ^ 2))
        ≤ τ ^ (s / 2 - 1) * (A * (2 * τ * ((d : ℝ) - 1) + 4 * τ ^ 2 * ‖z‖ ^ 2) *
          Real.exp (-τ * ‖z‖ ^ 2)) := by gcongr
      _ = _ := by ring
  calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * phiT τ k z|
      ≤ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (g τ) := setLIntegral_mono' measurableSet_Ioi hle
    _ = ENNReal.ofReal (∫ τ in Ioi (0 : ℝ), g τ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hgi]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        have hτ0 : (0 : ℝ) < τ := hτ
        simp only [hg, Pi.zero_apply]; positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hg, integral_add ((integrableOn_tpow_gauss hs hr 1).const_mul _)
          ((integrableOn_tpow_gauss hs hr 2).const_mul _), integral_const_mul,
          integral_const_mul, integral_tpow_gauss hs hr, integral_tpow_gauss hs hr,
          norm_sq_rpow hz0, norm_sq_rpow hz0]
        have hAk : A ≤ ‖k‖ ^ 2 * ‖z‖ ^ 2 := two_one_sub_cos_le k z
        have e1 : ‖z‖ ^ (-2 * (s / 2 + ((1 : ℕ) : ℝ))) = ‖z‖ ^ (-s) / ‖z‖ ^ 2 := by
          rw [show -2 * (s / 2 + ((1 : ℕ) : ℝ)) = -s - 2 by push_cast; ring,
            Real.rpow_sub hz0, Real.rpow_two]
        have e2 : ‖z‖ ^ (-2 * (s / 2 + ((2 : ℕ) : ℝ))) = ‖z‖ ^ (-s) / ‖z‖ ^ 4 := by
          rw [show -2 * (s / 2 + ((2 : ℕ) : ℝ)) = -s - 4 by push_cast; ring,
            Real.rpow_sub hz0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [e1, e2]
        have hG1 := Real.Gamma_pos_of_pos (by positivity : 0 < s / 2 + ((1 : ℕ) : ℝ))
        have hG2 := Real.Gamma_pos_of_pos (by positivity : 0 < s / 2 + ((2 : ℕ) : ℝ))
        have hzs : 0 < ‖z‖ ^ (-s) := Real.rpow_pos_of_pos hz0 _
        have hz2 : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
        have hz4 : (0 : ℝ) < ‖z‖ ^ 4 := by positivity
        have key : A * (2 * ((d : ℝ) - 1)) * (Real.Gamma (s / 2 + ((1 : ℕ) : ℝ)) *
            (‖z‖ ^ (-s) / ‖z‖ ^ 2)) + A * (4 * ‖z‖ ^ 2) *
            (Real.Gamma (s / 2 + ((2 : ℕ) : ℝ)) * (‖z‖ ^ (-s) / ‖z‖ ^ 4)) =
            A / ‖z‖ ^ 2 * (cPhys d s * ‖z‖ ^ (-s)) := by
          unfold cPhys; push_cast; field_simp
        rw [key]
        have : A / ‖z‖ ^ 2 ≤ ‖k‖ ^ 2 := by rw [div_le_iff₀ hz2]; linarith
        have hc := cPhys_nonneg (d := d) hs hd
        calc A / ‖z‖ ^ 2 * (cPhys d s * ‖z‖ ^ (-s)) ≤ ‖k‖ ^ 2 * (cPhys d s * ‖z‖ ^ (-s)) := by
              gcongr
          _ = _ := by ring

end RieszPoincare.EuclidFourier
