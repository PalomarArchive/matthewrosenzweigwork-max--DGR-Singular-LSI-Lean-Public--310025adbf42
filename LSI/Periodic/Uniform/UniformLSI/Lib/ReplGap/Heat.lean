module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Coercivity
public import UniformLSI.Lib.CondPI.Bridge

/-!
# Replacement dynamics: uniformity under heat convolution

For `G ≥ 0` even, integrable, with nonnegative Fourier coefficients, the heat-smoothed kernels
`G_ε = p_ε * G` are again even with nonnegative Fourier coefficients (`(p_ε * G)^ = p̂_ε Ĝ`,
`p̂_ε > 0`), and Jensen for the probability density `p_ε(z - ·)` gives `r_{G_ε}(t) ≤ r_G(t)`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ComplexOrder

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.Kernel

variable {d : ℕ}

/-- `(k ∗ F)^ = k̂ F̂` for a measurable kernel with `k(z - v) F(v)` integrable. -/
theorem mFourierCoeff_conv {k F : Torus d → ℝ} (hI : Integrable
      (fun p : Torus d × Torus d => k (p.1 - p.2) * F p.2) ((torusHaar d).prod (torusHaar d)))
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z => ((∫ v, k (z - v) * F v ∂torusHaar d : ℝ) : ℂ)) n =
      UnitAddTorus.mFourierCoeff (fun x => (k x : ℂ)) n *
        UnitAddTorus.mFourierCoeff (fun x => (F x : ℂ)) n := by
  set e := UnitAddTorus.mFourier (-n) with he
  have hI' : Integrable (fun p : Torus d × Torus d => e p.1 * ((k (p.1 - p.2) * F p.2 : ℝ) : ℂ))
      ((torusHaar d).prod (torusHaar d)) :=
    hI.ofReal.bdd_mul (e.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => norm_mFourier_le _ _)
  have inner : ∀ v, ∫ z, e z * ((k (z - v) * F v : ℝ) : ℂ) ∂torusHaar d =
      (e v * (F v : ℂ)) * ∫ w, e w * (k w : ℂ) ∂torusHaar d := by
    intro v
    rw [← integral_add_right_eq_self (fun z => e z * ((k (z - v) * F v : ℝ) : ℂ)) v,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [he, mFourier_add_apply, add_sub_cancel_right]
    push_cast
    ring
  show ∫ z, e z • ((∫ v, k (z - v) * F v ∂torusHaar d : ℝ) : ℂ) ∂torusHaar d =
    (∫ x, e x • (k x : ℂ) ∂torusHaar d) * ∫ x, e x • (F x : ℂ) ∂torusHaar d
  simp only [smul_eq_mul]
  have step : ∀ z, e z * ((∫ v, k (z - v) * F v ∂torusHaar d : ℝ) : ℂ) =
      ∫ v, e z * ((k (z - v) * F v : ℝ) : ℂ) ∂torusHaar d := fun z => by
    rw [integral_const_mul, integral_complex_ofReal]
  simp_rw [step]
  rw [integral_integral_swap (f := fun z v => e z * ((k (z - v) * F v : ℝ) : ℂ)) hI']
  simp_rw [inner]
  rw [integral_mul_const, mul_comm]

theorem mFourierCoeff_hk_nonneg {τ : ℝ} (hτ : 0 < τ) (n : Fin d → ℤ) :
    0 ≤ UnitAddTorus.mFourierCoeff (fun x => (hk d τ x : ℂ)) n := by
  have h := integral_hk_mul_mFourier (d := d) hτ (-n)
  have e : UnitAddTorus.mFourierCoeff (fun x => (hk d τ x : ℂ)) n =
      ∫ v, (hk d τ v : ℂ) * UnitAddTorus.mFourier (-n) v ∂torusHaar d := by
    show ∫ v, UnitAddTorus.mFourier (-n) v • (hk d τ v : ℂ) ∂torusHaar d = _
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul]
    ring
  rw [e, h]
  exact Complex.zero_le_real.2 (Real.exp_pos _).le

section Heat

variable {G : Torus d → ℝ}

theorem heatSmooth_even' (hGe : ∀ x, G (-x) = G x) (ε : ℝ≥0) (x : Torus d) :
    heatSmooth G ε (-x) = heatSmooth G ε x := by
  by_cases hε : 0 < (ε : ℝ)
  · have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
    have : (torusHaar d).Regular := inferInstance
    have : (torusHaar d).IsNegInvariant := inferInstance
    rw [heatSmooth_of_pos G hε]
    show ∫ w, hk d ε (-x - w) * G w ∂torusHaar d = ∫ w, hk d ε (x - w) * G w ∂torusHaar d
    rw [← integral_neg_eq_self (fun w => hk d ε (x - w) * G w) (torusHaar d)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [hGe, sub_neg_eq_add, ← hk_neg_apply (x + w), neg_add, sub_eq_add_neg]
  · rw [heatSmooth_of_not_pos G hε]; exact hGe x

theorem fourierNonneg_heatSmooth' (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G) (ε : ℝ≥0) :
    FourierNonneg (heatSmooth G ε) := by
  by_cases hε : 0 < (ε : ℝ)
  · rw [heatSmooth_of_pos G hε]
    intro n
    show 0 ≤ UnitAddTorus.mFourierCoeff
      (fun z => ((∫ w, hk d ε (z - w) * G w ∂torusHaar d : ℝ) : ℂ)) n
    rw [mFourierCoeff_conv (integrable_hkG hGm hG0 hGi hε) n]
    exact mul_nonneg (mFourierCoeff_hk_nonneg hε n) (hGF n)
  · rw [heatSmooth_of_not_pos G hε]; exact hGF

theorem rfun_eq {g : Torus d → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) {t : ℝ} (ht : 0 ≤ t) :
    rfun g t = t * (∫ x, g x ∂torusHaar d) - 1 + ∫ x, Real.exp (-(t * g x)) ∂torusHaar d := by
  have i1 : Integrable (fun x => t * g x - 1) (torusHaar d) :=
    (hgi.const_mul t).sub (integrable_const 1)
  have i2 : Integrable (fun x => Real.exp (-(t * g x))) (torusHaar d) :=
    (bm_expNeg hgm hg0 ht).integrable
  have i3 : Integrable (fun x => t * g x) (torusHaar d) := hgi.const_mul t
  unfold rfun
  rw [integral_add i1 i2, integral_sub i3 (integrable_const 1), integral_const_mul]
  simp

/-- Jensen with the probability density `p_ε`: `r_{G_ε}(t) ≤ r_G(t)`. -/
theorem rfun_heatSmooth_le' (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) (ε : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    rfun (heatSmooth G ε) t ≤ rfun G t := by
  by_cases hε : 0 < (ε : ℝ)
  swap
  · rw [heatSmooth_of_not_pos G hε]
  have hGεm := measurable_heatSmooth hGm ε
  have hGε0 := heatSmooth_nonneg hG0 ε
  have hGεi := integrable_heatSmooth hGm hG0 hGi ε
  rw [rfun_eq hGεm hGε0 hGεi ht, rfun_eq hGm hG0 hGi ht, integral_heatSmooth hGm hG0 hGi ε]
  obtain ⟨C, hC0, hC⟩ := exists_bound_hk (d := d) hε
  have hE := bm_expNeg hGm hG0 ht
  -- the bounded measurable function `(z, w) ↦ p_ε(z - w) e^{-t G(w)}`
  have hK : BM (fun p : Torus d × Torus d => hk d ε (p.1 - p.2) * Real.exp (-(t * G p.2))) :=
    ⟨((continuous_hk hε).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hE.1.comp measurable_snd), C * 1, fun p => by
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (hC _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (hG0 _))))
          (Real.exp_pos _).le hC0⟩
  -- pointwise Jensen
  have hpt : ∀ z, Real.exp (-(t * heatSmooth G ε z)) ≤
      ∫ w, hk d ε (z - w) * Real.exp (-(t * G w)) ∂torusHaar d := by
    intro z
    set a := t * heatSmooth G ε z with ha
    have hzi : Integrable (fun w => hk d ε (z - w)) (torusHaar d) := integrable_hk_sub hε z
    have hzG : Integrable (fun w => hk d ε (z - w) * G w) (torusHaar d) :=
      hGi.bdd_mul ((continuous_hk hε).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC _)
    have hzE : Integrable (fun w => hk d ε (z - w) * Real.exp (-(t * G w))) (torusHaar d) :=
      (hK.comp (φ := fun w => (z, w)) (measurable_const.prodMk measurable_id)).integrable
    have e : (fun w => hk d ε (z - w) * (Real.exp (-a) - Real.exp (-a) * (t * G w - a))) =
        fun w => (Real.exp (-a) * (1 + a)) * hk d ε (z - w) -
          (Real.exp (-a) * t) * (hk d ε (z - w) * G w) := funext fun w => by ring
    have hmin : Integrable
        (fun w => hk d ε (z - w) * (Real.exp (-a) - Real.exp (-a) * (t * G w - a)))
        (torusHaar d) := by
      rw [e]; exact (hzi.const_mul _).sub (hzG.const_mul _)
    have hlin : ∫ w, hk d ε (z - w) * (Real.exp (-a) - Real.exp (-a) * (t * G w - a))
        ∂torusHaar d = Real.exp (-a) := by
      rw [e, integral_sub (hzi.const_mul _) (hzG.const_mul _), integral_const_mul,
        integral_const_mul, integral_hk_sub hε z]
      have hGε : ∫ w, hk d ε (z - w) * G w ∂torusHaar d = heatSmooth G ε z := by
        rw [heatSmooth_of_pos G hε]
      rw [hGε, ha]
      ring
    rw [← hlin]
    refine integral_mono hmin hzE fun w => ?_
    dsimp only
    have htan := Real.add_one_le_exp (-(t * G w) - -a)
    have hexp : Real.exp (-(t * G w)) = Real.exp (-a) * Real.exp (-(t * G w) - -a) := by
      rw [← Real.exp_add]; ring_nf
    have hp := (hk_pos hε (z - w)).le
    have h2 : Real.exp (-a) - Real.exp (-a) * (t * G w - a) ≤ Real.exp (-(t * G w)) := by
      rw [hexp]
      have := mul_le_mul_of_nonneg_left htan (Real.exp_pos (-a)).le
      nlinarith
    exact mul_le_mul_of_nonneg_left h2 hp
  have hint : ∫ z, ∫ w, hk d ε (z - w) * Real.exp (-(t * G w)) ∂torusHaar d ∂torusHaar d =
      ∫ w, Real.exp (-(t * G w)) ∂torusHaar d := by
    rw [integral_integral_swap (f := fun z w => hk d ε (z - w) * Real.exp (-(t * G w)))
      hK.integrable]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [integral_mul_const, integral_sub_right_eq_self (fun z => hk d ε z) w, integral_hk hε,
      one_mul]
  have hmono : ∫ z, Real.exp (-(t * heatSmooth G ε z)) ∂torusHaar d ≤
      ∫ w, Real.exp (-(t * G w)) ∂torusHaar d := by
    rw [← hint]
    exact integral_mono (bm_expNeg hGεm hGε0 ht).integrable hK.integral_right.integrable hpt
  linarith

end Heat

/-! ### Public statements -/

section Public

theorem heatSmooth_even {G : Torus d → ℝ} (hGe : ∀ x, G (-x) = G x) (ε : ℝ≥0) (x : Torus d) :
    heatSmooth G ε (-x) = heatSmooth G ε x :=
  heatSmooth_even' hGe ε x

theorem fourierNonneg_heatSmooth {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G) (ε : ℝ≥0) :
    FourierNonneg (heatSmooth G ε) :=
  fourierNonneg_heatSmooth' hGm hG0 hGi hGF ε

/-- Jensen with the probability density `p_ε`: `r_{G_ε}(t) ≤ r_G(t)`. -/
theorem rfun_heatSmooth_le {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) (ε : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    rfun (heatSmooth G ε) t ≤ rfun G t :=
  rfun_heatSmooth_le' hGm hG0 hGi ε ht

end Public

end UniformLSI.Lib.ReplGap
