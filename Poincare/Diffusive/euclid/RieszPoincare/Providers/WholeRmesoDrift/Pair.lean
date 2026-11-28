import RieszPoincare.Providers.WholeRmesoDrift.Rshear

set_option autoImplicit false

/-!
# `eq:Rlocalpair` and the band/far pair bound (source L3036–L3091)

* `contrLoc_le` — `contrLoc(z) ≤ −K|z|^{-t} + C_L λ^{2−ξ}|z|^{-s}`: the full-frequency
  contraction `∫ D²G : |k|^{-d-ξ}(1−cos k·z)P_k = −K|z|^{-t}` (`integral_contrI`,
  `eq:covariance-contraction`) minus the omitted low frequencies `|k| < λ`
  (`1 − cos u ≤ u²/2`, `∫_{|k|<λ}|k|^{2−d−ξ} = λ^{2−ξ} lowC` by scaling);
* `abs_contrLoc_le` — `|contrLoc(z)| ≤ 2 C_q I₁ λ^{-ξ}|z|^{-s-2}`;
* `rlocalPairStep` — **`eq:Rlocalpair`**: for `λ ≥ 1/r` and `0 < |z| ≤ c₀/λ`, the envelope
  variation `a(h_x−h_y)²ΔG` and the acceleration difference `a(h∇h(x) − h∇h(y))·∇G` are
  `O(λ^{-ξ}χ_x|z|^{-s}/r²) = O((λ|z|)^{2−ξ}χ_x|z|^{-t})`, absorbed for small `c₀`
  (proof-route deviation, as in `WholeTail.Kraichnan.PairKernel`: the comparison with the
  homogeneous increments is the exact split of `famSum_increment`);
* `pairBoundStep` — `|pairLoc| ≤ C λ^{-ξ}(χ_x+χ_y)(|z|^{-s-2} + |z|^{-s-1}/r)`.
-/

open MeasureTheory Set Filter Topology Module
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `1_{|k| < λ}|k|^{2−d−ξ}`. -/
noncomputable def lowW (n : ℕ) (ξ lam : ℝ) (k : E n) : ℝ :=
  (Metric.ball (0 : E n) lam).indicator (fun k => ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))) k

lemma lowW_nonneg (ξ lam : ℝ) (k : E n) : 0 ≤ lowW n ξ lam k :=
  indicator_nonneg (fun _ _ => by positivity) _

lemma integrable_lowW {ξ : ℝ} (hξ2 : ξ < 2) (lam : ℝ) : Integrable (lowW n ξ lam) := by
  refine IntegrableOn.integrable_indicator ?_ Metric.isOpen_ball.measurableSet
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := ((n + 1 : ℕ) : ℝ) + ξ - 2)
    (by simp) (by simp; linarith) (Eventually.of_forall fun k => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    exact le_of_eq (by ring_nf)
  · exact (by fun_prop : Measurable fun k : E n =>
      ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))).aestronglyMeasurable

lemma lowW_smul {ξ lam : ℝ} (hlam : 0 < lam) (k : E n) :
    lowW n ξ lam (lam • k) = lam ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ)) * lowW n ξ 1 k := by
  unfold lowW
  by_cases hk : ‖k‖ < 1
  · have h1 : lam • k ∈ Metric.ball (0 : E n) lam := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]; nlinarith
    rw [indicator_of_mem h1, indicator_of_mem (show k ∈ Metric.ball (0 : E n) 1 by simpa using hk),
      norm_smul, Real.norm_eq_abs, abs_of_pos hlam, Real.mul_rpow hlam.le (norm_nonneg _)]
  · have h1 : lam • k ∉ Metric.ball (0 : E n) lam := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]; push_neg at hk ⊢
      nlinarith
    rw [indicator_of_notMem h1, indicator_of_notMem (show k ∉ Metric.ball (0 : E n) 1 by simpa using hk),
      mul_zero]

lemma integral_lowW {ξ lam : ℝ} (hlam : 0 < lam) :
    ∫ k, lowW n ξ lam k = lam ^ (2 - ξ) * lowC n ξ := by
  have h := Measure.integral_comp_smul (volume : Measure (E n)) (lowW n ξ lam) lam
  simp_rw [lowW_smul hlam] at h
  rw [integral_const_mul, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
  have hp : (0 : ℝ) < lam ^ (n + 1) := by positivity
  rw [abs_of_pos (inv_pos.mpr hp)] at h
  have hC : ∫ k, lowW n ξ 1 k = lowC n ξ := by
    unfold lowW lowC; rw [integral_indicator Metric.isOpen_ball.measurableSet]
  rw [hC] at h
  have e1 : lam ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ)) = (lam ^ (n + 1))⁻¹ * lam ^ (2 - ξ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]; congr 1; push_cast; ring
  rw [e1] at h
  have := congrArg (fun t => lam ^ (n + 1) * t) h
  field_simp at this
  linarith

lemma lowC_nonneg (ξ : ℝ) : 0 ≤ lowC n ξ := by
  unfold lowC; exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun k _ => by positivity

/-- Low-frequency part: `(1 − 1_{|k|≥λ}) wcos ≤ (|z|²/2) lowW_λ`. -/
lemma low_wcos_le {ξ lam : ℝ} (z k : E n) :
    (1 - indL lam ‖k‖) * wcos n ξ z k ≤ ‖z‖ ^ 2 / 2 * lowW n ξ lam k := by
  have hw := wcos_nonneg ξ z k
  by_cases hin : lam ≤ ‖k‖
  · simp only [indL, indicator_of_mem (show ‖k‖ ∈ Ici lam from hin), sub_self, zero_mul]
    exact mul_nonneg (by positivity) (lowW_nonneg ξ lam k)
  · have hkb : k ∈ Metric.ball (0 : E n) lam := by simpa using not_le.mp hin
    simp only [indL, indicator_of_notMem (show ‖k‖ ∉ Ici lam from hin), sub_zero, one_mul, lowW,
      indicator_of_mem hkb]
    rcases eq_or_ne k 0 with hk0 | hk0
    · subst hk0; simp [wcos]; positivity
    have hkp : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    unfold wcos
    have hc : 1 - Real.cos ⟪k, z⟫ ≤ ⟪k, z⟫ ^ 2 / 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := ⟪k, z⟫); linarith
    have hcs : ⟪k, z⟫ ^ 2 ≤ ‖k‖ ^ 2 * ‖z‖ ^ 2 := by
      have := abs_real_inner_le_norm k z
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hp : ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * ‖k‖ ^ 2 =
        ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hkp]; congr 1; push_cast; ring
    have hpos : 0 ≤ ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by positivity
    calc ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (1 - Real.cos ⟪k, z⟫)
        ≤ ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (‖k‖ ^ 2 * ‖z‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hc.trans (by linarith)) hpos
      _ = ‖z‖ ^ 2 / 2 * (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * ‖k‖ ^ 2) := by ring
      _ = _ := by rw [hp]

/-- The positive contraction constant `K = c_ξ s (d−1)(d−t)/(d+ξ−1)`. -/
noncomputable def Kc (n : ℕ) (ξ s t : ℝ) : ℝ :=
  cxi n ξ * s * n * (((n + 1 : ℕ) : ℝ) - t) / (((n + 1 : ℕ) : ℝ) + ξ - 1)

lemma Kc_pos (hn : 1 ≤ n) {s t ξ : ℝ} (hs : ((n + 1 : ℕ) : ℝ) - 2 < s) (hst : s < t)
    (htd : t < ((n + 1 : ℕ) : ℝ)) (hξ0 : 0 < ξ) (hξ2 : ξ < 2) : 0 < Kc n ξ s t := by
  unfold Kc
  have h1 := cxi_pos hn hξ0 hξ2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  have h2 : 0 < ((n + 1 : ℕ) : ℝ) - t := by linarith
  have h3 : 0 < ((n + 1 : ℕ) : ℝ) + ξ - 1 := by push_cast; linarith
  have : (0 : ℝ) < n := by linarith
  positivity

/-- `contrLoc(z) ≤ −K|z|^{-t} + C_q (lowC/2) λ^{2−ξ}|z|^{-s}`. -/
lemma contrLoc_le (hn : 1 ≤ n) {s t ξ : ℝ} (hs : ((n + 1 : ℕ) : ℝ) - 2 < s)
    (hst : s < t) (htd : t < ((n + 1 : ℕ) : ℝ)) (hξ : ξ = 2 + s - t) {lam : ℝ} (hlam : 0 < lam)
    {z : E n} (hz : z ≠ 0) :
    contrLoc n ξ s lam z ≤ -(Kc n ξ s t * ‖z‖ ^ (-t)) +
      s * (n + s + 2) * lowC n ξ / 2 * lam ^ (2 - ξ) * ‖z‖ ^ (-s) := by
  have hξ0 : 0 < ξ := by rw [hξ]; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set Cq := s * (n + s + 2)
  have hCq : 0 ≤ Cq := by positivity
  have hfull := integral_contrI hn hs hst htd hξ hz
  have hIc := integrable_contrI hn hξ0 hξ2 s hz
  have hIa : Integrable fun k => indL lam ‖k‖ * contrI n ξ s z k := by
    simp_rw [indL_mul_eq_indicator lam (contrI n ξ s z)]
    exact hIc.indicator (measurableSet_ge lam)
  set g : (E n) → ℝ := fun k => Cq * ‖z‖ ^ (-s - 2) * (‖z‖ ^ 2 / 2 * lowW n ξ lam k)
  have hIg : Integrable g := ((integrable_lowW hξ2 lam).const_mul _).const_mul _
  have hdiff : ‖∫ k, (contrI n ξ s z k - indL lam ‖k‖ * contrI n ξ s z k)‖ ≤ ∫ k, g k := by
    refine norm_integral_le_of_norm_le hIg (Eventually.of_forall fun k => ?_)
    have e : contrI n ξ s z k - indL lam ‖k‖ * contrI n ξ s z k =
        (1 - indL lam ‖k‖) * contrI n ξ s z k := by ring
    have h01 : 0 ≤ 1 - indL lam ‖k‖ := by linarith [indL_le_one lam ‖k‖]
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg h01]
    calc (1 - indL lam ‖k‖) * |contrI n ξ s z k|
        ≤ (1 - indL lam ‖k‖) * (Cq * ‖z‖ ^ (-s - 2) * wcos n ξ z k) :=
          mul_le_mul_of_nonneg_left (abs_contrI_le hs0 hz k) h01
      _ = Cq * ‖z‖ ^ (-s - 2) * ((1 - indL lam ‖k‖) * wcos n ξ z k) := by ring
      _ ≤ g k := mul_le_mul_of_nonneg_left (low_wcos_le z k) (by positivity)
  rw [integral_sub hIc hIa, hfull] at hdiff
  have hgval : ∫ k, g k = Cq * lowC n ξ / 2 * lam ^ (2 - ξ) * ‖z‖ ^ (-s) := by
    simp only [g]
    rw [integral_const_mul, integral_const_mul, integral_lowW hlam]
    have hp : ‖z‖ ^ (-s - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hzp]; norm_num
    calc Cq * ‖z‖ ^ (-s - 2) * (‖z‖ ^ 2 / 2 * (lam ^ (2 - ξ) * lowC n ξ))
        = Cq * (‖z‖ ^ (-s - 2) * ‖z‖ ^ 2) / 2 * lam ^ (2 - ξ) * lowC n ξ := by ring
      _ = _ := by rw [hp]; ring
  rw [hgval, Real.norm_eq_abs] at hdiff
  have := (abs_le.mp hdiff).1
  have hc : contrLoc n ξ s lam z = ∫ k, indL lam ‖k‖ * contrI n ξ s z k := rfl
  rw [hc]
  unfold Kc
  linarith

/-- `|contrLoc(z)| ≤ 2 C_q I₁ λ^{-ξ}|z|^{-s-2}`, `I₁ = ∫_{|k|≥1}|k|^{-d-ξ}`. -/
lemma abs_contrLoc_le {s ξ : ℝ} (hs0 : 0 < s) (hξ0 : 0 < ξ) {lam : ℝ} (hlam : 0 < lam)
    {z : E n} (hz : z ≠ 0) :
    |contrLoc n ξ s lam z| ≤
      2 * (s * (n + s + 2)) * (∫ k : E n, geW n ξ 1 ‖k‖) * lam ^ (-ξ) * ‖z‖ ^ (-s - 2) := by
  set Cq := s * (n + s + 2)
  have hCq : 0 ≤ Cq := by positivity
  set g : (E n) → ℝ := fun k => 2 * Cq * ‖z‖ ^ (-s - 2) * geW n ξ lam ‖k‖
  have hIg : Integrable g := (integrable_geW hξ0 hlam).const_mul _
  have h := norm_integral_le_of_norm_le hIg (Eventually.of_forall fun k => ?_)
    (f := fun k => indL lam ‖k‖ * contrI n ξ s z k)
  · rw [Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    simp only [g]
    rw [integral_const_mul, integral_geW_scale hlam]; ring
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (indL_nonneg lam _)]
    have hw : wcos n ξ z k ≤ 2 * ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
      unfold wcos
      have : 1 - Real.cos ⟪k, z⟫ ≤ 2 := by linarith [Real.neg_one_le_cos ⟪k, z⟫]
      have h0 : 0 ≤ ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by positivity
      nlinarith
    calc indL lam ‖k‖ * |contrI n ξ s z k|
        ≤ indL lam ‖k‖ * (Cq * ‖z‖ ^ (-s - 2) * wcos n ξ z k) :=
          mul_le_mul_of_nonneg_left (abs_contrI_le hs0 hz k) (indL_nonneg _ _)
      _ ≤ indL lam ‖k‖ * (Cq * ‖z‖ ^ (-s - 2) * (2 * ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)))) := by
          gcongr
          exact indL_nonneg _ _
      _ = g k := by
          simp only [g]; rw [← indL_mul_rpow]; ring

lemma two_mul_le_chi (j : ℕ) (c x y : E n) :
    2 * profH j c x * profH j c y ≤ chiP j c x + chiP j c y := by
  rw [chiP_eq_sq, chiP_eq_sq]; nlinarith [sq_nonneg (profH j c x - profH j c y)]

lemma abs_h_mul_fderiv_le (j : ℕ) (c x g : E n) :
    |profH j c x * fderiv ℝ (profH j c) x g| ≤
      ((n + 1 : ℕ) : ℝ) / 4 * chiP j c x * ‖g‖ / side j := by
  have hh := (profH_pos j c x).le
  have hr := side_pos j
  rw [abs_mul, abs_of_nonneg hh, chiP_eq_sq]
  calc profH j c x * |fderiv ℝ (profH j c) x g|
      ≤ profH j c x * (‖fderiv ℝ (profH j c) x‖ * ‖g‖) := by
        gcongr; rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ profH j c x * (((n + 1 : ℕ) : ℝ) / 4 * profH j c x / side j * ‖g‖) := by
        gcongr; exact norm_fderiv_profH_le j c x
    _ = _ := by ring

lemma abs_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

theorem pairBoundStep : PairBoundStep := by
  intro n hn s ξ hs hξ0 hξ2
  obtain ⟨Ca, hCa, haL, -⟩ := rshearStep n hn ξ hξ0 hξ2
  set I₁ := ∫ k : E n, geW n ξ 1 ‖k‖
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun k => by
    unfold geW
    exact indicator_nonneg (fun r hr => Real.rpow_nonneg (le_trans zero_le_one hr) _) _
  set D := ((n + 1 : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  refine ⟨2 * Ca * ((n + 1) * (s * (s + 3))) + 2 * (s * (n + s + 2)) * I₁ + Ca * (D / 4 * s),
    by positivity, ?_⟩
  intro lam j c x y hlam hxy
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hzp : 0 < ‖x - y‖ := norm_pos_iff.mpr hz
  have hr := side_pos j
  obtain ⟨ha0, ha1⟩ := haL lam hlam
  have hcx := chiP_nonneg j c x
  have hcy := chiP_nonneg j c y
  set χs := chiP j c x + chiP j c y
  set P := ‖x - y‖ ^ (-s - 2)
  set Q := ‖x - y‖ ^ (-s - 1) / side j
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hL : 0 ≤ lam ^ (-ξ) := by positivity
  -- term 1
  have t1 : |aLoc n ξ lam * (profH j c x - profH j c y) ^ 2 *
      ∑ a, hessG n s (x - y) (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)| ≤
      2 * Ca * ((n + 1) * (s * (s + 3))) * lam ^ (-ξ) * χs * P := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (sq_nonneg _)]
    have hsq : (profH j c x - profH j c y) ^ 2 ≤ 2 * χs := by
      simp only [χs, chiP_eq_sq]; nlinarith [sq_nonneg (profH j c x + profH j c y)]
    have hlap := abs_lap_hessG_le hs hz
    calc aLoc n ξ lam * (profH j c x - profH j c y) ^ 2 *
          |∑ a, hessG n s (x - y) (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)|
        ≤ (Ca * lam ^ (-ξ)) * (2 * χs) * ((n + 1) * (s * (s + 3)) * P) := by gcongr
      _ = _ := by ring
  -- term 2
  have t2 : |2 * profH j c x * profH j c y * contrLoc n ξ s lam (x - y)| ≤
      2 * (s * (n + s + 2)) * I₁ * lam ^ (-ξ) * χs * P := by
    rw [abs_mul, abs_of_nonneg (by have := profH_pos j c x; have := profH_pos j c y; positivity)]
    calc 2 * profH j c x * profH j c y * |contrLoc n ξ s lam (x - y)|
        ≤ χs * (2 * (s * (n + s + 2)) * I₁ * lam ^ (-ξ) * P) :=
          mul_le_mul (two_mul_le_chi j c x y) (abs_contrLoc_le hs hξ0 hlam hz) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  -- term 3
  have t3 : |aLoc n ξ lam * (profH j c x * fderiv ℝ (profH j c) x
        (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)) -
      profH j c y * fderiv ℝ (profH j c) y (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)))| ≤
      Ca * (D / 4 * s) * lam ^ (-ξ) * χs * Q := by
    rw [abs_mul, abs_of_nonneg ha0]
    have hg := norm_gradient_norm_rpow hs hz
    have e1 := abs_h_mul_fderiv_le j c x (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y))
    have e2 := abs_h_mul_fderiv_le j c y (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y))
    rw [hg] at e1 e2
    have hsub := abs_sub (profH j c x * fderiv ℝ (profH j c) x
        (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)))
      (profH j c y * fderiv ℝ (profH j c) y (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)))
    calc aLoc n ξ lam * |profH j c x * fderiv ℝ (profH j c) x
          (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)) -
        profH j c y * fderiv ℝ (profH j c) y (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y))|
        ≤ (Ca * lam ^ (-ξ)) * (D / 4 * chiP j c x * (s * ‖x - y‖ ^ (-s - 1)) / side j +
            D / 4 * chiP j c y * (s * ‖x - y‖ ^ (-s - 1)) / side j) := by
          gcongr; linarith
      _ = _ := by simp only [χs, Q]; ring
  unfold pairLoc
  refine (abs_add3 _ _ _).trans ?_
  have hχs : 0 ≤ χs := by positivity
  have k1 : 0 ≤ 2 * Ca * ((n + 1) * (s * (s + 3))) * lam ^ (-ξ) * χs := by positivity
  have k2 : 0 ≤ 2 * (s * (n + s + 2)) * I₁ * lam ^ (-ξ) * χs := by positivity
  have k3 : 0 ≤ Ca * (D / 4 * s) * lam ^ (-ξ) * χs := by positivity
  nlinarith [mul_nonneg k1 hQ, mul_nonneg k2 hQ, mul_nonneg k3 hP]

theorem rlocalPairStep : RlocalPairStep := by
  intro n hn s ξ hs hξl hξ2
  set t := 2 + s - ξ
  set D := ((n + 1 : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hD2 : (2 : ℝ) ≤ D := by
    simp only [D]; exact_mod_cast (by omega : 2 ≤ n + 1)
  have hst : s < t := by simp only [t]; linarith
  have htd : t < D := by simp only [t]; linarith
  have hξ : ξ = 2 + s - t := by simp only [t]; ring
  have hξ0 : 0 < ξ := by linarith
  have hs0 : 0 < s := by linarith
  have h2ξ : 0 < 2 - ξ := by linarith
  obtain ⟨Ca, hCa, haL, -⟩ := rshearStep n hn ξ hξ0 hξ2
  set K := Kc n ξ s t
  have hK : 0 < K := Kc_pos hn hs hst htd hξ0 hξ2
  set e4 : ℝ := (17 : ℝ) ^ (D / 4)
  have he4 : 1 ≤ e4 := Real.one_le_rpow (by norm_num) (by positivity)
  set Ch := D / 4 * e4
  set Cφ := D / 2 * (D + 3) * (17 : ℝ) ^ (D / 2)
  set CL := s * (n + s + 2) * lowC n ξ / 2
  have hCL : 0 ≤ CL := by have := lowC_nonneg (n := n) ξ; positivity
  set Dc := Ca * ((n + 1) * (s * (s + 3))) * Ch ^ 2 + Ca * Cφ * s + 2 * e4 * CL
  have hDc : 0 ≤ Dc := by positivity
  set c₁ := K / e4
  have hc₁ : 0 < c₁ := by positivity
  set c₀ := min 1 ((c₁ / (Dc + 1)) ^ (1 / (2 - ξ)))
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  have hc₀1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀D : Dc * c₀ ^ (2 - ξ) ≤ c₁ := by
    have h1 : c₀ ^ (2 - ξ) ≤ c₁ / (Dc + 1) := by
      calc c₀ ^ (2 - ξ) ≤ ((c₁ / (Dc + 1)) ^ (1 / (2 - ξ))) ^ (2 - ξ) :=
            Real.rpow_le_rpow hc₀.le (min_le_right _ _) h2ξ.le
        _ = c₁ / (Dc + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2ξ.ne', Real.rpow_one]
    have h2 : Dc * (c₁ / (Dc + 1)) ≤ c₁ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    calc Dc * c₀ ^ (2 - ξ) ≤ Dc * (c₁ / (Dc + 1)) := mul_le_mul_of_nonneg_left h1 hDc
      _ ≤ c₁ := h2
  refine ⟨c₀, c₁, hc₀, hc₀1, hc₁, ?_⟩
  intro lam j c x y hlam hxy hzc
  have hr := side_pos j
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hzp : 0 < ‖x - y‖ := norm_pos_iff.mpr hz
  have hρr : ‖x - y‖ ≤ side j := by
    have h1 : 1 ≤ lam * side j := (div_le_iff₀ hr).mp hlam
    have : c₀ / lam ≤ side j := by
      rw [div_le_iff₀ hlam0]; nlinarith
    linarith
  have hlamρ : lam * ‖x - y‖ ≤ c₀ := by rw [le_div_iff₀ hlam0] at hzc; linarith
  obtain ⟨ha0, ha1⟩ := haL lam hlam0
  have hcx := chiP_nonneg j c x
  have hhx := profH_pos j c x
  have hhy := profH_pos j c y
  -- comparability of h along the pair
  have hnear : ‖y - x‖ ≤ side j + ‖y - c‖ / 2 := by
    rw [norm_sub_rev]; have := norm_nonneg (y - c); linarith
  have hxy_le : profH j c x ≤ e4 * profH j c y := profH_le_of_near j c hnear
  have hhxy_lo : chiP j c x / e4 ≤ profH j c x * profH j c y := by
    rw [chiP_eq_sq, div_le_iff₀ (by positivity)]
    nlinarith
  have hhxy_hi : profH j c x * profH j c y ≤ e4 * chiP j c x := by
    have hnear' : ‖x - y‖ ≤ side j + ‖x - c‖ / 2 := by have := norm_nonneg (x - c); linarith
    have := profH_le_of_near j c hnear'
    rw [chiP_eq_sq]; nlinarith
  -- λ^{-ξ}/r² ≤ λ^{2−ξ}
  have hlr : lam ^ (-ξ) / side j ^ 2 ≤ lam ^ (2 - ξ) := by
    have h1 : 1 / side j ^ 2 ≤ lam ^ 2 := by
      rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rwa [one_div] at hlam) 2
    have : lam ^ (2 - ξ) = lam ^ (-ξ) * lam ^ 2 := by
      rw [show 2 - ξ = -ξ + 2 by ring, Real.rpow_add hlam0, Real.rpow_two]
    rw [this, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- `λ^{2−ξ} ‖x - y‖^{-s} ≤ c₀^{2−ξ} ‖x - y‖^{-t}`
  have hscale : lam ^ (2 - ξ) * ‖x - y‖ ^ (-s) ≤ c₀ ^ (2 - ξ) * ‖x - y‖ ^ (-t) := by
    have e : lam ^ (2 - ξ) * ‖x - y‖ ^ (-s) = (lam * ‖x - y‖) ^ (2 - ξ) * ‖x - y‖ ^ (-t) := by
      rw [Real.mul_rpow hlam0.le hzp.le, mul_assoc, ← Real.rpow_add hzp]
      congr 2; simp only [t]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hlamρ h2ξ.le) (by positivity)
  -- term 1
  have t1 : aLoc n ξ lam * (profH j c x - profH j c y) ^ 2 *
      ∑ a, hessG n s (x - y) (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) ≤
      Ca * ((n + 1) * (s * (s + 3))) * Ch ^ 2 * (lam ^ (-ξ) / side j ^ 2) * chiP j c x * ‖x - y‖ ^ (-s) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (sq_nonneg _)]
    have hdh := abs_profH_sub_le j c hρr
    have hsq : (profH j c x - profH j c y) ^ 2 ≤ (Ch * profH j c x * ‖x - y‖ / side j) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (hdh.trans (le_of_eq ?_)) 2
      simp only [Ch, e4, D]
      try ring
    have hlap := abs_lap_hessG_le hs0 hz
    have hp : ‖x - y‖ ^ 2 * ‖x - y‖ ^ (-s - 2) = ‖x - y‖ ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hzp]; norm_num
    calc aLoc n ξ lam * (profH j c x - profH j c y) ^ 2 *
          |∑ a, hessG n s (x - y) (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)|
        ≤ (Ca * lam ^ (-ξ)) * (Ch * profH j c x * ‖x - y‖ / side j) ^ 2 *
            ((n + 1) * (s * (s + 3)) * ‖x - y‖ ^ (-s - 2)) := by gcongr
      _ = Ca * ((n + 1) * (s * (s + 3))) * Ch ^ 2 * (lam ^ (-ξ) / side j ^ 2) *
            profH j c x ^ 2 * (‖x - y‖ ^ 2 * ‖x - y‖ ^ (-s - 2)) := by ring
      _ = _ := by rw [hp, ← chiP_eq_sq]
  -- term 3
  have t3 : aLoc n ξ lam * (profH j c x * fderiv ℝ (profH j c) x
        (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)) -
      profH j c y * fderiv ℝ (profH j c) y (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y))) ≤
      Ca * Cφ * s * (lam ^ (-ξ) / side j ^ 2) * chiP j c x * ‖x - y‖ ^ (-s) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg ha0]
    have hφ := abs_profH_accel_sub_le j c (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)) hρr
    rw [norm_gradient_norm_rpow hs0 hz] at hφ
    have hp : ‖x - y‖ ^ (-s - 1) * ‖x - y‖ = ‖x - y‖ ^ (-s) := by
      rw [← Real.rpow_add_one hzp.ne']; ring_nf
    calc aLoc n ξ lam * |profH j c x * fderiv ℝ (profH j c) x
          (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y)) -
        profH j c y * fderiv ℝ (profH j c) y (gradient (fun z : E n => ‖z‖ ^ (-s)) (x - y))|
        ≤ (Ca * lam ^ (-ξ)) * (((n + 1 : ℕ) : ℝ) / (2 * side j ^ 2) * (((n + 1 : ℕ) : ℝ) + 3) *
            (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) *
            chiP j c x * (s * ‖x - y‖ ^ (-s - 1)) * ‖x - y‖) := by gcongr
      _ = Ca * Cφ * s * (lam ^ (-ξ) / side j ^ 2) * chiP j c x * (‖x - y‖ ^ (-s - 1) * ‖x - y‖) := by
          simp only [Cφ, D]; ring
      _ = _ := by rw [hp]
  -- term 2
  have t2 : 2 * profH j c x * profH j c y * contrLoc n ξ s lam (x - y) ≤
      -(2 * c₁ * chiP j c x * ‖x - y‖ ^ (-t)) + 2 * e4 * CL * lam ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-s) := by
    have hcl := contrLoc_le hn hs hst htd hξ hlam0 hz
    have hpp : 0 ≤ 2 * profH j c x * profH j c y := by positivity
    have hρt : 0 ≤ ‖x - y‖ ^ (-t) := by positivity
    have hρs : 0 ≤ ‖x - y‖ ^ (-s) := by positivity
    have hL2 : 0 ≤ lam ^ (2 - ξ) := by positivity
    calc 2 * profH j c x * profH j c y * contrLoc n ξ s lam (x - y)
        ≤ 2 * profH j c x * profH j c y * (-(K * ‖x - y‖ ^ (-t)) + CL * lam ^ (2 - ξ) * ‖x - y‖ ^ (-s)) :=
          mul_le_mul_of_nonneg_left hcl hpp
      _ = -(2 * (profH j c x * profH j c y) * K * ‖x - y‖ ^ (-t)) +
            2 * (profH j c x * profH j c y) * (CL * lam ^ (2 - ξ) * ‖x - y‖ ^ (-s)) := by ring
      _ ≤ -(2 * (chiP j c x / e4) * K * ‖x - y‖ ^ (-t)) +
            2 * (e4 * chiP j c x) * (CL * lam ^ (2 - ξ) * ‖x - y‖ ^ (-s)) := by
          have hA : 0 ≤ K * ‖x - y‖ ^ (-t) := by positivity
          have hB : 0 ≤ CL * lam ^ (2 - ξ) * ‖x - y‖ ^ (-s) := by positivity
          linarith [mul_le_mul_of_nonneg_right hhxy_lo hA, mul_le_mul_of_nonneg_right hhxy_hi hB]
      _ = _ := by simp only [c₁]; ring
  -- combine
  unfold pairLoc
  have hχρ : 0 ≤ chiP j c x * ‖x - y‖ ^ (-s) := by positivity
  have hsum : Ca * ((n + 1) * (s * (s + 3))) * Ch ^ 2 * (lam ^ (-ξ) / side j ^ 2) * chiP j c x *
        ‖x - y‖ ^ (-s) + Ca * Cφ * s * (lam ^ (-ξ) / side j ^ 2) * chiP j c x * ‖x - y‖ ^ (-s) +
      2 * e4 * CL * lam ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-s) ≤
      Dc * lam ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-s) := by
    have a1 : Ca * ((n + 1) * (s * (s + 3))) * Ch ^ 2 * (lam ^ (-ξ) / side j ^ 2) ≤
        Ca * ((n + 1) * (s * (s + 3))) * Ch ^ 2 * lam ^ (2 - ξ) :=
      mul_le_mul_of_nonneg_left hlr (by positivity)
    have a2 : Ca * Cφ * s * (lam ^ (-ξ) / side j ^ 2) ≤ Ca * Cφ * s * lam ^ (2 - ξ) :=
      mul_le_mul_of_nonneg_left hlr (by positivity)
    have h1 := mul_le_mul_of_nonneg_right a1 hχρ
    have h2 := mul_le_mul_of_nonneg_right a2 hχρ
    have e : Dc * lam ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-s) =
        Ca * ((n + 1) * (s * (s + 3))) * Ch ^ 2 * lam ^ (2 - ξ) * (chiP j c x * ‖x - y‖ ^ (-s)) +
        Ca * Cφ * s * lam ^ (2 - ξ) * (chiP j c x * ‖x - y‖ ^ (-s)) +
        2 * e4 * CL * lam ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-s) := by simp only [Dc]; ring
    linarith
  have hfin : Dc * lam ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-s) ≤ c₁ * chiP j c x * ‖x - y‖ ^ (-t) := by
    have := mul_le_mul_of_nonneg_left hscale hDc
    have h2 : Dc * (c₀ ^ (2 - ξ) * ‖x - y‖ ^ (-t)) ≤ c₁ * ‖x - y‖ ^ (-t) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc₀D (by positivity)
    have h3 : Dc * (lam ^ (2 - ξ) * ‖x - y‖ ^ (-s)) ≤ c₁ * ‖x - y‖ ^ (-t) := this.trans h2
    have := mul_le_mul_of_nonneg_left h3 hcx
    linarith
  linarith

end RieszPoincare.Providers.WholeRmesoDrift
