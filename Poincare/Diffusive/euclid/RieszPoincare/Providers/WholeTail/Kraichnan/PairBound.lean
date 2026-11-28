import RieszPoincare.Providers.WholeTail.Kraichnan.PairKernel
import RieszPoincare.Providers.WholeTail.Kraichnan.Envelope

/-!
# `eq:whole-softmax-pair` at a finite frequency cutoff (with explicit high-frequency error)

For the envelope `h = e^{aR/2}` (`0 ≤ a ≤ 1`), `G = |·|^{-s}`, `M ≥ 1` and `x ≠ y`, the summed
pair second derivative of `wSum_config_pair`,

  `P_M(x,y) = c_M (h_x−h_y)² ΔG(z) + 2h_xh_y T_M(z) + c_M (h_x∇h_x − h_y∇h_y)·∇G(z)`,

satisfies (`pairWM_le`)

  `−P_M(x,y) ≥ (φ_x+φ_y) [c 1_{|z|≤c₁}|z|^{-t} − C − C_q|z|^{-s-2} E_M(z)]`,

with `c, c₁ > 0`, `C` depending only on `d, s, t` (uniform in `0 ≤ a ≤ 1`, `M ≥ 1`), and
`E_M(z) = ∫_{|k|>M}|k|^{-d-ξ}(1−cos k·z)dk` (`→ 0` as `M → ∞`, `≤ 2ρ(M)`, `≤ (n+1)c_ξ|z|^ξ/n`).
The case `a = 0` (`h ≡ 1`) is included.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `E_M(z) = ∫_{|k|>M}|k|^{-d-ξ}(1−cos k·z) dk`. -/
noncomputable def tailW (n : ℕ) (ξ M : ℝ) (z : E n) : ℝ :=
  ∫ k, {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k

lemma tailW_nonneg (ξ M : ℝ) (z : E n) : 0 ≤ tailW n ξ M z :=
  integral_nonneg fun k => indicator_nonneg (fun k _ => wcos_nonneg ξ z k) _

/-- The summed pair second derivative of `wSum_config_pair` for `G = |·|^{-s}`, `h = e^{aR/2}`. -/
noncomputable def pairWM (n : ℕ) (ξ s M a : ℝ) (x y : E n) : ℝ :=
  cM n ξ M * (envH n a x - envH n a y) ^ 2 *
      ∑ i, hessG n s (x - y) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
    2 * envH n a x * envH n a y *
      ∑ i, ∑ j, hessG n s (x - y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        incrM n ξ M (x - y) i j +
    cM n ξ M * (envH n a x * fderiv ℝ (envH n a) x (gradient (fun y : E n => ‖y‖ ^ (-s)) (x - y)) -
      envH n a y * fderiv ℝ (envH n a) y (gradient (fun y : E n => ‖y‖ ^ (-s)) (x - y)))

lemma gradient_norm_rpow {s : ℝ} {z : E n} (hz : z ≠ 0) :
    gradient (fun y : E n => ‖y‖ ^ (-s)) z = (-s * ‖z‖ ^ (-s - 2)) • z := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (RieszPilot.hasFDerivAt_norm_rpow (-s) hz).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [real_inner_smul_left]

lemma norm_gradient_norm_rpow {s : ℝ} (hs : 0 < s) {z : E n} (hz : z ≠ 0) :
    ‖gradient (fun y : E n => ‖y‖ ^ (-s)) z‖ = s * ‖z‖ ^ (-s - 1) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [gradient_norm_rpow hz, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs,
    abs_of_pos (Real.rpow_pos_of_pos hzp _), mul_assoc]
  congr 1
  rw [show -s - 1 = (-s - 2) + 1 by ring, Real.rpow_add hzp, Real.rpow_one]

lemma abs_hessG_le {s : ℝ} (hs : 0 < s) {z : E n} (hz : z ≠ 0) (u v : E n) :
    |hessG n s z u v| ≤ s * (s + 3) * ‖z‖ ^ (-s - 2) * (‖u‖ * ‖v‖) := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold hessG
  rw [RieszPilot.fderiv_fderiv_norm_rpow_apply (-s) hz u v]
  have hp4 : ‖z‖ ^ (-s - 2 - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-s - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hzp]; norm_num
  have h1 : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have h2 : |⟪z, u⟫ * ⟪z, v⟫| ≤ ‖z‖ ^ 2 * (‖u‖ * ‖v‖) := by
    rw [abs_mul]
    calc |⟪z, u⟫| * |⟪z, v⟫| ≤ (‖z‖ * ‖u‖) * (‖z‖ * ‖v‖) :=
          mul_le_mul (abs_real_inner_le_norm z u) (abs_real_inner_le_norm z v) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hq2 : 0 < ‖z‖ ^ (-s - 2) := Real.rpow_pos_of_pos hzp _
  have hq4 : 0 < ‖z‖ ^ (-s - 2 - 2) := Real.rpow_pos_of_pos hzp _
  calc |-s * ‖z‖ ^ (-s - 2) * ⟪u, v⟫ + -s * (-s - 2) * ‖z‖ ^ (-s - 4) * ⟪z, u⟫ * ⟪z, v⟫|
      ≤ |-s * ‖z‖ ^ (-s - 2) * ⟪u, v⟫| + |-s * (-s - 2) * ‖z‖ ^ (-s - 4) * ⟪z, u⟫ * ⟪z, v⟫| :=
        abs_add_le _ _
    _ = s * ‖z‖ ^ (-s - 2) * |⟪u, v⟫| +
          s * (s + 2) * ‖z‖ ^ (-s - 2 - 2) * |⟪z, u⟫ * ⟪z, v⟫| := by
        have e4 : -s - 4 = -s - 2 - 2 := by ring
        rw [e4, abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos hq2, mul_assoc _ ⟪z, u⟫,
          abs_mul (-s * (-s - 2) * ‖z‖ ^ (-s - 2 - 2)), abs_mul (-s * (-s - 2)),
          abs_of_pos hq4, show -s * (-s - 2) = s * (s + 2) by ring,
          abs_of_pos (by positivity : 0 < s * (s + 2))]
    _ ≤ s * ‖z‖ ^ (-s - 2) * (‖u‖ * ‖v‖) +
          s * (s + 2) * ‖z‖ ^ (-s - 2 - 2) * (‖z‖ ^ 2 * (‖u‖ * ‖v‖)) := by gcongr
    _ = s * (s + 3) * ‖z‖ ^ (-s - 2) * (‖u‖ * ‖v‖) := by
        have : s * (s + 2) * ‖z‖ ^ (-s - 2 - 2) * (‖z‖ ^ 2 * (‖u‖ * ‖v‖)) =
            s * (s + 2) * (‖z‖ ^ (-s - 2 - 2) * ‖z‖ ^ 2) * (‖u‖ * ‖v‖) := by ring
        rw [this, hp4]; ring

lemma abs_lap_hessG_le {s : ℝ} (hs : 0 < s) {z : E n} (hz : z ≠ 0) :
    |∑ i, hessG n s z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| ≤
      (n + 1) * (s * (s + 3)) * ‖z‖ ^ (-s - 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |hessG n s z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)|
      ≤ ∑ _i : Fin (n + 1), s * (s + 3) * ‖z‖ ^ (-s - 2) := by
        refine Finset.sum_le_sum fun i _ => (abs_hessG_le hs hz _ _).trans (le_of_eq ?_)
        simp
    _ = _ := by simp; ring

/-- Pre-indicator form: `−P_M ≥ (φ_x+φ_y)[e^{-a|z|/2} K|z|^{-t} − C₂|z|^{-s} − C_q|z|^{-s-2}E_M]`. -/
theorem neg_pairWM_ge (hn : 1 ≤ n) {s t ξ : ℝ} (hs : ((n + 1 : ℕ) : ℝ) - 2 < s)
    (hst : s < t) (htd : t < ((n + 1 : ℕ) : ℝ)) (hξ : ξ = 2 + s - t) {M a : ℝ} (hM : 1 ≤ M)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x y : E n} (hxy : x ≠ y) :
    (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
      (Real.exp (-(a * ‖x - y‖ / 2)) *
          (cxi n ξ * s * n * (((n + 1 : ℕ) : ℝ) - t) / (((n + 1 : ℕ) : ℝ) + ξ - 1)) *
            ‖x - y‖ ^ (-t) -
        (cInf n ξ * (n + 1) * (s * (s + 3)) / 2 + cInf n ξ * s + s * (n + s + 2) * lowC n ξ / 2) *
          ‖x - y‖ ^ (-s) -
        s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y)) ≤
      -pairWM n ξ s M a x y := by
  have hξ0 : 0 < ξ := by rw [hξ]; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  set z := x - y with hz
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hxy
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set φx := Real.exp (a * bracket x)
  set φy := Real.exp (a * bracket y)
  set Φ := φx + φy
  have hΦ : 0 ≤ Φ := by positivity
  set K := cxi n ξ * s * n * (((n + 1 : ℕ) : ℝ) - t) / (((n + 1 : ℕ) : ℝ) + ξ - 1)
  have hK : 0 ≤ K := by
    have := cxi_pos hn hξ0 hξ2
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - t := by linarith
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ - 1 := by push_cast; linarith
    positivity
  have hcM0 := cM_nonneg (n := n) ξ M
  have hcM1 := cM_le_cInf (n := n) hξ0 M
  have hps : 0 < ‖z‖ ^ (-s) := Real.rpow_pos_of_pos hzp _
  have hps2 : 0 < ‖z‖ ^ (-s - 2) := Real.rpow_pos_of_pos hzp _
  have hpz2 : ‖z‖ ^ 2 * ‖z‖ ^ (-s - 2) = ‖z‖ ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hzp]; norm_num
  have hpz1 : ‖z‖ * ‖z‖ ^ (-s - 1) = ‖z‖ ^ (-s) := by
    rw [show -s = (-s - 1) + 1 by ring, Real.rpow_add hzp, Real.rpow_one]; ring_nf
  have hcI0 : 0 ≤ cInf n ξ := (cM_nonneg (n := n) ξ M).trans hcM1
  -- (1) envelope term
  have t1 : |cM n ξ M * (envH n a x - envH n a y) ^ 2 *
      ∑ i, hessG n s z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| ≤
      cInf n ξ * (n + 1) * (s * (s + 3)) / 2 * Φ * ‖z‖ ^ (-s) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hcM0, abs_of_nonneg (sq_nonneg _)]
    have hsq := sq_envH_sub_le ha0 x y
    have hlap := abs_lap_hessG_le (n := n) hs0 hz0
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    calc cM n ξ M * (envH n a x - envH n a y) ^ 2 *
          |∑ i, hessG n s z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)|
        ≤ cInf n ξ * (a ^ 2 / 2 * ‖z‖ ^ 2 * Φ) * ((n + 1) * (s * (s + 3)) * ‖z‖ ^ (-s - 2)) := by
          gcongr
      _ = cInf n ξ * (n + 1) * (s * (s + 3)) / 2 * a ^ 2 * Φ * (‖z‖ ^ 2 * ‖z‖ ^ (-s - 2)) := by
          ring
      _ ≤ cInf n ξ * (n + 1) * (s * (s + 3)) / 2 * 1 * Φ * (‖z‖ ^ 2 * ‖z‖ ^ (-s - 2)) := by
          have : 0 ≤ cInf n ξ := (cM_nonneg (n := n) ξ M).trans hcM1
          gcongr
      _ = _ := by rw [hpz2]; ring
  -- (2) acceleration term
  have t2 : |cM n ξ M * (envH n a x * fderiv ℝ (envH n a) x
        (gradient (fun y : E n => ‖y‖ ^ (-s)) z) -
      envH n a y * fderiv ℝ (envH n a) y (gradient (fun y : E n => ‖y‖ ^ (-s)) z))| ≤
      cInf n ξ * s * Φ * ‖z‖ ^ (-s) := by
    rw [abs_mul, abs_of_nonneg hcM0]
    have hacc := abs_envH_accel_sub_le ha0 x y (gradient (fun y : E n => ‖y‖ ^ (-s)) z)
    rw [norm_gradient_norm_rpow hs0 hz0] at hacc
    have hcoef : a / 2 * (1 + a) ≤ 1 := by nlinarith
    calc cM n ξ M * |envH n a x * fderiv ℝ (envH n a) x (gradient (fun y : E n => ‖y‖ ^ (-s)) z) -
          envH n a y * fderiv ℝ (envH n a) y (gradient (fun y : E n => ‖y‖ ^ (-s)) z)|
        ≤ cInf n ξ * (a / 2 * (1 + a) * ‖x - y‖ * Φ * (s * ‖z‖ ^ (-s - 1))) := by gcongr
      _ = cInf n ξ * (a / 2 * (1 + a)) * s * Φ * (‖z‖ * ‖z‖ ^ (-s - 1)) := by rw [hz]; ring
      _ ≤ cInf n ξ * 1 * s * Φ * (‖z‖ * ‖z‖ ^ (-s - 1)) := by
          have : 0 ≤ cInf n ξ := (cM_nonneg (n := n) ξ M).trans hcM1
          gcongr
      _ = _ := by rw [hpz1]; ring
  -- (3) main term
  have hT := neg_truncT_ge hn hs hst htd hξ hM hz0
  set T := ∑ i, ∑ j, hessG n s z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
    incrM n ξ M z i j
  set L := s * (n + s + 2) * lowC n ξ / 2 * ‖z‖ ^ (-s) +
    s * (n + s + 2) * ‖z‖ ^ (-s - 2) * tailW n ξ M z
  have hL : 0 ≤ L := by
    have h1 : 0 ≤ lowC n ξ := setIntegral_nonneg Metric.isOpen_ball.measurableSet
      fun k _ => by positivity
    have h2 := tailW_nonneg (n := n) ξ M z
    have h3 : 0 ≤ s * (n + s + 2) := by positivity
    exact add_nonneg (mul_nonneg (div_nonneg (mul_nonneg h3 h1) two_pos.le) hps.le)
      (mul_nonneg (mul_nonneg h3 hps2.le) h2)
  have hT' : K * ‖z‖ ^ (-t) - L ≤ -T := by
    simp only [L, tailW]; linarith
  have hhh := two_envH_mul_le (n := n) a x y
  have hhl := exp_mul_le_two_envH_mul (n := n) ha0 x y
  have hhh0 : 0 ≤ 2 * envH n a x * envH n a y := by
    have := envH_pos (n := n) a x; have := envH_pos (n := n) a y; positivity
  have hKt : 0 ≤ K * ‖z‖ ^ (-t) := mul_nonneg hK (Real.rpow_pos_of_pos hzp _).le
  have t3 : Real.exp (-(a * ‖x - y‖ / 2)) * Φ * (K * ‖z‖ ^ (-t)) - Φ * L ≤
      -(2 * envH n a x * envH n a y * T) := by
    calc Real.exp (-(a * ‖x - y‖ / 2)) * Φ * (K * ‖z‖ ^ (-t)) - Φ * L
        ≤ 2 * envH n a x * envH n a y * (K * ‖z‖ ^ (-t)) -
            2 * envH n a x * envH n a y * L := by
          gcongr
      _ = 2 * envH n a x * envH n a y * (K * ‖z‖ ^ (-t) - L) := by ring
      _ ≤ 2 * envH n a x * envH n a y * (-T) := mul_le_mul_of_nonneg_left hT' hhh0
      _ = _ := by ring
  unfold pairWM
  rw [← hz]
  have a1 := le_abs_self (cM n ξ M * (envH n a x - envH n a y) ^ 2 *
      ∑ i, hessG n s z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
  have a2 := le_abs_self (cM n ξ M * (envH n a x * fderiv ℝ (envH n a) x
        (gradient (fun y : E n => ‖y‖ ^ (-s)) z) -
      envH n a y * fderiv ℝ (envH n a) y (gradient (fun y : E n => ‖y‖ ^ (-s)) z)))
  simp only [L] at t3
  set A1 := cM n ξ M * (envH n a x - envH n a y) ^ 2 *
      ∑ i, hessG n s z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  set A3 := cM n ξ M * (envH n a x * fderiv ℝ (envH n a) x
        (gradient (fun y : E n => ‖y‖ ^ (-s)) z) -
      envH n a y * fderiv ℝ (envH n a) y (gradient (fun y : E n => ‖y‖ ^ (-s)) z))
  set HT := 2 * envH n a x * envH n a y * T
  set ez := Real.exp (-(a * ‖x - y‖ / 2))
  set pt := ‖z‖ ^ (-t)
  set ps := ‖z‖ ^ (-s)
  set ps2 := ‖z‖ ^ (-s - 2)
  set Ew := tailW n ξ M z
  linarith [t1, t2, t3, a1, a2]

/-- **`eq:whole-softmax-pair` at finite cutoff** (for all `0 ≤ a ≤ 1`, `M ≥ 1`; `a = 0` is the
constant envelope).  `c, c₁, C` depend only on `n, s, t`. -/
theorem softmaxPair_trunc (hn : 1 ≤ n) {s t ξ : ℝ} (hs : ((n + 1 : ℕ) : ℝ) - 2 < s)
    (hst : s < t) (htd : t < ((n + 1 : ℕ) : ℝ)) (hξ : ξ = 2 + s - t) :
    ∃ c c₁ C : ℝ, 0 < c ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ C ∧
    ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 1 → ∀ x y : E n, x ≠ y →
      (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y)) ≤
        -pairWM n ξ s M a x y := by
  have hξ0 : 0 < ξ := by rw [hξ]; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  set K := cxi n ξ * s * n * (((n + 1 : ℕ) : ℝ) - t) / (((n + 1 : ℕ) : ℝ) + ξ - 1) with hKdef
  have hK : 0 < K := by
    have := cxi_pos hn hξ0 hξ2
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - t := by linarith
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ - 1 := by push_cast; linarith
    have h3 : (0 : ℝ) < n := by linarith
    positivity
  set C₂ := cInf n ξ * (n + 1) * (s * (s + 3)) / 2 + cInf n ξ * s + s * (n + s + 2) * lowC n ξ / 2
    with hC₂def
  have hC₂ : 0 ≤ C₂ := by
    have : 0 ≤ cInf n ξ := (cM_nonneg (n := n) ξ 1).trans (cM_le_cInf hξ0 1)
    have : 0 ≤ lowC n ξ := setIntegral_nonneg Metric.isOpen_ball.measurableSet
      fun k _ => by positivity
    positivity
  -- choose `c₁` with `C₂ c₁^{t−s} ≤ K/4`
  have hlim : Tendsto (fun r : ℝ => C₂ * r ^ (t - s)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (t - s) (Or.inr (by linarith))).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow (by linarith)] at this
    simpa using this.const_mul C₂
  obtain ⟨r, hr, hrpos⟩ : ∃ r : ℝ, C₂ * r ^ (t - s) < K / 4 ∧ 0 < r := by
    have h := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < K / 4))).and
      self_mem_nhdsWithin
    obtain ⟨r, hr1, hr2⟩ := h.exists
    exact ⟨r, hr1, hr2⟩
  set c₁ := min r 1
  have hc₁ : 0 < c₁ := lt_min hrpos one_pos
  refine ⟨K / 4, c₁, C₂ * c₁ ^ (-s), by positivity, hc₁, min_le_right _ _,
    by have := Real.rpow_pos_of_pos hc₁ (-s); positivity, ?_⟩
  intro M a hM ha0 ha1 x y hxy
  have hz0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hzp : 0 < ‖x - y‖ := norm_pos_iff.mpr hz0
  refine le_trans ?_ (neg_pairWM_ge hn hs hst htd hξ hM ha0 ha1 hxy)
  rw [← hKdef, ← hC₂def]
  have hΦ : 0 ≤ Real.exp (a * bracket x) + Real.exp (a * bracket y) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hΦ
  -- compare the brackets
  have hEt : 0 ≤ s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y) := by
    have := tailW_nonneg (n := n) ξ M (x - y)
    have := Real.rpow_pos_of_pos hzp (-s - 2)
    positivity
  suffices key : K / 4 * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C₂ * c₁ ^ (-s) ≤
      Real.exp (-(a * ‖x - y‖ / 2)) * K * ‖x - y‖ ^ (-t) - C₂ * ‖x - y‖ ^ (-s) by linarith
  have hpt : 0 < ‖x - y‖ ^ (-t) := Real.rpow_pos_of_pos hzp _
  have hexp0 : 0 ≤ Real.exp (-(a * ‖x - y‖ / 2)) * K * ‖x - y‖ ^ (-t) := by positivity
  split_ifs with hle
  · -- close pair
    have hz1 : ‖x - y‖ ≤ 1 := hle.trans (min_le_right _ _)
    have hzr : ‖x - y‖ ≤ r := hle.trans (min_le_left _ _)
    have hexp : (1 : ℝ) / 2 ≤ Real.exp (-(a * ‖x - y‖ / 2)) := by
      have := Real.add_one_le_exp (-(a * ‖x - y‖ / 2))
      have : a * ‖x - y‖ ≤ 1 := by nlinarith [norm_nonneg (x - y)]
      linarith
    have hsplit : ‖x - y‖ ^ (-s) = ‖x - y‖ ^ (t - s) * ‖x - y‖ ^ (-t) := by
      rw [← Real.rpow_add hzp]; ring_nf
    have hmono : ‖x - y‖ ^ (t - s) ≤ r ^ (t - s) :=
      Real.rpow_le_rpow hzp.le hzr (by linarith)
    have h1 : C₂ * ‖x - y‖ ^ (-s) ≤ K / 4 * ‖x - y‖ ^ (-t) := by
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hpt.le
      calc C₂ * ‖x - y‖ ^ (t - s) ≤ C₂ * r ^ (t - s) := mul_le_mul_of_nonneg_left hmono hC₂
        _ ≤ K / 4 := hr.le
    have h2 : K / 2 * ‖x - y‖ ^ (-t) ≤ Real.exp (-(a * ‖x - y‖ / 2)) * K * ‖x - y‖ ^ (-t) := by
      have := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ K * ‖x - y‖ ^ (-t))
      linarith
    have : 0 ≤ C₂ * c₁ ^ (-s) := by have := Real.rpow_pos_of_pos hc₁ (-s); positivity
    nlinarith
  · -- far pair
    have hgt : c₁ < ‖x - y‖ := not_le.mp hle
    have h1 : ‖x - y‖ ^ (-s) ≤ c₁ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hc₁ hgt.le (by linarith)
    have := mul_le_mul_of_nonneg_left h1 hC₂
    linarith

end RieszPoincare.WholeTail.Kraichnan
