import RieszPoincare.Providers.EuclidWellCor.Wells
import RieszPoincare.Providers.BoundedProfile.MollifyReference

set_option autoImplicit false

/-!
# The background potential `u = g * e^m` for a log-Lipschitz density (`cor:prescribed`, gap case)

Source: `cor:prescribed` (L1766–L1785), proof L1849–L1885.  For `μ = e^m` with `m`
`L`-Lipschitz and `∫ e^m = 1`, `u = g * μ` (`g = b_{d,s} |·|^{-s}`) satisfies:
* `0 ≤ u ≤ K` (`#K-bound`, via the density sup bound `e^m ≤ e^L/|B₁|`);
* `u(x + v) ≤ e^{L|v|} u(x)`, hence `u` is `LK`-Lipschitz (`|∇(G*μ)| ≤ L(G*μ) ≤ LK`, L1852);
* `D²m ≥ -κ` (distributions) gives `D²u ≥ -max(κ,0) K` (`#convolution-hessian`, L1820–L1847);
* if `m` is differentiable with `[∇m]_α ≤ L` (`0 < α ≤ 1`), then `u` is differentiable with
  `∇u = g * (μ ∇m)` and `[∇u]_α ≤ K (2L + L² e^L)` (L1856–L1872).
-/

open MeasureTheory Metric Set Filter
open scoped ContDiff

namespace RieszPoincare.Providers.CPGap

open RieszPoincare.Providers.EuclidWellCor (rieszPot ballRieszMass rieszPot_add
  integrable_kernel_mul rieszPot_nonneg rieszPot_le continuous_rieszPot rieszPot_second_diff
  hessian_ge_of_second_diff density_second_diff)
open RieszPoincare.Providers.BoundedProfile (densityBound exp_le_densityBound
  integrable_exp_of_integral_eq_one)

variable {d : ℕ}

/-! ### Elementary exponential estimates -/

/-- `|e^a - e^b| ≤ |a - b| e^{|a - b|} e^a`. -/
theorem abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp |a - b| * Real.exp a := by
  have key : |1 - Real.exp (b - a)| ≤ |a - b| * Real.exp |a - b| := by
    rcases le_total 0 (b - a) with h | h
    · have h' : |a - b| = b - a := by rw [abs_sub_comm]; exact abs_of_nonneg h
      have h1 := Real.add_one_le_exp (-(b - a))
      have h3 : 1 ≤ Real.exp (b - a) := Real.one_le_exp h
      rw [abs_of_nonpos (by linarith), h']
      have h4 : Real.exp (b - a) * (-(b - a) + 1) ≤ 1 := by
        calc Real.exp (b - a) * (-(b - a) + 1) ≤ Real.exp (b - a) * Real.exp (-(b - a)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    · have hab : 0 ≤ a - b := by linarith
      have h1 := Real.add_one_le_exp (b - a)
      have h3 : Real.exp (b - a) ≤ 1 := Real.exp_le_one_iff.2 h
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.exp (b - a)), abs_of_nonneg hab]
      have h5 : (1 : ℝ) ≤ Real.exp (a - b) := Real.one_le_exp hab
      calc 1 - Real.exp (b - a) ≤ a - b := by linarith
        _ = (a - b) * 1 := by ring
        _ ≤ (a - b) * Real.exp (a - b) := mul_le_mul_of_nonneg_left h5 hab
  have e : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos a)]
  calc Real.exp a * |1 - Real.exp (b - a)| ≤ Real.exp a * (|a - b| * Real.exp |a - b|) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos a).le
    _ = _ := by ring

/-- For `0 ≤ r ≤ 1` and `α ≤ 1`: `r ≤ r ^ α`. -/
theorem le_rpow_of_le_one {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1) :
    r ≤ r ^ α := by
  rcases hr0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hα.ne']
  · have := Real.rpow_le_rpow_of_exponent_ge h hr1 hα1
    rwa [Real.rpow_one] at this

section Lip

variable {m : OneParticle d → ℝ} {L : ℝ}

theorem abs_sub_le_of_lipschitz (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal m)
    (x y : OneParticle d) : |m x - m y| ≤ L * ‖x - y‖ := by
  have h := hLip.dist_le_mul x y
  rwa [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm] at h

theorem exp_le_exp_mul (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal m) (x y : OneParticle d) :
    Real.exp (m x) ≤ Real.exp (L * ‖x - y‖) * Real.exp (m y) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have := abs_sub_le_of_lipschitz hL hLip x y
  linarith [le_abs_self (m x - m y)]

theorem abs_exp_sub_le (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal m) (x y : OneParticle d) :
    |Real.exp (m x) - Real.exp (m y)| ≤
      L * ‖x - y‖ * Real.exp (L * ‖x - y‖) * Real.exp (m x) := by
  have h1 := abs_exp_sub_exp_le (m x) (m y)
  have h2 := abs_sub_le_of_lipschitz hL hLip x y
  refine h1.trans ?_
  have h3 : Real.exp |m x - m y| ≤ Real.exp (L * ‖x - y‖) := Real.exp_le_exp.2 h2
  have h4 := Real.exp_pos (m x)
  have h5 := Real.exp_pos |m x - m y|
  have h6 := abs_nonneg (m x - m y)
  calc |m x - m y| * Real.exp |m x - m y| * Real.exp (m x)
      ≤ (L * ‖x - y‖) * Real.exp |m x - m y| * Real.exp (m x) := by gcongr
    _ ≤ (L * ‖x - y‖) * Real.exp (L * ‖x - y‖) * Real.exp (m x) := by
        have : 0 ≤ L * ‖x - y‖ := h6.trans h2
        gcongr

theorem norm_fderiv_le (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal m) (z : OneParticle d) :
    ‖fderiv ℝ m z‖ ≤ L := by
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hLip
  rwa [Real.coe_toNNReal L hL] at this

end Lip

/-! ### Lipschitz bound from the multiplicative shift bound -/

theorem lipschitzWith_of_shift {u : OneParticle d → ℝ} {L K : ℝ} (hL : 0 ≤ L)
    (hu0 : ∀ x, 0 ≤ u x) (huK : ∀ x, u x ≤ K)
    (hsh : ∀ x v, u (x + v) ≤ Real.exp (L * ‖v‖) * u x) :
    LipschitzWith (L * K).toNNReal u := by
  have hK : 0 ≤ K := (hu0 0).trans (huK 0)
  have key : ∀ x y, u x - u y ≤ L * K * ‖x - y‖ := by
    intro x y
    have h1 := hsh y (x - y)
    rw [show y + (x - y) = x by abel] at h1
    set r := ‖x - y‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h2 : Real.exp (-(L * r)) * u x ≤ u y := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(L * r))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    have h3 := Real.add_one_le_exp (-(L * r))
    have h4 : (-(L * r) + 1) * u x ≤ Real.exp (-(L * r)) * u x :=
      mul_le_mul_of_nonneg_right h3 (hu0 x)
    have h5 : L * r * u x ≤ L * r * K := mul_le_mul_of_nonneg_left (huK x) (by positivity)
    nlinarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hL hK)]
  refine abs_sub_le_iff.2 ⟨key x y, ?_⟩
  rw [norm_sub_rev]
  exact key y x

/-! ### The potential `u = g * e^m` -/

section Potential

variable {s bds L : ℝ} {m : OneParticle d → ℝ}

/-- The bound `K = b (e^L/|B₁| ∫_{B₁} ‖z‖^{-s} + 1)` on `g * e^m`. -/
noncomputable def potK (d : ℕ) (s bds L : ℝ) : ℝ :=
  bds * (densityBound d L * ballRieszMass d s + 1)

variable (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
  (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal m) (hint : ∫ x, Real.exp (m x) = 1)

include hd hs hsd hb hL hLip hint

omit hs hsd hb in
theorem densityBound_nonneg : 0 ≤ densityBound d L :=
  (Real.exp_pos _).le.trans (exp_le_densityBound (by omega) hL hLip hint 0)

omit hs hsd in
theorem potK_nonneg : 0 ≤ potK d s bds L :=
  mul_nonneg hb.le (add_nonneg (mul_nonneg (densityBound_nonneg hd hL hLip hint)
    (EuclidWellCor.ballRieszMass_nonneg s)) zero_le_one)

omit hsd hb hL hLip hint in
theorem pot_s_pos : 0 < s := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

omit hd hs hsd hL hLip hint in
theorem pot_nonneg (x : OneParticle d) : 0 ≤ rieszPot s bds (fun y => Real.exp (m y)) x :=
  rieszPot_nonneg hb.le (fun _ => (Real.exp_pos _).le) x

theorem pot_le (x : OneParticle d) : rieszPot s bds (fun y => Real.exp (m y)) x ≤ potK d s bds L :=
  rieszPot_le (by omega) (pot_s_pos hd hs).le hsd hb.le
    (Real.continuous_exp.comp hLip.continuous) (fun _ => (Real.exp_pos _).le)
    (exp_le_densityBound (by omega) hL hLip hint) (integrable_exp_of_integral_eq_one hint) hint x

omit hb in
theorem pot_continuous : Continuous (rieszPot s bds (fun y => Real.exp (m y))) :=
  continuous_rieszPot (by omega) (pot_s_pos hd hs) hsd
    (Real.continuous_exp.comp hLip.continuous) (fun _ => (Real.exp_pos _).le)
    (exp_le_densityBound (by omega) hL hLip hint) (integrable_exp_of_integral_eq_one hint)

theorem pot_shift_le (x v : OneParticle d) :
    rieszPot s bds (fun y => Real.exp (m y)) (x + v) ≤
      Real.exp (L * ‖v‖) * rieszPot s bds (fun y => Real.exp (m y)) x := by
  have hμc : Continuous fun y => Real.exp (m y) := Real.continuous_exp.comp hLip.continuous
  have hμi := integrable_exp_of_integral_eq_one hint
  have hs0 := (pot_s_pos hd hs).le
  rw [rieszPot_add, rieszPot, ← integral_const_mul]
  refine integral_mono
    (integrable_kernel_mul (μ := fun y => Real.exp (m (y + v))) (by omega) hs0 hsd hb.le
      (hμc.comp (continuous_id.add continuous_const)) (fun _ => (Real.exp_pos _).le)
      (hμi.comp_add_right v) x)
    ((integrable_kernel_mul (by omega) hs0 hsd hb.le hμc (fun _ => (Real.exp_pos _).le)
      hμi x).const_mul _) (fun y => ?_)
  have h1 := exp_le_exp_mul hL hLip (y + v) y
  rw [add_sub_cancel_left] at h1
  have hk : 0 ≤ bds * ‖x - y‖ ^ (-s) := mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _)
  calc bds * ‖x - y‖ ^ (-s) * Real.exp (m (y + v)) ≤
        bds * ‖x - y‖ ^ (-s) * (Real.exp (L * ‖v‖) * Real.exp (m y)) :=
        mul_le_mul_of_nonneg_left h1 hk
    _ = _ := by ring

/-- `|∇u| ≤ L u ≤ L K`: `u` is `LK`-Lipschitz. -/
theorem pot_lipschitz :
    LipschitzWith (L * potK d s bds L).toNNReal (rieszPot s bds (fun y => Real.exp (m y))) :=
  lipschitzWith_of_shift hL (pot_nonneg hb)
    (pot_le hd hs hsd hb hL hLip hint) (pot_shift_le hd hs hsd hb hL hLip hint)

/-- `#convolution-hessian` for the gap case: `D²m ≥ -κ` gives `D²u ≥ -max(κ,0) K`. -/
theorem pot_hessian {κ : ℝ}
    (hH : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ)
    (φ : OneParticle d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (ξ : OneParticle d) :
    -(max κ 0 * potK d s bds L * ‖ξ‖ ^ 2 * ∫ x, φ x) ≤
      ∫ x, rieszPot s bds (fun y => Real.exp (m y)) x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ := by
  have hmc := hLip.continuous
  have hμc : Continuous fun y => Real.exp (m y) := Real.continuous_exp.comp hmc
  have hμi := integrable_exp_of_integral_eq_one hint
  have hs0 := (pot_s_pos hd hs).le
  have hH' : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, (fun z => -m z) x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ κ * ‖ξ‖ ^ 2 * ∫ x, φ x := by
    intro φ hφ hφs hφ0 ξ
    have h1 := hH φ hφ hφs hφ0 ξ
    have e : ∫ x, (fun z => -m z) x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ =
        -∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ := by
      rw [← integral_neg]; congr 1; funext x; ring
    rw [e]
    linarith
  have hμ2 : ∀ y v : OneParticle d, 2 * Real.exp (m y) - κ * ‖v‖ ^ 2 * Real.exp (m y) ≤
      Real.exp (m (y + v)) + Real.exp (m (y - v)) := by
    intro y v
    have h := density_second_diff (V := fun z => -m z) (Lam := κ) hmc.neg hH' zero_le_one y v
    simpa only [inv_one, one_mul, neg_neg] using h
  set u := rieszPot s bds (fun y => Real.exp (m y)) with hu
  have hu2 : ∀ x v, -(max κ 0 * potK d s bds L * ‖v‖ ^ 2) ≤ u (x + v) + u (x - v) - 2 * u x := by
    intro x v
    have h1 := rieszPot_second_diff (by omega) hs0 hsd hb.le hμc (fun _ => (Real.exp_pos _).le)
      hμi hμ2 x v
    have hux := pot_nonneg (s := s) (m := m) hb x
    have huK := pot_le hd hs hsd hb hL hLip hint x
    have hv := sq_nonneg ‖v‖
    have h2 : κ * ‖v‖ ^ 2 * u x ≤ max κ 0 * ‖v‖ ^ 2 * u x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hv) hux
    have h3 : max κ 0 * ‖v‖ ^ 2 * u x ≤ max κ 0 * ‖v‖ ^ 2 * potK d s bds L :=
      mul_le_mul_of_nonneg_left huK (mul_nonneg (le_max_right _ _) hv)
    have e : max κ 0 * potK d s bds L * ‖v‖ ^ 2 = max κ 0 * ‖v‖ ^ 2 * potK d s bds L := by ring
    rw [e]
    linarith
  exact hessian_ge_of_second_diff (pot_continuous hd hs hsd hL hLip hint) hu2 φ hφ hφs hφ0 ξ

omit hd hs hsd hb hL hLip hint in
/-- Convolution form `u(x) = ∫ g(t) e^{m(x - t)} dt`. -/
theorem pot_eq_conv (x : OneParticle d) :
    rieszPot s bds (fun y => Real.exp (m y)) x = ∫ t, bds * ‖t‖ ^ (-s) * Real.exp (m (x - t)) := by
  unfold rieszPot
  rw [← integral_sub_left_eq_self (fun y => bds * ‖x - y‖ ^ (-s) * Real.exp (m y)) volume x]
  simp only [sub_sub_cancel]

omit hL in
theorem integrable_conv (x : OneParticle d) :
    Integrable fun t => bds * ‖t‖ ^ (-s) * Real.exp (m (x - t)) := by
  have h := (integrable_kernel_mul (μ := fun y => Real.exp (m y)) (by omega)
    (pot_s_pos hd hs).le hsd hb.le (Real.continuous_exp.comp hLip.continuous)
    (fun _ => (Real.exp_pos _).le) (integrable_exp_of_integral_eq_one hint) x).comp_sub_left x
  simpa only [sub_sub_cancel] using h

/-- The candidate gradient `∫ g(t) e^{m(x-t)} ∇m(x - t) dt`. -/
noncomputable def potGrad (s bds : ℝ) (m : OneParticle d → ℝ) (x : OneParticle d) :
    OneParticle d →L[ℝ] ℝ :=
  ∫ t, (bds * ‖t‖ ^ (-s)) • (Real.exp (m (x - t)) • fderiv ℝ m (x - t))

omit hd hs hsd hint in
theorem norm_potGrad_integrand_le (x t : OneParticle d) :
    ‖(bds * ‖t‖ ^ (-s)) • (Real.exp (m (x - t)) • fderiv ℝ m (x - t))‖ ≤
      bds * ‖t‖ ^ (-s) * Real.exp (m (x - t)) * L := by
  have hk : 0 ≤ bds * ‖t‖ ^ (-s) := mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hk, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_le hL hLip _) (mul_nonneg hk (Real.exp_pos _).le)

omit hd hs hsd hb hL hLip hint in
theorem measurable_kernel0 : Measurable fun t : OneParticle d => bds * ‖t‖ ^ (-s) :=
  (continuous_norm.measurable.pow_const _).const_mul bds

theorem integrable_potGrad_integrand (x : OneParticle d) :
    Integrable fun t => (bds * ‖t‖ ^ (-s)) • (Real.exp (m (x - t)) • fderiv ℝ m (x - t)) := by
  refine ((integrable_conv hd hs hsd hb hLip hint x).mul_const L).mono' ?_
    (Eventually.of_forall fun t => norm_potGrad_integrand_le hb hL hLip x t)
  refine (measurable_kernel0).aestronglyMeasurable.smul
    (((Real.continuous_exp.comp (hLip.continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable).smul
      ((measurable_fderiv ℝ m).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)

theorem norm_potGrad_le (x : OneParticle d) :
    ‖potGrad s bds m x‖ ≤ L * potK d s bds L := by
  have h := norm_integral_le_of_norm_le ((integrable_conv hd hs hsd hb hLip hint x).mul_const L)
    (Eventually.of_forall fun t => norm_potGrad_integrand_le hb hL hLip x t)
  rw [integral_mul_const, ← pot_eq_conv] at h
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pot_le hd hs hsd hb hL hLip hint x) hL

/-- Differentiation under the integral: `∇u = g * (e^m ∇m)` for differentiable `m`. -/
theorem pot_hasFDerivAt (hdiff : Differentiable ℝ m) (x₀ : OneParticle d) :
    HasFDerivAt (rieszPot s bds (fun y => Real.exp (m y))) (potGrad s bds m x₀) x₀ := by
  have hconv : rieszPot s bds (fun y => Real.exp (m y)) =
      fun x => ∫ t, bds * ‖t‖ ^ (-s) * Real.exp (m (x - t)) :=
    funext (pot_eq_conv)
  rw [hconv]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (F' := fun x t => (bds * ‖t‖ ^ (-s)) • (Real.exp (m (x - t)) • fderiv ℝ m (x - t)))
    (bound := fun t => bds * ‖t‖ ^ (-s) * Real.exp (m (x₀ - t)) * (Real.exp L * L))
    (Eventually.of_forall fun x => (integrable_conv hd hs hsd hb hLip hint x).aestronglyMeasurable)
    (integrable_conv hd hs hsd hb hLip hint x₀)
    (integrable_potGrad_integrand hd hs hsd hb hL hLip hint x₀).aestronglyMeasurable
    (Eventually.of_forall fun t x hx => ?_)
    ((integrable_conv hd hs hsd hb hLip hint x₀).mul_const _)
    (Eventually.of_forall fun t x _ => ?_)
  · refine (norm_potGrad_integrand_le hb hL hLip x t).trans ?_
    have hk : 0 ≤ bds * ‖t‖ ^ (-s) := mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 := exp_le_exp_mul hL hLip (x - t) (x₀ - t)
    rw [sub_sub_sub_cancel_right] at h1
    have h2 : Real.exp (L * ‖x - x₀‖) ≤ Real.exp L := by
      rw [Real.exp_le_exp]
      have : ‖x - x₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hx
      nlinarith
    have h3 : Real.exp (m (x - t)) ≤ Real.exp L * Real.exp (m (x₀ - t)) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    calc bds * ‖t‖ ^ (-s) * Real.exp (m (x - t)) * L
        ≤ bds * ‖t‖ ^ (-s) * (Real.exp L * Real.exp (m (x₀ - t))) * L := by gcongr
      _ = _ := by ring
  · have h1 : HasFDerivAt (fun y => m (y - t)) (fderiv ℝ m (x - t)) x := by
      have h2 := (hdiff (x - t)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
      simp only [ContinuousLinearMap.comp_id] at h2
      exact h2
    exact h1.exp.const_mul (bds * ‖t‖ ^ (-s))

/-- `[∇u]_α ≤ K (2L + L² e^L)` from `[∇m]_α ≤ L` (`0 < α ≤ 1`). -/
theorem potGrad_holder {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hH : ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α) (x y : OneParticle d) :
    ‖potGrad s bds m x - potGrad s bds m y‖ ≤
      potK d s bds L * (2 * L + L ^ 2 * Real.exp L) * ‖x - y‖ ^ α := by
  set K := potK d s bds L with hKdef
  have hK0 : 0 ≤ K := potK_nonneg hd hb hL hLip hint
  set r := ‖x - y‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hra : 0 ≤ r ^ α := Real.rpow_nonneg hr0 _
  have heL := Real.exp_pos L
  rcases le_or_gt r 1 with hr1 | hr1
  · -- `r ≤ 1`: pointwise Hölder bound of `e^m ∇m`
    have hrr : r ≤ r ^ α := le_rpow_of_le_one hr0 hr1 hα hα1
    have hpt : ∀ t, ‖(bds * ‖t‖ ^ (-s)) • (Real.exp (m (x - t)) • fderiv ℝ m (x - t)) -
        (bds * ‖t‖ ^ (-s)) • (Real.exp (m (y - t)) • fderiv ℝ m (y - t))‖ ≤
        bds * ‖t‖ ^ (-s) * Real.exp (m (x - t)) * ((L + L ^ 2 * Real.exp L) * r ^ α) := by
      intro t
      have hk : 0 ≤ bds * ‖t‖ ^ (-s) := mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hk]
      refine (mul_le_mul_of_nonneg_left ?_ hk).trans_eq (mul_assoc _ _ _).symm
      have hxy : (x - t) - (y - t) = x - y := sub_sub_sub_cancel_right x y t
      have e : Real.exp (m (x - t)) • fderiv ℝ m (x - t) - Real.exp (m (y - t)) • fderiv ℝ m (y - t)
          = Real.exp (m (x - t)) • (fderiv ℝ m (x - t) - fderiv ℝ m (y - t)) +
            (Real.exp (m (x - t)) - Real.exp (m (y - t))) • fderiv ℝ m (y - t) := by
        rw [smul_sub, sub_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      have h1 := hH (x - t) (y - t)
      rw [hxy] at h1
      have h2 := abs_exp_sub_le hL hLip (x - t) (y - t)
      rw [hxy] at h2
      have h3 := norm_fderiv_le hL hLip (y - t)
      have hE := Real.exp_pos (m (x - t))
      have h4 : Real.exp (L * r) ≤ Real.exp L := by
        rw [Real.exp_le_exp]; nlinarith
      have hA : Real.exp (m (x - t)) * ‖fderiv ℝ m (x - t) - fderiv ℝ m (y - t)‖ ≤
          Real.exp (m (x - t)) * (L * r ^ α) := mul_le_mul_of_nonneg_left h1 hE.le
      have hB : |Real.exp (m (x - t)) - Real.exp (m (y - t))| * ‖fderiv ℝ m (y - t)‖ ≤
          (L * r * Real.exp (L * r) * Real.exp (m (x - t))) * L :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      have hC : (L * r * Real.exp (L * r) * Real.exp (m (x - t))) * L ≤
          Real.exp (m (x - t)) * (L ^ 2 * Real.exp L * r ^ α) := by
        have : L * r * Real.exp (L * r) ≤ L * r ^ α * Real.exp L := by
          have := mul_le_mul hrr h4 (Real.exp_pos _).le hra
          nlinarith
        calc (L * r * Real.exp (L * r) * Real.exp (m (x - t))) * L
            ≤ (L * r ^ α * Real.exp L * Real.exp (m (x - t))) * L := by gcongr
          _ = _ := by ring
      calc Real.exp (m (x - t)) * ‖fderiv ℝ m (x - t) - fderiv ℝ m (y - t)‖ +
            |Real.exp (m (x - t)) - Real.exp (m (y - t))| * ‖fderiv ℝ m (y - t)‖
          ≤ Real.exp (m (x - t)) * (L * r ^ α) + Real.exp (m (x - t)) * (L ^ 2 * Real.exp L * r ^ α) := by
            linarith
        _ = _ := by ring
    have hI := norm_integral_le_of_norm_le
      ((integrable_conv hd hs hsd hb hLip hint x).mul_const ((L + L ^ 2 * Real.exp L) * r ^ α))
      (Eventually.of_forall hpt)
    rw [integral_mul_const, ← pot_eq_conv,
      integral_sub (integrable_potGrad_integrand hd hs hsd hb hL hLip hint x)
        (integrable_potGrad_integrand hd hs hsd hb hL hLip hint y)] at hI
    refine hI.trans ?_
    have hux := pot_le hd hs hsd hb hL hLip hint x
    have h0 : 0 ≤ (L + L ^ 2 * Real.exp L) * r ^ α := by positivity
    calc rieszPot s bds (fun y => Real.exp (m y)) x * ((L + L ^ 2 * Real.exp L) * r ^ α)
        ≤ K * ((L + L ^ 2 * Real.exp L) * r ^ α) := mul_le_mul_of_nonneg_right hux h0
      _ ≤ K * (2 * L + L ^ 2 * Real.exp L) * r ^ α := by
        have : K * L * r ^ α ≥ 0 := by positivity
        nlinarith
  · -- `r > 1`: `‖∇u‖ ≤ LK` on both sides
    have hra1 : 1 ≤ r ^ α := Real.one_le_rpow hr1.le hα.le
    have h1 := norm_potGrad_le hd hs hsd hb hL hLip hint x
    have h2 := norm_potGrad_le hd hs hsd hb hL hLip hint y
    have h3 := norm_sub_le (potGrad s bds m x) (potGrad s bds m y)
    have h4 : 0 ≤ K * (L ^ 2 * Real.exp L) := by positivity
    have h5 : 2 * (L * K) ≤ 2 * (L * K) * r ^ α := by
      have : 0 ≤ 2 * (L * K) := by positivity
      nlinarith
    have h6 : 0 ≤ K * (L ^ 2 * Real.exp L) * r ^ α := by positivity
    nlinarith

end Potential

end RieszPoincare.Providers.CPGap
