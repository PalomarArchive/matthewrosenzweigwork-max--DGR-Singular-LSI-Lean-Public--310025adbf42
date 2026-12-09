module

public import Mathlib
public import UniformLSI.Lib.Mobile.Chart

/-!
# Euclidean Newton potential and its heat-regularised radial flux

Node `ext:newton-radial-flux`. `newtonHeat` is the heat representation `Φ_τ = a ∫_τ^∞ γ_t dt`
of `e^{τΔ}Φ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace UniformLSI.Lib.Mobile

noncomputable section

def newtonConst (d : ℕ) (a : ℝ) : ℝ :=
  a * Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.pi ^ ((d : ℝ) / 2))

def newtonPot (d : ℕ) (a : ℝ) (y : Eucl d) : ℝ :=
  newtonConst d a * ‖y‖ ^ (-((d : ℝ) - 2))

def gaussE (d : ℕ) (t : ℝ) (y : Eucl d) : ℝ :=
  (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) * Real.exp (-(‖y‖ ^ 2 / (4 * t)))

/-- The heat representation of `e^{τΔ}Φ`: `Φ_τ = a ∫_τ^∞ γ_t dt` for `τ > 0`, and `Φ` itself
otherwise. No convolution identity is claimed. -/
def newtonHeat (d : ℕ) (a τ : ℝ) (y : Eucl d) : ℝ :=
  if 0 < τ then a * ∫ t in Set.Ioi τ, gaussE d t y else newtonPot d a y

def gaussMass (d : ℕ) (τ r : ℝ) : ℝ := ∫ z in Metric.ball (0 : Eucl d) r, gaussE d τ z

/-! ### The scalar family `J α (s) = ∫_τ^∞ t^{-α} e^{-s/(4t)} dt` -/

def Jt (τ α s : ℝ) : ℝ := ∫ t in Ioi τ, t ^ (-α) * Real.exp (-(s / (4 * t)))

theorem exp_le_of_ge {τ t s : ℝ} (hτ : 0 < τ) (ht : τ ≤ t) :
    Real.exp (-(s / (4 * t))) ≤ Real.exp (|s| / (4 * τ)) := by
  refine Real.exp_le_exp.mpr ?_
  have h4t : 0 < 4 * t := by linarith
  have h4τ : 0 < 4 * τ := by linarith
  calc -(s / (4 * t)) ≤ |s| / (4 * t) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs s) h4t.le
    _ ≤ |s| / (4 * τ) := div_le_div_of_nonneg_left (abs_nonneg s) h4τ (by linarith)

theorem continuousOn_integrand {τ α s : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun t : ℝ => t ^ (-α) * Real.exp (-(s / (4 * t)))) (Ioi τ) := by
  refine ContinuousOn.mul ?_ ?_
  · intro t ht
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by
      have : τ < t := ht; linarith))).continuousWithinAt
  · refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id) ?_)
    intro t ht
    have htpos : 0 < t := lt_trans hτ ht
    positivity

theorem integrableOn_rpow_Ioi {τ α : ℝ} (hτ : 0 < τ) (hα : 1 < α) :
    IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioi τ) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) hτ

theorem integrableOn_integrand {τ α : ℝ} (s : ℝ) (hτ : 0 < τ) (hα : 1 < α) :
    IntegrableOn (fun t : ℝ => t ^ (-α) * Real.exp (-(s / (4 * t)))) (Ioi τ) := by
  refine Integrable.mono' ((integrableOn_rpow_Ioi hτ hα).mul_const (Real.exp (|s| / (4 * τ))))
    ((continuousOn_integrand hτ).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : τ < t := ht
  have htpos : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (exp_le_of_ge hτ ht'.le) (Real.rpow_pos_of_pos htpos _).le

theorem rpow_aux {α t : ℝ} (ht : 0 < t) :
    t ^ (-α) * (1 / (4 * t)) = (1 / 4) * t ^ (-(α + 1)) := by
  rw [neg_add, Real.rpow_add ht, Real.rpow_neg_one]
  field_simp

theorem continuousOn_inv4t {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun t : ℝ => -(1 / (4 * t))) (Ioi τ) := by
  refine ContinuousOn.neg (ContinuousOn.div continuousOn_const
    (continuousOn_const.mul continuousOn_id) ?_)
  intro t ht
  have htpos : 0 < t := lt_trans hτ ht
  positivity

theorem hasDerivAt_Jt {τ α : ℝ} (hτ : 0 < τ) (hα : 1 < α) (s : ℝ) :
    HasDerivAt (Jt τ α) (-(1 / 4) * Jt τ (α + 1) s) s := by
  have hint : ∫ t in Ioi τ, (t ^ (-α) * Real.exp (-(s / (4 * t)))) * (-(1 / (4 * t))) =
      -(1 / 4) * Jt τ (α + 1) s := by
    unfold Jt
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := lt_trans hτ ht
    have := rpow_aux (α := α) htpos
    calc t ^ (-α) * Real.exp (-(s / (4 * t))) * -(1 / (4 * t))
        = -(Real.exp (-(s / (4 * t))) * (t ^ (-α) * (1 / (4 * t)))) := by ring
      _ = _ := by rw [this]; ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi τ))
    (F := fun s t => t ^ (-α) * Real.exp (-(s / (4 * t))))
    (F' := fun s t => (t ^ (-α) * Real.exp (-(s / (4 * t)))) * (-(1 / (4 * t))))
    (x₀ := s) (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun x => (continuousOn_integrand hτ).aestronglyMeasurable
      measurableSet_Ioi)
    (integrableOn_integrand s hτ hα)
    (((continuousOn_integrand hτ).mul (continuousOn_inv4t hτ)).aestronglyMeasurable
      measurableSet_Ioi)
    (bound := fun t => (1 / 4) * t ^ (-(α + 1)) * Real.exp ((|s| + 1) / (4 * τ)))
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      intro x hx
      have htpos : 0 < t := lt_trans hτ ht
      have hx' : |x| ≤ |s| + 1 := by
        have : |x - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have h2 : |x| ≤ |s| + |x - s| := by
          calc |x| = |s + (x - s)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith
      have hE : Real.exp (-(x / (4 * t))) ≤ Real.exp ((|s| + 1) / (4 * τ)) :=
        (exp_le_of_ge hτ ht.le).trans (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right hx' (by linarith)))
      have h1 : ‖(t ^ (-α) * Real.exp (-(x / (4 * t)))) * (-(1 / (4 * t)))‖ =
          (1 / 4) * t ^ (-(α + 1)) * Real.exp (-(x / (4 * t))) := by
        rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos htpos _), abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * t))]
        have := rpow_aux (α := α) htpos
        calc t ^ (-α) * Real.exp (-(x / (4 * t))) * (1 / (4 * t))
            = Real.exp (-(x / (4 * t))) * (t ^ (-α) * (1 / (4 * t))) := by ring
          _ = _ := by rw [this]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hE (by positivity))
    (((integrableOn_rpow_Ioi hτ (by linarith : 1 < α + 1)).const_mul (1 / 4)).mul_const _)
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      intro x _
      have htpos : 0 < t := lt_trans hτ ht
      have h : HasDerivAt (fun y : ℝ => t ^ (-α) * Real.exp (-(y / (4 * t))))
          (t ^ (-α) * (Real.exp (-(x / (4 * t))) * -(1 / (4 * t)))) x :=
        ((hasDerivAt_id x).div_const (4 * t)).neg.exp.const_mul (t ^ (-α))
      exact h.congr_deriv (by ring))
  rw [← hint]
  exact key.2

theorem contDiff_Jt {τ : ℝ} (hτ : 0 < τ) (k : ℕ) : ∀ α : ℝ, 1 < α → ContDiff ℝ k (Jt τ α) := by
  induction k with
  | zero =>
    intro α hα
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_Jt hτ hα s).continuousAt)
  | succ k ih =>
    intro α hα
    have e : ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_Jt hτ hα s).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have : deriv (Jt τ α) = fun s => -(1 / 4) * Jt τ (α + 1) s :=
      funext fun s => (hasDerivAt_Jt hτ hα s).deriv
    rw [this]
    exact contDiff_const.mul (ih (α + 1) (by linarith))

theorem Jt_ibp {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) (s : ℝ) :
    α * Jt τ (α + 1) s - (s / 4) * Jt τ (α + 1 + 1) s = τ ^ (-α) * Real.exp (-(s / (4 * τ))) := by
  set f : ℝ → ℝ := fun t => t ^ (-α) * Real.exp (-(s / (4 * t))) with hf
  set f' : ℝ → ℝ := fun t => t ^ (-(α + 1)) * Real.exp (-(s / (4 * t))) * (-α) +
      (s / 4) * (t ^ (-(α + 1 + 1)) * Real.exp (-(s / (4 * t)))) with hf'
  have hderiv : ∀ t ∈ Ioi τ, HasDerivAt f (f' t) t := by
    intro t ht
    have htpos : 0 < t := lt_trans hτ ht
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-α)) (-α * t ^ (-α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(s / (4 * t))))
        (Real.exp (-(s / (4 * t))) * (s / 4 * (t ^ 2)⁻¹)) t := by
      have h3 : HasDerivAt (fun t : ℝ => 4 * t) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
      have h4 : HasDerivAt (fun t : ℝ => Real.exp (-(s / (4 * t))))
          (Real.exp (-(s / (4 * t))) * -((0 * (4 * t) - s * 4) / (4 * t) ^ 2)) t :=
        ((hasDerivAt_const t s).div h3 (by positivity)).neg.exp
      exact h4.congr_deriv (by field_simp; ring)
    have h5 := h1.mul h2
    refine h5.congr_deriv ?_
    have e1 : t ^ (-(α + 1)) = t ^ (-α - 1) := by ring_nf
    have e2 : t ^ (-(α + 1 + 1)) = t ^ (-α) * (t ^ 2)⁻¹ := by
      rw [show -(α + 1 + 1) = (-α) + (-2) by ring, Real.rpow_add htpos]
      congr 1
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [hf']
    rw [e1, e2]
    ring
  have hint1 := integrableOn_integrand s hτ (by linarith : 1 < α + 1)
  have hint2 := integrableOn_integrand s hτ (by linarith : 1 < α + 1 + 1)
  have hf'int : IntegrableOn f' (Ioi τ) := by
    refine (hint1.mul_const (-α)).add (hint2.const_mul (s / 4))
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t ^ (-α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    have hb : ∀ᶠ t in atTop, ‖Real.exp (-(s / (4 * t)))‖ ≤ Real.exp (|s| / (4 * τ)) := by
      filter_upwards [Ioi_mem_atTop τ] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_le_of_ge hτ ht.le
    have := h0.zero_mul_isBoundedUnder_le
      (g := fun t : ℝ => Real.exp (-(s / (4 * t))))
      ⟨Real.exp (|s| / (4 * τ)), Filter.eventually_map.mpr hb⟩
    simpa [hf] using this
  have hcont : ContinuousWithinAt f (Ici τ) τ := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl hτ.ne')) ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    refine ContinuousAt.neg (ContinuousAt.div continuousAt_const
      (continuousAt_const.mul continuousAt_id) (by positivity))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'int hlim
  have hsplit : ∫ t in Ioi τ, f' t = (-α) * Jt τ (α + 1) s + (s / 4) * Jt τ (α + 1 + 1) s := by
    unfold Jt
    rw [hf']
    simp only
    rw [integral_add (hint1.mul_const (-α)) (hint2.const_mul (s / 4)), integral_mul_const,
      integral_const_mul]
    ring
  rw [hsplit] at hftc
  simp only [hf] at hftc
  linarith

/-! ### Representation of `newtonHeat` through `Jt` and its derivatives -/

def gC (d : ℕ) : ℝ := (4 * Real.pi) ^ (-((d : ℝ) / 2))

theorem gaussE_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (y : Eucl d) :
    gaussE d t y = gC d * (t ^ (-((d : ℝ) / 2)) * Real.exp (-(‖y‖ ^ 2 / (4 * t)))) := by
  unfold gaussE gC
  rw [Real.mul_rpow (by positivity) ht.le]
  ring

theorem newtonHeat_eq {d : ℕ} (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : Eucl d) :
    newtonHeat d a τ y = a * gC d * Jt τ ((d : ℝ) / 2) (‖y‖ ^ 2) := by
  simp only [newtonHeat, hτ, ↓reduceIte]
  unfold Jt
  have : ∫ t in Ioi τ, gaussE d t y =
      ∫ t in Ioi τ, gC d * (t ^ (-((d : ℝ) / 2)) * Real.exp (-(‖y‖ ^ 2 / (4 * t)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => gaussE_eq (lt_trans hτ ht) y
  rw [this, integral_const_mul]
  ring

theorem one_lt_half {d : ℕ} (hd : 3 ≤ d) : 1 < (d : ℝ) / 2 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem newtonHeat_contDiff (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ ∞ (newtonHeat d a τ) := by
  have h : newtonHeat d a τ = fun y => a * gC d * Jt τ ((d : ℝ) / 2) (‖y‖ ^ 2) :=
    funext fun y => newtonHeat_eq a hτ y
  rw [h]
  refine contDiff_const.mul ?_
  refine (contDiff_infty.mpr fun k => contDiff_Jt hτ k _ (one_lt_half hd)).comp ?_
  exact contDiff_norm_sq ℝ

theorem hasFDerivAt_norm_rpow {d : ℕ} (p : ℝ) {y : Eucl d} (hy : y ≠ 0) :
    HasFDerivAt (fun y : Eucl d => ‖y‖ ^ p) ((p * ‖y‖ ^ (p - 2)) • innerSL ℝ y) y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have e : ∀ q : ℝ, ∀ z : Eucl d, ‖z‖ ^ q = (‖z‖ ^ 2) ^ (q / 2) := by
    intro q z
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
    norm_num
    congr 1; ring
  have hd := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.rpow_const (p := p / 2) (Or.inl (by positivity))
  have h2 : (fun z : Eucl d => ‖z‖ ^ p) = fun z => (‖z‖ ^ 2) ^ (p / 2) := funext (e p)
  rw [h2]
  refine hd.congr_fderiv ?_
  have e3 : (‖y‖ ^ 2) ^ (p / 2 - 1) = ‖y‖ ^ (p - 2) := by
    rw [e (p - 2) y]; congr 1; ring
  rw [e3]
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_newtonHeat {d : ℕ} (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : Eucl d) :
    HasFDerivAt (newtonHeat d a τ)
      (-(a * gC d / 2 * Jt τ ((d : ℝ) / 2 + 1) (‖y‖ ^ 2)) • innerSL ℝ y) y := by
  have h1 := (hasDerivAt_Jt hτ (one_lt_half hd) (‖y‖ ^ 2)).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h2 := h1.const_mul (a * gC d)
  have e : newtonHeat d a τ = fun x => a * gC d * (Jt τ ((d : ℝ) / 2) ∘ fun x : Eucl d => ‖x‖ ^ 2) x :=
    funext fun x => newtonHeat_eq a hτ x
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

theorem fderiv_newtonHeat {d : ℕ} (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : Eucl d) :
    fderiv ℝ (newtonHeat d a τ) y =
      -(a * gC d / 2 * Jt τ ((d : ℝ) / 2 + 1) (‖y‖ ^ 2)) • innerSL ℝ y :=
  (hasFDerivAt_newtonHeat hd a hτ y).fderiv

theorem hasFDerivAt_newtonPot {d : ℕ} (a : ℝ) {y : Eucl d} (hy : y ≠ 0) :
    HasFDerivAt (newtonPot d a)
      (-(newtonConst d a * ((d : ℝ) - 2) * ‖y‖ ^ (-(d : ℝ))) • innerSL ℝ y) y := by
  have h := (hasFDerivAt_norm_rpow (-((d : ℝ) - 2)) hy).const_mul (newtonConst d a)
  refine h.congr_fderiv ?_
  have e : -((d : ℝ) - 2) - 2 = -(d : ℝ) := by ring
  rw [e]
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

theorem fderiv_newtonPot {d : ℕ} (a : ℝ) {y : Eucl d} (hy : y ≠ 0) :
    fderiv ℝ (newtonPot d a) y =
      -(newtonConst d a * ((d : ℝ) - 2) * ‖y‖ ^ (-(d : ℝ))) • innerSL ℝ y :=
  (hasFDerivAt_newtonPot a hy).fderiv

theorem newton_hessian (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {y : Eucl d} (hy : y ≠ 0) (u v : Eucl d) :
    fderiv ℝ (fderiv ℝ (newtonPot d a)) y u v =
      newtonConst d a * ((d : ℝ) - 2) * ‖y‖ ^ (-(d : ℝ)) *
        ((d : ℝ) * (⟪y, u⟫ * ⟪y, v⟫) / ‖y‖ ^ 2 - ⟪u, v⟫) := by
  have _ := hd
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hev : fderiv ℝ (newtonPot d a) =ᶠ[𝓝 y] fun z : Eucl d =>
      (-(newtonConst d a * ((d : ℝ) - 2) * ‖z‖ ^ (-(d : ℝ)))) • innerSL ℝ z := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz using fderiv_newtonPot a hz
  rw [hev.fderiv_eq]
  have hk := (hasFDerivAt_norm_rpow (-(d : ℝ)) hy).const_mul (-(newtonConst d a * ((d : ℝ) - 2)))
  have hi : HasFDerivAt (fun z : Eucl d => innerSL ℝ z) (innerSL ℝ) y := (innerSL ℝ).hasFDerivAt
  have hs := hk.smul hi
  have e : (fun z : Eucl d => (-(newtonConst d a * ((d : ℝ) - 2)) * ‖z‖ ^ (-(d : ℝ))) • innerSL ℝ z) =
      fun z : Eucl d => (-(newtonConst d a * ((d : ℝ) - 2) * ‖z‖ ^ (-(d : ℝ)))) • innerSL ℝ z := by
    funext z; congr 1; ring
  have h3 : fderiv ℝ (fun z : Eucl d =>
      (-(newtonConst d a * ((d : ℝ) - 2)) * ‖z‖ ^ (-(d : ℝ))) • innerSL ℝ z) y = _ := hs.fderiv
  rw [← e, h3]
  have e2 : ‖y‖ ^ (-(d : ℝ) - 2) = ‖y‖ ^ (-(d : ℝ)) / ‖y‖ ^ 2 := by
    rw [Real.rpow_sub hn, Real.rpow_two]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [show ((innerSL ℝ) u) v = ⟪u, v⟫ from rfl, e2]
  field_simp
  ring

/-! ### Gaussian mass in polar coordinates and the Newton constant -/

def gS (d : ℕ) (τ r : ℝ) : ℝ := (4 * Real.pi * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(r ^ 2 / (4 * τ)))

theorem gaussE_eq_gS {d : ℕ} (τ : ℝ) (z : Eucl d) : gaussE d τ z = gS d τ ‖z‖ := rfl

def ballVol (d : ℕ) : ℝ := (volume : Measure (Eucl d)).real (Metric.ball 0 1)

theorem ballVol_eq {d : ℕ} (hd : 1 ≤ d) :
    ballVol d = Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  unfold ballVol Measure.real
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal]
  exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (Real.Gamma_pos_of_pos (by positivity)).le

theorem newton_const_identity {d : ℕ} (hd : 3 ≤ d) (a : ℝ) :
    newtonConst d a * ((d : ℝ) - 2) * d * ballVol d = a := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [ballVol_eq (by omega)]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : Real.Gamma ((d : ℝ) / 2 + 1) =
      ((d : ℝ) / 2) * (((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2 - 1)) := by
    rw [Real.Gamma_add_one (by linarith), show (d : ℝ) / 2 = ((d : ℝ) / 2 - 1) + 1 by ring,
      Real.Gamma_add_one (by linarith)]
    ring_nf
  have h2 : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  unfold newtonConst
  rw [h1, h2]
  have hne : ((d : ℝ) / 2 - 1) ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hd2' : -2 + (d : ℝ) ≠ 0 := by linarith
  generalize Real.Gamma ((d : ℝ) / 2 - 1) = G at hG ⊢
  generalize Real.pi ^ ((d : ℝ) / 2) = P at hpi ⊢
  have hG' : G ≠ 0 := hG.ne'
  have hP' : P ≠ 0 := hpi.ne'
  field_simp
  ring

theorem gaussMass_polar {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    gaussMass d τ r = d * ballVol d * ∫ s in (0 : ℝ)..r, s ^ (d - 1) * gS d τ s := by
  have h1 : gaussMass d τ r = ∫ z : Eucl d, (Iio r).indicator (gS d τ) ‖z‖ := by
    unfold gaussMass
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : ‖z‖ < r
    · simp [Metric.mem_ball, hz, gaussE_eq_gS]
    · simp [Metric.mem_ball, hz]
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [h1, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (Iio r).indicator (gS d τ) y =
      ∫ s in (0 : ℝ)..r, s ^ (d - 1) * gS d τ s := by
    have : ∀ y : ℝ, y ^ (d - 1) • (Iio r).indicator (gS d τ) y =
        (Iio r).indicator (fun y => y ^ (d - 1) * gS d τ y) y := by
      intro y
      by_cases hy : y < r <;> simp [hy]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
  rw [h2]
  simp only [nsmul_eq_mul, smul_eq_mul, ballVol]
  ring

theorem gS_eq {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    gS d τ x = gC d * (τ ^ (-((d : ℝ) / 2)) * Real.exp (-(x ^ 2 / (4 * τ)))) := by
  unfold gS gC
  rw [Real.mul_rpow (by positivity) hτ.le]
  ring

theorem continuous_gS (d : ℕ) (τ : ℝ) : Continuous (gS d τ) := by
  unfold gS
  fun_prop

theorem flux_scalar {d : ℕ} (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (hr : 0 ≤ r) :
    (a * gC d / 2) * Jt τ ((d : ℝ) / 2 + 1) (r ^ 2) * r ^ d =
      newtonConst d a * ((d : ℝ) - 2) * gaussMass d τ r := by
  have hα1 : 1 < (d : ℝ) / 2 := one_lt_half hd
  have hdα : (d : ℝ) = 2 * ((d : ℝ) / 2) := by ring
  have hc := newton_const_identity hd a
  have hcont : Continuous fun s : ℝ => s ^ (d - 1) * gS d τ s :=
    (continuous_pow _).mul (continuous_gS d τ)
  set A : ℝ → ℝ := fun x => (a * gC d / 2) * Jt τ ((d : ℝ) / 2 + 1) (x ^ 2) * x ^ d with hA
  set R : ℝ → ℝ := fun x => newtonConst d a * ((d : ℝ) - 2) *
    (d * ballVol d * ∫ s in (0 : ℝ)..x, s ^ (d - 1) * gS d τ s) with hR
  have hAd : ∀ x, HasDerivAt A (a * x ^ (d - 1) * gS d τ x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Jt τ ((d : ℝ) / 2 + 1) (x ^ 2))
        (-(1 / 4) * Jt τ ((d : ℝ) / 2 + 1 + 1) (x ^ 2) * (2 * x)) x := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      refine ((hasDerivAt_Jt hτ (by linarith : 1 < (d : ℝ) / 2 + 1) (x ^ 2)).comp x hsq).congr_deriv ?_
      ring_nf
    have h2 : HasDerivAt (fun x : ℝ => x ^ d) ((d : ℝ) * x ^ (d - 1)) x := hasDerivAt_pow d x
    have h3 := (h1.const_mul (a * gC d / 2)).mul h2
    refine h3.congr_deriv ?_
    have hib := Jt_ibp hτ (by linarith : 0 < (d : ℝ) / 2) (x ^ 2)
    have hxd : x ^ d = x * x ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [gS_eq hτ x, ← hib, hxd]
    nth_rewrite 2 [hdα]
    ring_nf
  have hRd : ∀ x, HasDerivAt R (a * x ^ (d - 1) * gS d τ x) x := by
    intro x
    have h1 := (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
    have h2 := (h1.const_mul ((d : ℝ) * ballVol d)).const_mul (newtonConst d a * ((d : ℝ) - 2))
    refine h2.congr_deriv ?_
    calc newtonConst d a * ((d : ℝ) - 2) * (↑d * ballVol d * (x ^ (d - 1) * gS d τ x))
        = (newtonConst d a * ((d : ℝ) - 2) * d * ballVol d) * (x ^ (d - 1) * gS d τ x) := by ring
      _ = _ := by rw [hc]; ring
  have hD : ∀ x, HasDerivAt (fun x => A x - R x) 0 x := fun x =>
    ((hAd x).sub (hRd x)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (f := fun x => A x - R x)
    (fun x => (hD x).differentiableAt) (fun x => (hD x).deriv) r 0
  have hA0 : A 0 = 0 := by
    simp only [hA]
    have : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
    rw [this, mul_zero]
  have hR0 : R 0 = 0 := by simp [hR]
  simp only [hA0, hR0, sub_zero] at hconst
  have hAR : A r = R r := by linarith
  have hpol := gaussMass_polar (by omega : 1 ≤ d) τ hr
  simp only [hA, hR] at hAR
  rw [hAR, hpol]

theorem rpow_neg_nat {r : ℝ} (hr : 0 ≤ r) (d : ℕ) : r ^ (-(d : ℝ)) = (r ^ d)⁻¹ := by
  rw [Real.rpow_neg hr, Real.rpow_natCast]

theorem newton_radial_flux (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) {y : Eucl d}
    (hy : y ≠ 0) :
    fderiv ℝ (newtonHeat d a τ) y = gaussMass d τ ‖y‖ • fderiv ℝ (newtonPot d a) y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hs := flux_scalar hd a hτ ‖y‖ hn.le
  rw [fderiv_newtonHeat hd a hτ, fderiv_newtonPot a hy, smul_smul]
  congr 1
  rw [rpow_neg_nat hn.le]
  have hpos : 0 < ‖y‖ ^ d := pow_pos hn d
  generalize Jt τ ((d : ℝ) / 2 + 1) (‖y‖ ^ 2) = J at hs ⊢
  field_simp
  linarith

theorem hasDerivAt_gaussMass {d : ℕ} (hd : 3 ≤ d) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (gaussMass d τ) ((d : ℝ) * ballVol d * (r ^ (d - 1) * gS d τ r)) r := by
  have hcont : Continuous fun s : ℝ => s ^ (d - 1) * gS d τ s :=
    (continuous_pow _).mul (continuous_gS d τ)
  have h1 := ((hcont.integral_hasStrictDerivAt 0 r).hasDerivAt).const_mul ((d : ℝ) * ballVol d)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact gaussMass_polar (by omega) τ (le_of_lt hx)

theorem newton_pair_hessian (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) {y : Eucl d}
    (hy : y ≠ 0) (u v : Eucl d) :
    fderiv ℝ (fderiv ℝ (newtonHeat d a τ)) y u v =
      gaussMass d τ ‖y‖ * fderiv ℝ (fderiv ℝ (newtonPot d a)) y u v -
        a * gaussE d τ y * (⟪y, u⟫ * ⟪y, v⟫ / ‖y‖ ^ 2) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hc := newton_const_identity hd a
  rw [newton_hessian d hd a hy u v]
  have hev : fderiv ℝ (newtonHeat d a τ) =ᶠ[𝓝 y] fun z : Eucl d =>
      (gaussMass d τ ‖z‖ * (-(newtonConst d a * ((d : ℝ) - 2)) * ‖z‖ ^ (-(d : ℝ)))) •
        innerSL ℝ z := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    rw [newton_radial_flux d hd a hτ hz, fderiv_newtonPot a hz, smul_smul]
    congr 1; ring
  rw [hev.fderiv_eq]
  have hnorm : HasFDerivAt (fun z : Eucl d => ‖z‖) ((1 * ‖y‖ ^ ((1 : ℝ) - 2)) • innerSL ℝ y) y := by
    have := hasFDerivAt_norm_rpow (1 : ℝ) hy
    simpa only [Real.rpow_one] using this
  have hMn := (hasDerivAt_gaussMass hd τ hn).comp_hasFDerivAt y hnorm
  have hk := (hasFDerivAt_norm_rpow (-(d : ℝ)) hy).const_mul (-(newtonConst d a * ((d : ℝ) - 2)))
  have hm := hMn.mul hk
  have hi : HasFDerivAt (fun z : Eucl d => innerSL ℝ z) (innerSL ℝ) y := (innerSL ℝ).hasFDerivAt
  have hs := hm.smul hi
  have h3 : fderiv ℝ (fun z : Eucl d => (gaussMass d τ ‖z‖ *
      (-(newtonConst d a * ((d : ℝ) - 2)) * ‖z‖ ^ (-(d : ℝ)))) • innerSL ℝ z) y = _ := hs.fderiv
  rw [h3]
  have e1 : ‖y‖ ^ ((1 : ℝ) - 2) = ‖y‖⁻¹ := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  have e2 : ‖y‖ ^ (-(d : ℝ) - 2) = (‖y‖ ^ d)⁻¹ / ‖y‖ ^ 2 := by
    rw [Real.rpow_sub hn, Real.rpow_two, rpow_neg_nat hn.le]
  have e3 : ‖y‖ ^ (-(d : ℝ)) = (‖y‖ ^ d)⁻¹ := rpow_neg_nat hn.le d
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, Function.comp_apply, Pi.mul_apply]
  rw [show ((innerSL ℝ) u) v = ⟪u, v⟫ from rfl, e1, e2, e3,
    show gaussE d τ y = gS d τ ‖y‖ from rfl]
  have hpow : ‖y‖ ^ d = ‖y‖ * ‖y‖ ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < ‖y‖ ^ (d - 1) := pow_pos hn _
  have ha : a = newtonConst d a * ((d : ℝ) - 2) * d * ballVol d := hc.symm
  generalize gaussMass d τ ‖y‖ = M
  generalize gS d τ ‖y‖ = G
  generalize ballVol d = V at ha
  generalize newtonConst d a = c at ha ⊢
  generalize ⟪y, u⟫ = p
  generalize ⟪y, v⟫ = q
  generalize ⟪u, v⟫ = w
  rw [hpow]
  have : a = c * ((d : ℝ) - 2) * d * V := ha
  rw [this]
  field_simp
  ring

theorem gaussE_smul {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : Eucl d) :
    gaussE d τ (Real.sqrt τ • x) = ((Real.sqrt τ) ^ d)⁻¹ * gaussE d 1 x := by
  have hR : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hRd : (Real.sqrt τ) ^ d = τ ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; congr 1; ring
  have hexp : (Real.sqrt τ * ‖x‖) ^ 2 / (4 * τ) = ‖x‖ ^ 2 / (4 * 1) := by
    rw [mul_pow, Real.sq_sqrt hτ.le]; field_simp
  unfold gaussE
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hexp, hRd, Real.mul_rpow (by positivity) hτ.le,
    Real.rpow_neg hτ.le]
  simp only [mul_one]
  ring

theorem gaussMass_scale {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    gaussMass d τ r = gaussMass d 1 (r / Real.sqrt τ) := by
  have hR : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  unfold gaussMass
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  have h := Measure.integral_comp_smul (volume : Measure (Eucl d))
    ((Metric.ball (0 : Eucl d) r).indicator (gaussE d τ)) (Real.sqrt τ)
  rw [finrank_euclideanSpace_fin] at h
  have hpt : ∀ x : Eucl d, (Metric.ball (0 : Eucl d) r).indicator (gaussE d τ) (Real.sqrt τ • x) =
      ((Real.sqrt τ) ^ d)⁻¹ *
        (Metric.ball (0 : Eucl d) (r / Real.sqrt τ)).indicator (gaussE d 1) x := by
    intro x
    have hiff : Real.sqrt τ • x ∈ Metric.ball (0 : Eucl d) r ↔
        x ∈ Metric.ball (0 : Eucl d) (r / Real.sqrt τ) := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      rw [lt_div_iff₀ hR, mul_comm]
    by_cases hx : x ∈ Metric.ball (0 : Eucl d) (r / Real.sqrt τ)
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx, gaussE_smul hτ]
    · rw [Set.indicator_of_notMem (fun h => hx (hiff.mp h)), Set.indicator_of_notMem hx, mul_zero]
  simp_rw [hpt] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.mpr (pow_pos hR d)), smul_eq_mul] at h
  have hpos : 0 < ((Real.sqrt τ) ^ d)⁻¹ := inv_pos.mpr (pow_pos hR d)
  exact (mul_left_cancel₀ hpos.ne' h).symm

theorem gaussE_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Eucl d) : 0 ≤ gaussE d t z :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem continuous_gaussE (d : ℕ) (t : ℝ) : Continuous (gaussE d t : Eucl d → ℝ) := by
  unfold gaussE
  fun_prop

theorem integral_gaussE_one (d : ℕ) (hd : 1 ≤ d) : ∫ z : Eucl d, gaussE d 1 z = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Eucl d) (b := 1 / 4) (by norm_num)
  have e : ∀ z : Eucl d, gaussE d 1 z = (4 * Real.pi) ^ (-((d : ℝ) / 2)) *
      Real.exp (-(1 / 4) * ‖z‖ ^ 2) := by
    intro z
    unfold gaussE
    simp only [mul_one]
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul, h, finrank_euclideanSpace_fin, show Real.pi / (1 / 4) = 4 * Real.pi by ring,
    ← Real.rpow_add (by positivity)]
  simp

theorem gaussMass_bounds (d : ℕ) (hd : 1 ≤ d) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ τ r : ℝ, 0 < τ → τ ≤ r ^ 2 → 0 ≤ r →
      cd ≤ gaussMass d τ r ∧ gaussMass d τ r ≤ 1 := by
  have hint : Integrable (gaussE d 1 : Eucl d → ℝ) :=
    Integrable.of_integral_ne_zero (by rw [integral_gaussE_one d hd]; exact one_ne_zero)
  refine ⟨gaussMass d 1 1, ?_, ?_⟩
  · rw [gaussMass_polar hd 1 zero_le_one]
    have hV : 0 < ballVol d := by
      rw [ballVol_eq hd]
      exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
        (Real.Gamma_pos_of_pos (by positivity))
    have hI : 0 < ∫ s in (0 : ℝ)..1, s ^ (d - 1) * gS d 1 s := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (((continuous_pow _).mul (continuous_gS d 1)).intervalIntegrable _ _) ?_ one_pos
      intro s hs
      exact mul_pos (pow_pos hs.1 _) (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.exp_pos _))
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  · intro τ r hτ hτr hr
    have hR : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    rw [gaussMass_scale hτ]
    have hρ : 1 ≤ r / Real.sqrt τ := by
      rw [le_div_iff₀ hR, one_mul]
      exact Real.sqrt_le_iff.mpr ⟨hr, hτr⟩
    constructor
    · unfold gaussMass
      refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun z => gaussE_nonneg d one_pos z)
        (Filter.Eventually.of_forall (Metric.ball_subset_ball hρ))
      exact (((continuous_gaussE d 1).continuousOn).integrableOn_compact
        (isCompact_closedBall (0 : Eucl d) (r / Real.sqrt τ))).mono_set Metric.ball_subset_closedBall
    · unfold gaussMass
      calc ∫ z in Metric.ball (0 : Eucl d) (r / Real.sqrt τ), gaussE d 1 z
          ≤ ∫ z : Eucl d, gaussE d 1 z :=
            setIntegral_le_integral hint
              (Filter.Eventually.of_forall fun z => gaussE_nonneg d one_pos z)
        _ = 1 := integral_gaussE_one d hd

end

end UniformLSI.Lib.Mobile
