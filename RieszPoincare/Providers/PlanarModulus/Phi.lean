module

public import RieszPoincare.Providers.PlanarModulus.HSmall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# `eq:rough-Phi`: the periodic primitive `Φ` (App. B.4, L5322–L5340)

For `h = h_{r₀}` (`hMaj`) integrable and `K₀ ≥ 0`, with `hc(u) = h(dist(u, 0))` the circle
majorant (`dist(u,0) = ‖(u : 𝕋)‖`):

  `m₀ = K₀ ∫₀¹ hc`,  `φ(u) = K₀ hc(u) - m₀`,  `Φ(t) = ∫₀ᵗ φ`.

Proved (assuming `m₀ ≤ 1`, guaranteed by `K₀ · 2∫h ≤ 1`, `m0_le_one`):
* `Phi_periodic`, `Phi_zero`, `continuous_Phi`;
* `Phi_sub` (`Φ(b) - Φ(a) = ∫_a^b φ`; `Φ' = φ = K₀ h(dist(t,0)) - m₀` a.e. in integrated form);
* `Phi_sub_ge` (`Φ' ≥ -1` in integrated form: `Φ(b) - Φ(a) ≥ -(b - a)` for `a ≤ b`);
* `abs_Phi_le_one` (`‖Φ‖_∞ ≤ 1`, stronger than the source's `≤ 2`);
* `phiDer_lower` (`φ ≥ -m₀ ≥ -1`), `intervalIntegrable_phiDer`, `integral_abs_phiDer_le`.
Oddness of `Φ` (L5331) is not needed downstream and is not formalized.
-/

set_option autoImplicit false

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology

namespace RieszPoincare.Providers.PlanarModulus

/-- The circle majorant `hc(u) = h(dist(u,0))`. -/
noncomputable def hCirc (s : ℝ) (w : ℝ → ℝ) (r₀ : ℝ) (u : ℝ) : ℝ :=
  hMaj s w r₀ ‖(u : UnitAddCircle)‖

/-- `m₀ = K₀ ∫_𝕋 h(dist(t,0)) dt`. -/
noncomputable def mZero (s : ℝ) (w : ℝ → ℝ) (r₀ K₀ : ℝ) : ℝ :=
  K₀ * ∫ u in (0 : ℝ)..1, hCirc s w r₀ u

/-- `φ = Φ' = K₀ h(dist(t,0)) - m₀`. -/
noncomputable def phiDer (s : ℝ) (w : ℝ → ℝ) (r₀ K₀ : ℝ) (u : ℝ) : ℝ :=
  K₀ * hCirc s w r₀ u - mZero s w r₀ K₀

/-- `Φ(t) = ∫₀ᵗ (K₀ h(|u|) - m₀) du`, extended periodically (L5328–L5333). -/
noncomputable def PhiFun (s : ℝ) (w : ℝ → ℝ) (r₀ K₀ : ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, phiDer s w r₀ K₀ u

section
variable {s : ℝ} {w : ℝ → ℝ} {r₀ K₀ : ℝ}
variable (hs : 0 < s) (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
include hs hw0 hwm

omit hs hw0 hwm in
lemma hCirc_periodic : Function.Periodic (hCirc s w r₀) 1 := by
  intro u
  simp [hCirc]

lemma hCirc_nonneg (u : ℝ) : 0 ≤ hCirc s w r₀ u := hMaj_nonneg hs hw0 hwm _ _

lemma measurable_hCirc : Measurable (hCirc s w r₀) :=
  (measurable_hMaj hs hw0 hwm r₀).comp
    (continuous_norm.comp (AddCircle.continuous_mk' (1 : ℝ))).measurable

lemma hCirc_le (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    hCirc s w r₀ u ≤ hMaj s w r₀ u + hMaj s w r₀ (1 - u) := by
  have h0 := hMaj_nonneg hs hw0 hwm r₀ u
  have h1 := hMaj_nonneg hs hw0 hwm r₀ (1 - u)
  rcases hu.2.lt_or_eq with hlt | heq
  · have hfr : Int.fract u = u := Int.fract_eq_self.2 ⟨hu.1.le, hlt⟩
    have hn : ‖(u : UnitAddCircle)‖ = min u (1 - u) := by
      rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, hfr]
    unfold hCirc
    rw [hn]
    rcases min_choice u (1 - u) with h | h <;> rw [h] <;> linarith
  · subst heq
    have : ((1 : ℝ) : UnitAddCircle) = 0 := by
      simpa using AddCircle.coe_period (p := (1 : ℝ))
    unfold hCirc
    rw [this, norm_zero, hMaj_of_not r₀ 0 (fun h => lt_irrefl _ h.1)]
    linarith

variable (hint : Integrable (hMaj s w r₀))
include hint

lemma intervalIntegrable_hCirc_01 : IntervalIntegrable (hCirc s w r₀) volume 0 1 := by
  have hI' : IntervalIntegrable (fun u => hMaj s w r₀ (1 - u)) volume 0 1 := by
    have := (hint.intervalIntegrable (a := 0) (b := 1)).comp_sub_left 1
    simpa using this.symm
  have hdom : IntegrableOn (fun u => hMaj s w r₀ u + hMaj s w r₀ (1 - u)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (hint.intervalIntegrable.add hI')
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
  refine hdom.mono' (measurable_hCirc hs hw0 hwm).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hCirc_nonneg hs hw0 hwm u)]
  exact hCirc_le hs hw0 hwm u hu

lemma intervalIntegrable_hCirc (a b : ℝ) : IntervalIntegrable (hCirc s w r₀) volume a b :=
  (hCirc_periodic (s := s) (w := w) (r₀ := r₀)).intervalIntegrable (t := 0) one_ne_zero
    (by rw [zero_add]; exact intervalIntegrable_hCirc_01 hs hw0 hwm hint) a b

/-- `∫_𝕋 h(dist(t,0)) dt ≤ 2 ∫ h`. -/
lemma integral_hCirc_le : ∫ u in (0 : ℝ)..1, hCirc s w r₀ u ≤ 2 * ∫ v, hMaj s w r₀ v := by
  have hI : IntervalIntegrable (hMaj s w r₀) volume 0 1 := hint.intervalIntegrable
  have hI' : IntervalIntegrable (fun u => hMaj s w r₀ (1 - u)) volume 0 1 := by
    have := (hint.intervalIntegrable (a := 0) (b := 1)).comp_sub_left 1
    simpa using this.symm
  calc ∫ u in (0 : ℝ)..1, hCirc s w r₀ u
      ≤ ∫ u in (0 : ℝ)..1, (hMaj s w r₀ u + hMaj s w r₀ (1 - u)) := by
        refine integral_mono_ae_restrict zero_le_one (intervalIntegrable_hCirc_01 hs hw0 hwm hint)
          (hI.add hI') ?_
        refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => ?_)
        rcases hu.1.eq_or_lt with h0 | h0
        · subst h0
          have : hCirc s w r₀ 0 = 0 := by
            simp [hCirc, hMaj_of_not r₀ 0 (fun h => lt_irrefl _ h.1)]
          rw [this]
          exact add_nonneg (hMaj_nonneg hs hw0 hwm _ _) (hMaj_nonneg hs hw0 hwm _ _)
        · exact hCirc_le hs hw0 hwm u ⟨h0, hu.2⟩
    _ = 2 * ∫ u in (0 : ℝ)..1, hMaj s w r₀ u := by
        rw [integral_add hI hI', intervalIntegral.integral_comp_sub_left]
        norm_num; ring
    _ ≤ 2 * ∫ v, hMaj s w r₀ v := by
        gcongr
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_le_integral hint (ae_of_all _ (hMaj_nonneg hs hw0 hwm r₀))

omit hint in
lemma mZero_nonneg (hK₀ : 0 ≤ K₀) : 0 ≤ mZero s w r₀ K₀ :=
  mul_nonneg hK₀ (intervalIntegral.integral_nonneg zero_le_one
    (fun u _ => hCirc_nonneg hs hw0 hwm u))

/-- `m₀ ≤ 1` once `2 K₀ ∫ h ≤ 1` (L5324–L5326). -/
lemma m0_le_one (hK₀ : 0 ≤ K₀) (hsmall : K₀ * (2 * ∫ v, hMaj s w r₀ v) ≤ 1) :
    mZero s w r₀ K₀ ≤ 1 :=
  (mul_le_mul_of_nonneg_left (integral_hCirc_le hs hw0 hwm hint) hK₀).trans hsmall

omit hs hw0 hwm hint in
lemma phiDer_periodic : Function.Periodic (phiDer s w r₀ K₀) 1 := by
  intro u
  simp only [phiDer, hCirc_periodic u]

omit hint in
lemma measurable_phiDer : Measurable (phiDer s w r₀ K₀) :=
  (measurable_const.mul (measurable_hCirc hs hw0 hwm)).sub measurable_const

lemma intervalIntegrable_phiDer (a b : ℝ) : IntervalIntegrable (phiDer s w r₀ K₀) volume a b :=
  ((intervalIntegrable_hCirc hs hw0 hwm hint a b).const_mul K₀).sub intervalIntegrable_const

lemma integral_phiDer_01 : ∫ u in (0 : ℝ)..1, phiDer s w r₀ K₀ u = 0 := by
  unfold phiDer
  rw [integral_sub ((intervalIntegrable_hCirc hs hw0 hwm hint 0 1).const_mul K₀)
    intervalIntegrable_const, intervalIntegral.integral_const_mul]
  simp [mZero]

omit hint in
lemma phiDer_lower (hK₀ : 0 ≤ K₀) (u : ℝ) : -mZero s w r₀ K₀ ≤ phiDer s w r₀ K₀ u := by
  unfold phiDer
  have := mul_nonneg hK₀ (hCirc_nonneg hs hw0 hwm (r₀ := r₀) u)
  linarith

/-- `Φ(b) - Φ(a) = ∫_a^b φ`. -/
lemma Phi_sub (a b : ℝ) :
    PhiFun s w r₀ K₀ b - PhiFun s w r₀ K₀ a = ∫ u in a..b, phiDer s w r₀ K₀ u :=
  integral_interval_sub_left (intervalIntegrable_phiDer hs hw0 hwm hint 0 b)
    (intervalIntegrable_phiDer hs hw0 hwm hint 0 a)

omit hs hw0 hwm hint in
lemma Phi_zero : PhiFun s w r₀ K₀ 0 = 0 := by simp [PhiFun]

lemma Phi_periodic : Function.Periodic (PhiFun s w r₀ K₀) 1 := by
  intro t
  have h := Phi_sub hs hw0 hwm hint (K₀ := K₀) t (t + 1)
  rw [(phiDer_periodic (s := s) (w := w) (r₀ := r₀) (K₀ := K₀)).intervalIntegral_add_eq t 0, zero_add,
    integral_phiDer_01 hs hw0 hwm hint] at h
  linarith

lemma continuous_Phi : Continuous (PhiFun s w r₀ K₀) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_phiDer hs hw0 hwm hint) 0

/-- **`Φ' ≥ -1`** (integrated form): `Φ(b) - Φ(a) ≥ -(b - a)` for `a ≤ b`, given `m₀ ≤ 1`. -/
lemma Phi_sub_ge (hK₀ : 0 ≤ K₀) (hm : mZero s w r₀ K₀ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    -(b - a) ≤ PhiFun s w r₀ K₀ b - PhiFun s w r₀ K₀ a := by
  rw [Phi_sub hs hw0 hwm hint]
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (intervalIntegrable_phiDer hs hw0 hwm hint a b)
    (fun u _ => phiDer_lower hs hw0 hwm hK₀ u)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have hm0 := mZero_nonneg hs hw0 hwm (r₀ := r₀) (K₀ := K₀) hK₀
  nlinarith

/-- **`‖Φ‖_∞ ≤ 1`** (the source states `≤ 2`), given `m₀ ≤ 1`. -/
lemma abs_Phi_le_one (hK₀ : 0 ≤ K₀) (hm : mZero s w r₀ K₀ ≤ 1) (t : ℝ) :
    |PhiFun s w r₀ K₀ t| ≤ 1 := by
  have hper : PhiFun s w r₀ K₀ t = PhiFun s w r₀ K₀ (Int.fract t) := by
    have h := (Phi_periodic hs hw0 hwm hint (K₀ := K₀)).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h
    rw [Int.fract, h]
  rw [hper]
  set x := Int.fract t
  have hx0 : 0 ≤ x := Int.fract_nonneg t
  have hx1 : x ≤ 1 := (Int.fract_lt_one t).le
  have hm0 := mZero_nonneg hs hw0 hwm (r₀ := r₀) (K₀ := K₀) hK₀
  have hval : PhiFun s w r₀ K₀ x = K₀ * (∫ u in (0 : ℝ)..x, hCirc s w r₀ u) -
      mZero s w r₀ K₀ * x := by
    unfold PhiFun phiDer
    rw [integral_sub ((intervalIntegrable_hCirc hs hw0 hwm hint 0 x).const_mul K₀)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..x, hCirc s w r₀ u :=
    intervalIntegral.integral_nonneg hx0 (fun u _ => hCirc_nonneg hs hw0 hwm u)
  have hI1 : ∫ u in (0 : ℝ)..x, hCirc s w r₀ u ≤ ∫ u in (0 : ℝ)..1, hCirc s w r₀ u :=
    intervalIntegral.integral_mono_interval le_rfl hx0 hx1
      (ae_of_all _ fun u => hCirc_nonneg hs hw0 hwm u)
      (intervalIntegrable_hCirc hs hw0 hwm hint 0 1)
  have hA : K₀ * (∫ u in (0 : ℝ)..x, hCirc s w r₀ u) ≤ mZero s w r₀ K₀ :=
    mul_le_mul_of_nonneg_left hI1 hK₀
  have hA0 : 0 ≤ K₀ * (∫ u in (0 : ℝ)..x, hCirc s w r₀ u) := mul_nonneg hK₀ hI0
  have hB : mZero s w r₀ K₀ * x ≤ 1 := by nlinarith
  have hB0 : 0 ≤ mZero s w r₀ K₀ * x := mul_nonneg hm0 hx0
  rw [hval, abs_le]
  constructor <;> linarith

/-- Per-period `L¹` bound: `∫_c^{c+1} |φ| ≤ 2 m₀`. -/
lemma integral_abs_phiDer_le (hK₀ : 0 ≤ K₀) (c : ℝ) :
    ∫ u in c..c + 1, |phiDer s w r₀ K₀ u| ≤ 2 * mZero s w r₀ K₀ := by
  have hper : Function.Periodic (fun u => |phiDer s w r₀ K₀ u|) 1 := fun u => by
    simp only [phiDer_periodic (s := s) (w := w) (r₀ := r₀) (K₀ := K₀) u]
  rw [hper.intervalIntegral_add_eq c 0, zero_add]
  have hm0 := mZero_nonneg hs hw0 hwm (r₀ := r₀) (K₀ := K₀) hK₀
  have hpt : ∀ u, |phiDer s w r₀ K₀ u| ≤ K₀ * hCirc s w r₀ u + mZero s w r₀ K₀ := by
    intro u
    unfold phiDer
    have := mul_nonneg hK₀ (hCirc_nonneg hs hw0 hwm (r₀ := r₀) u)
    rw [abs_le]; constructor <;> linarith
  calc ∫ u in (0 : ℝ)..1, |phiDer s w r₀ K₀ u|
      ≤ ∫ u in (0 : ℝ)..1, (K₀ * hCirc s w r₀ u + mZero s w r₀ K₀) :=
        intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_phiDer hs hw0 hwm hint 0 1).abs
          (((intervalIntegrable_hCirc hs hw0 hwm hint 0 1).const_mul K₀).add
            intervalIntegrable_const) (fun u _ => hpt u)
    _ = 2 * mZero s w r₀ K₀ := by
        rw [integral_add ((intervalIntegrable_hCirc hs hw0 hwm hint 0 1).const_mul K₀)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp [mZero]; ring

end

end RieszPoincare.Providers.PlanarModulus
