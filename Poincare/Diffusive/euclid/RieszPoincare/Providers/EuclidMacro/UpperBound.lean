import RieszPoincare.Providers.EuclidMacro.Statement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# `pr:macroeu#density-upper-bound` (source L2868–L2877)

If `ρ` is a probability density solving `ρ = q e^{-β g*ρ}/∫ q e^{-β g*ρ}` with `q` a
probability density, `0 ≤ β ≤ B`, `g = b|z|^{-s} ≥ 0`, and `g*q ≤ S`, then
`ρ ≤ e^{BS} q`.

Proof (source): Jensen gives `∫ q e^{-β g*ρ} ≥ exp(−β∫ q (g*ρ))`; Fubini and evenness of `g`
give `∫ q (g*ρ) = ∫ ρ (g*q) ≤ S`; the numerator is at most `q` since `g ≥ 0`.
Proof-route note: Jensen is used in its tangent-line form `e^{u} ≥ e^{v}(1+u−v)` integrated
against `q`; Fubini is Tonelli for the nonnegative integrand.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.EuclidMacro

variable {d : ℕ}

lemma rieszG_nonneg {s b : ℝ} (hb : 0 ≤ b) (z : OneParticle d) : 0 ≤ rieszG s b z :=
  mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)

lemma rieszG_neg {s b : ℝ} (z : OneParticle d) : rieszG s b (-z) = rieszG s b z := by
  simp [rieszG]

lemma rieszG_sub_comm {s b : ℝ} (x y : OneParticle d) :
    rieszG s b (x - y) = rieszG s b (y - x) := by
  rw [← neg_sub, rieszG_neg]

lemma measurable_rieszG (s b : ℝ) : Measurable (rieszG (d := d) s b) := by
  unfold rieszG
  exact measurable_const.mul (measurable_norm.pow_const _)

lemma rieszConv_nonneg {s b : ℝ} (hb : 0 ≤ b) {ρ : OneParticle d → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (x : OneParticle d) : 0 ≤ rieszConv s b ρ x :=
  integral_nonneg fun y => mul_nonneg (rieszG_nonneg hb _) (hρ0 y)

lemma measurable_rieszConv {s b : ℝ} {ρ : OneParticle d → ℝ} (hρ : Measurable ρ) :
    StronglyMeasurable (rieszConv s b ρ) := by
  unfold rieszConv
  have h : StronglyMeasurable (Function.uncurry fun (x y : OneParticle d) =>
      rieszG s b (x - y) * ρ y) :=
    (((measurable_rieszG s b).comp (measurable_fst.sub measurable_snd)).mul
      (hρ.comp measurable_snd)).stronglyMeasurable
  exact StronglyMeasurable.integral_prod_right'
    (f := fun p : OneParticle d × OneParticle d => rieszG s b (p.1 - p.2) * ρ p.2) h

/-- `ofReal (g*ρ)(x) = ∫⁻ ofReal(g(x−y)) ofReal(ρ y)`. -/
lemma ofReal_rieszConv {s b : ℝ} (hb : 0 ≤ b) {ρ : OneParticle d → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (x : OneParticle d) (hi : Integrable (fun y => rieszG s b (x - y) * ρ y)) :
    ENNReal.ofReal (rieszConv s b ρ x) =
      ∫⁻ y, ENNReal.ofReal (rieszG s b (x - y)) * ENNReal.ofReal (ρ y) := by
  unfold rieszConv
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => mul_nonneg (rieszG_nonneg hb _) (hρ0 y))]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (rieszG_nonneg hb _)]

/-- Tonelli + evenness: `∫⁻ q (g*ρ) = ∫⁻ ρ (g*q)`. -/
lemma lintegral_mul_rieszConv_symm {s b : ℝ} (hb : 0 ≤ b) {q ρ : OneParticle d → ℝ}
    (hq : Measurable q) (hρ : Measurable ρ) (hq0 : ∀ x, 0 ≤ q x) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hiρ : ∀ x, Integrable (fun y => rieszG s b (x - y) * ρ y))
    (hiq : ∀ x, Integrable (fun y => rieszG s b (x - y) * q y)) :
    ∫⁻ x, ENNReal.ofReal (q x) * ENNReal.ofReal (rieszConv s b ρ x) =
      ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (rieszConv s b q y) := by
  simp_rw [ofReal_rieszConv hb hρ0 _ (hiρ _), ofReal_rieszConv hb hq0 _ (hiq _)]
  have hG : Measurable fun p : OneParticle d × OneParticle d =>
      ENNReal.ofReal (rieszG s b (p.1 - p.2)) :=
    ((measurable_rieszG s b).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (q x) *
        ∫⁻ y, ENNReal.ofReal (rieszG s b (x - y)) * ENNReal.ofReal (ρ y)
      = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (q x) *
          (ENNReal.ofReal (rieszG s b (x - y)) * ENNReal.ofReal (ρ y)) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul]
        exact ((measurable_rieszG s b).comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul
          hρ.ennreal_ofReal
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (q x) *
          (ENNReal.ofReal (rieszG s b (x - y)) * ENNReal.ofReal (ρ y)) := by
        refine lintegral_lintegral_swap ?_
        exact ((hq.ennreal_ofReal.comp measurable_fst).mul
          (hG.mul (hρ.ennreal_ofReal.comp measurable_snd))).aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) *
          ∫⁻ x, ENNReal.ofReal (rieszG s b (y - x)) * ENNReal.ofReal (q x) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun x => ?_
          rw [rieszG_sub_comm x y]; ac_rfl
        · exact ((measurable_rieszG s b).comp
            (measurable_const.sub measurable_id)).ennreal_ofReal.mul hq.ennreal_ofReal

/-- **`pr:macroeu#density-upper-bound`** (L2868–L2877): a probability density solving the
fixed-point equation satisfies `ρ ≤ e^{BS} q` whenever `g*q ≤ S`. -/
theorem fixedPoint_le_exp_mul {s b β B S : ℝ} (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    {q ρ : OneParticle d → ℝ} (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hqi : Integrable q)
    (hq1 : ∫ x, q x = 1) (hρ : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    (hρ1 : ∫ x, ρ x = 1)
    (hiρ : ∀ x, Integrable (fun y => rieszG s b (x - y) * ρ y))
    (hiq : ∀ x, Integrable (fun y => rieszG s b (x - y) * q y))
    (hS : ∀ x, rieszConv s b q x ≤ S)
    (hfix : ∀ x, ρ x = q x * Real.exp (-β * rieszConv s b ρ x) /
        ∫ y, q y * Real.exp (-β * rieszConv s b ρ y)) (x : OneParticle d) :
    ρ x ≤ Real.exp (B * S) * q x := by
  set h := rieszConv s b ρ with hh
  have h0 : ∀ x, 0 ≤ h x := rieszConv_nonneg hb hρ0
  have hS0 : 0 ≤ S := (rieszConv_nonneg hb hq0 0).trans (hS 0)
  have hhm : StronglyMeasurable h := measurable_rieszConv hρ
  -- `q h` is integrable with `∫ q h ≤ S`
  have hT := lintegral_mul_rieszConv_symm hb hq hρ hq0 hρ0 hiρ hiq
  have hTle : ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (rieszConv s b q y)
      ≤ ENNReal.ofReal S := by
    calc ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (rieszConv s b q y)
        ≤ ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal S :=
          lintegral_mono fun y => by gcongr; exact hS y
      _ = (∫⁻ y, ENNReal.ofReal (ρ y)) * ENNReal.ofReal S := by
          rw [lintegral_mul_const _ hρ.ennreal_ofReal]
      _ = ENNReal.ofReal S := by
          rw [← ofReal_integral_eq_lintegral_ofReal hρi (Eventually.of_forall hρ0), hρ1,
            ENNReal.ofReal_one, one_mul]
  have hqh_meas : AEStronglyMeasurable (fun x => q x * h x) volume :=
    (hq.stronglyMeasurable.mul hhm).aestronglyMeasurable
  have hqh_lint : ∫⁻ x, ENNReal.ofReal (q x * h x) ≤ ENNReal.ofReal S := by
    calc ∫⁻ x, ENNReal.ofReal (q x * h x)
        = ∫⁻ x, ENNReal.ofReal (q x) * ENNReal.ofReal (h x) :=
          lintegral_congr fun x => ENNReal.ofReal_mul (hq0 x)
      _ ≤ ENNReal.ofReal S := hT ▸ hTle
  have hqhi : Integrable (fun x => q x * h x) := by
    refine ⟨hqh_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => mul_nonneg (hq0 x) (h0 x))]
    exact lt_of_le_of_lt hqh_lint ENNReal.ofReal_lt_top
  set m := ∫ x, q x * h x with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => mul_nonneg (hq0 x) (h0 x)
  have hmS : m ≤ S := by
    have := ofReal_integral_eq_lintegral_ofReal hqhi
      (Eventually.of_forall fun x => mul_nonneg (hq0 x) (h0 x))
    rw [← hm] at this
    rw [← this] at hqh_lint
    exact (ENNReal.ofReal_le_ofReal_iff hS0).1 hqh_lint
  -- Jensen (tangent-line form)
  have htan : ∀ x, q x * (Real.exp (-β * m) * (1 - β * (h x - m)))
      ≤ q x * Real.exp (-β * h x) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (hq0 x)
    have := Real.add_one_le_exp (-β * h x - -β * m)
    have e : Real.exp (-β * h x) = Real.exp (-β * m) * Real.exp (-β * h x - -β * m) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have hpos := Real.exp_pos (-β * m)
    nlinarith
  have hexpi : Integrable (fun x => q x * Real.exp (-β * h x)) := by
    refine hqi.mono' (hq.stronglyMeasurable.mul
      ((hhm.const_mul (-β)).measurable.exp.stronglyMeasurable)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0 x) (Real.exp_pos _).le)]
    have : Real.exp (-β * h x) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [h0 x]
    nlinarith [hq0 x]
  have e : (fun x => q x * (Real.exp (-β * m) * (1 - β * (h x - m))))
      = fun x => Real.exp (-β * m) * ((1 + β * m) * q x) -
          Real.exp (-β * m) * β * (q x * h x) := by
    funext x; ring
  have hli : Integrable (fun x => q x * (Real.exp (-β * m) * (1 - β * (h x - m)))) := by
    rw [e]; exact ((hqi.const_mul _).const_mul _).sub (hqhi.const_mul _)
  have hZ : Real.exp (-β * m) ≤ ∫ y, q y * Real.exp (-β * h y) := by
    have hlin : ∫ x, q x * (Real.exp (-β * m) * (1 - β * (h x - m)))
        = Real.exp (-β * m) := by
      rw [e, integral_sub ((hqi.const_mul _).const_mul _) (hqhi.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hq1, ← hm]
      ring
    rw [← hlin]
    exact integral_mono hli hexpi htan
  have hZpos : 0 < ∫ y, q y * Real.exp (-β * h y) := lt_of_lt_of_le (Real.exp_pos _) hZ
  rw [hfix x, div_le_iff₀ hZpos]
  have hnum : q x * Real.exp (-β * h x) ≤ q x := by
    have : Real.exp (-β * h x) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [h0 x]
    nlinarith [hq0 x]
  have hBS : Real.exp (β * m) ≤ Real.exp (B * S) := by
    rw [Real.exp_le_exp]; nlinarith
  have key : q x ≤ Real.exp (B * S) * q x * Real.exp (-β * m) := by
    have e : Real.exp (β * m) * Real.exp (-β * m) = 1 := by
      rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right hBS (mul_nonneg (hq0 x) (Real.exp_pos (-β * m)).le)
    nlinarith [hq0 x]
  calc q x * Real.exp (-β * h x) ≤ q x := hnum
    _ ≤ Real.exp (B * S) * q x * Real.exp (-β * m) := key
    _ ≤ Real.exp (B * S) * q x * ∫ y, q y * Real.exp (-β * h y) :=
        mul_le_mul_of_nonneg_left hZ (mul_nonneg (Real.exp_pos _).le (hq0 x))

end RieszPoincare.EuclidMacro
