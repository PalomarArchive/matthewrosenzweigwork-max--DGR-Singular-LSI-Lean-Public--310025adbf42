module

/-
`prop:periodic-bulk#conditional-replacement-gap` (App. A, L4443–L4474), one-tag form.

On a probability space `(E, ν)` (the constrained tagged law `ν*_Y`), the conditional rate is
`r(x,z) = Z (1 - R(x,z))` with a symmetric missing-rate kernel `0 ≤ R ≤ 1` of row mass
`∫ R(x,z) dν(z) ≤ δ`. With `L f(x) = ∫ r(x,z)(f(z) - f(x)) dν(z)` and
`J(f) = ½ ∫∫ r (f(z) - f(x))²`:
* `-∫ f L f = J(f)`;
* `J(f) ≥ Z(1 - 2δ) Var_ν f` (complete refresh minus the missing rate, L4455–L4466);
* `∫ (L f)² ≥ Z(1 - 2δ) J(f)` (the spectral-gap step, L4467–L4472; proof-route deviation:
  Cauchy–Schwarz `J² ≤ Var · ‖L f‖²` instead of the spectral theorem).
-/
public import RieszPoincare.Providers.PeriodicBulk.KernelCross
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- `L f(x) = ∫ r(x,z) (f(z) - f(x)) dν(z)`. -/
noncomputable def condGen (r : E → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ z, r x z * (f z - f x) ∂ν

/-- `J(f) = ½ ∫∫ r (f(z) - f(x))²`. -/
noncomputable def condForm (r : E → E → ℝ) (f : E → ℝ) : ℝ :=
  (1 / 2) * ∫ q, r q.1 q.2 * (f q.2 - f q.1) ^ 2 ∂(ν.prod ν)

section

variable {f : E → ℝ} (hfm : Measurable f) (hf2 : Integrable (fun x => f x ^ 2) ν)

include hfm hf2 in
lemma integrable_of_sq : Integrable f ν :=
  ((memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 hf2).integrable one_le_two

include hfm hf2 in
/-- Integrability on `ν ⊗ ν` of `M(x,z) · F(f x, f z)` for bounded `M` and quadratic `F`. -/
lemma integrable_prod_quad (M : E → E → ℝ) (hM : Measurable fun q : E × E => M q.1 q.2)
    (C : ℝ) (hMC : ∀ x z, |M x z| ≤ C) (g : E × E → ℝ) (hg : Measurable g)
    (hgb : ∀ q, |g q| ≤ 2 * f q.1 ^ 2 + 2 * f q.2 ^ 2 + |f q.1| * |f q.2| + |f q.1| + |f q.2|) :
    Integrable (fun q : E × E => M q.1 q.2 * g q) (ν.prod ν) := by
  have hf1 := integrable_of_sq ν hfm hf2
  have hsum := (((((hf2.mul_prod (integrable_const (1 : ℝ))).const_mul 2).add
      (((integrable_const (1 : ℝ)).mul_prod hf2).const_mul 2)).add
      (hf1.abs.mul_prod hf1.abs)).add (hf1.abs.mul_prod (integrable_const (1 : ℝ)))).add
      ((integrable_const (1 : ℝ)).mul_prod hf1.abs)
  have hdom : Integrable (fun q : E × E =>
      C * (2 * (f q.1 ^ 2 * 1) + 2 * (1 * f q.2 ^ 2) + |f q.1| * |f q.2| + |f q.1| * 1 +
        1 * |f q.2|)) (ν.prod ν) := hsum.const_mul C
  refine hdom.mono (hM.mul hg).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hMC q.1 q.2)
  have hnn : 0 ≤ 2 * (f q.1 ^ 2 * 1) + 2 * (1 * f q.2 ^ 2) + |f q.1| * |f q.2| + |f q.1| * 1 +
      1 * |f q.2| := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hC hnn)]
  calc |M q.1 q.2| * |g q| ≤ C * |g q| := by gcongr; exact hMC _ _
    _ ≤ C * (2 * (f q.1 ^ 2 * 1) + 2 * (1 * f q.2 ^ 2) + |f q.1| * |f q.2| + |f q.1| * 1 +
        1 * |f q.2|) := by
        gcongr; simpa using hgb q

include hfm hf2 in
/-- `∫∫ (f(z) - f(x))² = 2 Var f`. -/
lemma integral_sq_diff :
    ∫ q, (f q.2 - f q.1) ^ 2 ∂(ν.prod ν) = 2 * Var[f; ν] := by
  have hf1 := integrable_of_sq ν hfm hf2
  have hmem : MemLp f 2 ν := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 hf2
  rw [variance_eq_sub hmem]
  have i1 : Integrable (fun q : E × E => f q.1 ^ 2 * 1) (ν.prod ν) :=
    hf2.mul_prod (integrable_const 1)
  have i2 : Integrable (fun q : E × E => 1 * f q.2 ^ 2) (ν.prod ν) :=
    (integrable_const 1).mul_prod hf2
  have i3 : Integrable (fun q : E × E => f q.1 * f q.2) (ν.prod ν) := hf1.mul_prod hf1
  have : (fun q : E × E => (f q.2 - f q.1) ^ 2) =
      fun q => f q.1 ^ 2 * 1 + 1 * f q.2 ^ 2 - 2 * (f q.1 * f q.2) := by
    funext q; ring
  rw [this, integral_sub (f := fun q : E × E => f q.1 ^ 2 * 1 + 1 * f q.2 ^ 2)
    (g := fun q : E × E => 2 * (f q.1 * f q.2)) (i1.add i2) (i3.const_mul 2),
    integral_add i1 i2, integral_const_mul (2 : ℝ),
    integral_prod_mul (fun x => f x ^ 2) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun x => f x ^ 2), integral_prod_mul f f]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Pi.pow_apply]
  ring

variable (R : E → E → ℝ) (hRm : Measurable fun q : E × E => R q.1 q.2)
  (hRsym : ∀ x z, R x z = R z x) (hR0 : ∀ x z, 0 ≤ R x z) (hR1 : ∀ x z, R x z ≤ 1)
  (δ : ℝ) (hrow : ∀ x, ∫ z, R x z ∂ν ≤ δ)

include hfm hf2 hRm hRsym hR0 hR1 hrow in
/-- Missing-rate bound: `∫∫ R (f(z) - f(x))² ≤ 4 δ Var f`. -/
lemma missing_rate_bound :
    ∫ q, R q.1 q.2 * (f q.2 - f q.1) ^ 2 ∂(ν.prod ν) ≤ 4 * δ * Var[f; ν] := by
  have hf1 := integrable_of_sq ν hfm hf2
  set m := ∫ x, f x ∂ν
  set g : E → ℝ := fun x => f x - m
  have hgm : Measurable g := hfm.sub measurable_const
  have hg2 : Integrable (fun x => g x ^ 2) ν := by
    have : (fun x => g x ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
      funext x; simp only [g]; ring
    rw [this]; exact ((hf2.sub (hf1.const_mul _)).add (integrable_const _))
  have hvar : Var[f; ν] = ∫ x, g x ^ 2 ∂ν := variance_eq_integral hfm.aemeasurable
  have hRsq : ∀ q : E × E, R q.1 q.2 ≤ 1 := fun q => hR1 _ _
  -- the one-sided integral `∫∫ R(x,z) g(x)²`
  have hA : Integrable (fun q : E × E => R q.1 q.2 * g q.1 ^ 2) (ν.prod ν) := by
    refine (hg2.mul_prod (integrable_const (1 : ℝ))).mono
      (hRm.mul ((hgm.comp measurable_fst).pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR0 _ _),
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    calc R q.1 q.2 * g q.1 ^ 2 ≤ 1 * g q.1 ^ 2 := by gcongr; exact hR1 _ _
      _ = g q.1 ^ 2 * 1 := by ring
  have hAbound : ∫ q, R q.1 q.2 * g q.1 ^ 2 ∂(ν.prod ν) ≤ δ * ∫ x, g x ^ 2 ∂ν := by
    rw [integral_prod _ hA, ← integral_const_mul]
    refine integral_mono hA.integral_prod_left (hg2.const_mul δ) fun x => ?_
    simp only
    rw [show (fun z => R x z * g x ^ 2) = fun z => g x ^ 2 * R x z from funext fun z => by ring,
      integral_const_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have hB : ∫ q, R q.1 q.2 * g q.2 ^ 2 ∂(ν.prod ν) = ∫ q, R q.1 q.2 * g q.1 ^ 2 ∂(ν.prod ν) := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, hRsym q.2 q.1]
  have hB' : Integrable (fun q : E × E => R q.1 q.2 * g q.2 ^ 2) (ν.prod ν) := by
    have := hA.swap
    refine this.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, hRsym q.2 q.1]
  have hmain : Integrable (fun q : E × E => R q.1 q.2 * (f q.2 - f q.1) ^ 2) (ν.prod ν) :=
    integrable_prod_quad ν hfm hf2 R hRm 1 (fun x z => by
      rw [abs_of_nonneg (hR0 x z)]; exact hR1 x z) _
      (((hfm.comp measurable_snd).sub (hfm.comp measurable_fst)).pow_const 2) (fun q => by
        rw [abs_of_nonneg (sq_nonneg _)]
        try simp only [Pi.sub_apply, Function.comp_apply]
        nlinarith [abs_nonneg (f q.1), abs_nonneg (f q.2), sq_nonneg (f q.1 + f q.2),
          mul_nonneg (abs_nonneg (f q.1)) (abs_nonneg (f q.2))])
  have hpt : ∀ q : E × E, R q.1 q.2 * (f q.2 - f q.1) ^ 2 ≤
      2 * (R q.1 q.2 * g q.2 ^ 2) + 2 * (R q.1 q.2 * g q.1 ^ 2) := by
    intro q
    have hd : f q.2 - f q.1 = g q.2 - g q.1 := by simp only [g]; ring
    rw [hd]
    have := hR0 q.1 q.2
    nlinarith [sq_nonneg (g q.2 + g q.1)]
  calc ∫ q, R q.1 q.2 * (f q.2 - f q.1) ^ 2 ∂(ν.prod ν)
      ≤ ∫ q, 2 * (R q.1 q.2 * g q.2 ^ 2) + 2 * (R q.1 q.2 * g q.1 ^ 2) ∂(ν.prod ν) :=
        integral_mono hmain ((hB'.const_mul 2).add (hA.const_mul 2)) hpt
    _ = 2 * ∫ q, R q.1 q.2 * g q.2 ^ 2 ∂(ν.prod ν) + 2 * ∫ q, R q.1 q.2 * g q.1 ^ 2 ∂(ν.prod ν) := by
        rw [integral_add (hB'.const_mul 2) (hA.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 4 * δ * Var[f; ν] := by rw [hB, hvar]; linarith

include hfm hf2 hRm hRsym hR0 hR1 hrow in
/-- **Conditional Dirichlet bound**: `J(f) ≥ Z (1 - 2δ) Var_ν f` for `r = Z(1 - R)`. -/
theorem cond_form_ge_var (Z : ℝ) (hZ : 0 ≤ Z) :
    Z * (1 - 2 * δ) * Var[f; ν] ≤ condForm ν (fun x z => Z * (1 - R x z)) f := by
  have hsq : Integrable (fun q : E × E => (f q.2 - f q.1) ^ 2) (ν.prod ν) := by
    have := integrable_prod_quad ν hfm hf2 (fun _ _ => (1 : ℝ)) measurable_const 1
      (fun _ _ => by norm_num) _
      (((hfm.comp measurable_snd).sub (hfm.comp measurable_fst)).pow_const 2) (fun q => by
        rw [abs_of_nonneg (sq_nonneg _)]
        try simp only [Pi.sub_apply, Function.comp_apply]
        nlinarith [abs_nonneg (f q.1), abs_nonneg (f q.2), sq_nonneg (f q.1 + f q.2),
          mul_nonneg (abs_nonneg (f q.1)) (abs_nonneg (f q.2))])
    simpa using this
  have hR : Integrable (fun q : E × E => R q.1 q.2 * (f q.2 - f q.1) ^ 2) (ν.prod ν) :=
    integrable_prod_quad ν hfm hf2 R hRm 1 (fun x z => by
      rw [abs_of_nonneg (hR0 x z)]; exact hR1 x z) _
      (((hfm.comp measurable_snd).sub (hfm.comp measurable_fst)).pow_const 2) (fun q => by
        rw [abs_of_nonneg (sq_nonneg _)]
        try simp only [Pi.sub_apply, Function.comp_apply]
        nlinarith [abs_nonneg (f q.1), abs_nonneg (f q.2), sq_nonneg (f q.1 + f q.2),
          mul_nonneg (abs_nonneg (f q.1)) (abs_nonneg (f q.2))])
  have h1 := integral_sq_diff ν hfm hf2
  have h2 := missing_rate_bound ν hfm hf2 R hRm hRsym hR0 hR1 δ hrow
  have hexp : condForm ν (fun x z => Z * (1 - R x z)) f =
      Z / 2 * (∫ q, (f q.2 - f q.1) ^ 2 ∂(ν.prod ν) -
        ∫ q, R q.1 q.2 * (f q.2 - f q.1) ^ 2 ∂(ν.prod ν)) := by
    rw [condForm, ← integral_sub hsq hR, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext q; ring
  rw [hexp, h1]
  have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Z / 2)
  nlinarith

variable (Z : ℝ) (hZ : 0 ≤ Z)

include hfm hf2 hRm hR0 hR1 hZ in
lemma integrable_rate_mul (g : E × E → ℝ) (hg : Measurable g)
    (hgb : ∀ q, |g q| ≤ 2 * f q.1 ^ 2 + 2 * f q.2 ^ 2 + |f q.1| * |f q.2| + |f q.1| + |f q.2|) :
    Integrable (fun q : E × E => Z * (1 - R q.1 q.2) * g q) (ν.prod ν) :=
  integrable_prod_quad ν hfm hf2 (fun x z => Z * (1 - R x z)) (measurable_const.mul
    (measurable_const.sub hRm)) Z (fun x z => by
      rw [abs_of_nonneg (mul_nonneg hZ (by linarith [hR1 x z]))]
      nlinarith [hR0 x z]) g hg hgb

include hfm hf2 hRm hRsym hR0 hR1 hZ in
/-- `∫ f · L f = -J(f)` and `∫ L f = 0` (symmetry of the rate). -/
theorem cond_gen_identities :
    ∫ x, f x * condGen ν (fun x z => Z * (1 - R x z)) f x ∂ν =
        -condForm ν (fun x z => Z * (1 - R x z)) f ∧
      ∫ x, condGen ν (fun x z => Z * (1 - R x z)) f x ∂ν = 0 := by
  have hd : Measurable fun q : E × E => f q.2 - f q.1 :=
    (hfm.comp measurable_snd).sub (hfm.comp measurable_fst)
  have hF : Integrable (fun q : E × E => Z * (1 - R q.1 q.2) * (f q.1 * (f q.2 - f q.1)))
      (ν.prod ν) :=
    integrable_rate_mul ν hfm hf2 R hRm hR0 hR1 Z hZ _ ((hfm.comp measurable_fst).mul hd)
      (fun q => by
        rw [abs_mul]
        have := abs_sub (f q.2) (f q.1)
        nlinarith [abs_nonneg (f q.1), abs_nonneg (f q.2), sq_abs (f q.1), sq_abs (f q.2),
          abs_nonneg (f q.2 - f q.1)])
  have hG : Integrable (fun q : E × E => Z * (1 - R q.1 q.2) * (f q.2 - f q.1)) (ν.prod ν) :=
    integrable_rate_mul ν hfm hf2 R hRm hR0 hR1 Z hZ _ hd (fun q => by
      have := abs_sub (f q.2) (f q.1)
      nlinarith [abs_nonneg (f q.1), abs_nonneg (f q.2), sq_nonneg (f q.1), sq_nonneg (f q.2),
        mul_nonneg (abs_nonneg (f q.1)) (abs_nonneg (f q.2))])
  have hS : Integrable (fun q : E × E => Z * (1 - R q.1 q.2) * (f q.2 - f q.1) ^ 2) (ν.prod ν) :=
    integrable_rate_mul ν hfm hf2 R hRm hR0 hR1 Z hZ _ (hd.pow_const 2) (fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (f q.1), abs_nonneg (f q.2), sq_nonneg (f q.1 + f q.2),
        mul_nonneg (abs_nonneg (f q.1)) (abs_nonneg (f q.2))])
  have hsymr : ∀ q : E × E, Z * (1 - R q.2 q.1) = Z * (1 - R q.1 q.2) := fun q => by
    rw [hRsym]
  constructor
  · have e1 : ∫ x, f x * condGen ν (fun x z => Z * (1 - R x z)) f x ∂ν =
        ∫ q, Z * (1 - R q.1 q.2) * (f q.1 * (f q.2 - f q.1)) ∂(ν.prod ν) := by
      rw [integral_prod _ hF]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [condGen]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only; ring
    have e2 : ∫ q, Z * (1 - R q.1 q.2) * (f q.1 * (f q.2 - f q.1)) ∂(ν.prod ν) =
        ∫ q, Z * (1 - R q.1 q.2) * (f q.2 * (f q.1 - f q.2)) ∂(ν.prod ν) := by
      rw [← integral_prod_swap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hsymr q]
    have hF' : Integrable (fun q : E × E => Z * (1 - R q.1 q.2) * (f q.2 * (f q.1 - f q.2)))
        (ν.prod ν) := by
      refine hF.swap.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [hsymr q]
    have e3 : ∫ q, Z * (1 - R q.1 q.2) * (f q.1 * (f q.2 - f q.1)) ∂(ν.prod ν) +
        ∫ q, Z * (1 - R q.1 q.2) * (f q.2 * (f q.1 - f q.2)) ∂(ν.prod ν) =
        -∫ q, Z * (1 - R q.1 q.2) * (f q.2 - f q.1) ^ 2 ∂(ν.prod ν) := by
      rw [← integral_add hF hF', ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only; ring
    rw [e1, condForm]
    have : ∫ q, Z * (1 - R q.1 q.2) * (f q.2 - f q.1) ^ 2 ∂(ν.prod ν) =
        ∫ q, (fun x z => Z * (1 - R x z)) q.1 q.2 * (f q.2 - f q.1) ^ 2 ∂(ν.prod ν) := rfl
    rw [← this]
    linarith
  · have e1 : ∫ x, condGen ν (fun x z => Z * (1 - R x z)) f x ∂ν =
        ∫ q, Z * (1 - R q.1 q.2) * (f q.2 - f q.1) ∂(ν.prod ν) := by
      rw [integral_prod _ hG]; rfl
    have e2 : ∫ q, Z * (1 - R q.1 q.2) * (f q.2 - f q.1) ∂(ν.prod ν) =
        -∫ q, Z * (1 - R q.1 q.2) * (f q.2 - f q.1) ∂(ν.prod ν) := by
      conv_lhs => rw [← integral_prod_swap]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hsymr q]; ring
    rw [e1]; linarith

include hfm hf2 hRm hR0 hR1 hZ in
/-- `L f ∈ L²(ν)`. -/
lemma condGen_memLp :
    MemLp (condGen ν (fun x z => Z * (1 - R x z)) f) 2 ν := by
  have hf1 := integrable_of_sq ν hfm hf2
  set A := ∫ z, |f z| ∂ν
  have hmeas : StronglyMeasurable (condGen ν (fun x z => Z * (1 - R x z)) f) :=
    ((measurable_const.mul (measurable_const.sub hRm)).mul
      ((hfm.comp measurable_snd).sub (hfm.comp measurable_fst))).stronglyMeasurable.integral_prod_right'
  have hbd : ∀ x, |condGen ν (fun x z => Z * (1 - R x z)) f x| ≤ Z * (A + |f x|) := by
    intro x
    refine (abs_integral_le_integral_abs).trans ?_
    have hint : Integrable (fun z => Z * (|f z| + |f x|)) ν :=
      (hf1.abs.add (integrable_const _)).const_mul Z
    calc ∫ z, |Z * (1 - R x z) * (f z - f x)| ∂ν ≤ ∫ z, Z * (|f z| + |f x|) ∂ν :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _) hint
            (Filter.Eventually.of_forall fun z => by
              simp only
              rw [abs_mul, abs_mul, abs_of_nonneg hZ,
                abs_of_nonneg (by linarith [hR1 x z] : (0:ℝ) ≤ 1 - R x z)]
              have h1 : 1 - R x z ≤ 1 := by linarith [hR0 x z]
              have h2 := abs_sub (f z) (f x)
              calc Z * (1 - R x z) * |f z - f x| ≤ Z * 1 * |f z - f x| := by gcongr
                _ ≤ Z * (|f z| + |f x|) := by rw [mul_one]; gcongr)
      _ = Z * (A + |f x|) := by
          rw [integral_const_mul, integral_add hf1.abs (integrable_const _)]
          simp [A]
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hdom : Integrable (fun x => 2 * Z ^ 2 * (A ^ 2 + f x ^ 2)) ν :=
    ((integrable_const _).add hf2).const_mul _
  refine hdom.mono (hmeas.measurable.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have h := hbd x
  have habs : |condGen ν (fun x z => Z * (1 - R x z)) f x| ^ 2 ≤ (Z * (A + |f x|)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity), ← sq_abs]
  refine habs.trans ?_
  nlinarith [sq_nonneg (A - |f x|), sq_abs (f x), sq_nonneg Z, mul_nonneg (sq_nonneg Z)
    (sq_nonneg (A - |f x|))]

omit [IsProbabilityMeasure ν] in
/-- Cauchy–Schwarz for integrals of `L²` functions. -/
lemma sq_integral_mul_le_of_memLp {g h : E → ℝ} (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) :
    (∫ x, g x * h x ∂ν) ^ 2 ≤ (∫ x, g x ^ 2 ∂ν) * ∫ x, h x ^ 2 ∂ν := by
  have key : ∀ (u v : E → ℝ) (hu : MemLp u 2 ν) (hv : MemLp v 2 ν),
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, u x * v x ∂ν := by
    intro u v hu hv
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  have := real_inner_mul_inner_self_le (hg.toLp g) (hh.toLp h)
  rw [key g h hg hh, key g g hg hg, key h h hh hh] at this
  simpa [sq] using this

include hfm hf2 hRm hRsym hR0 hR1 hrow hZ in
/-- **Conditional replacement gap** (`prop:periodic-bulk#conditional-replacement-gap`):
`∫ (L f)² ≥ Z (1 - 2δ) J(f)` and `J(f) ≥ Z (1 - 2δ) Var_ν f`. -/
theorem conditional_replacement_gap :
    Z * (1 - 2 * δ) * Var[f; ν] ≤ condForm ν (fun x z => Z * (1 - R x z)) f ∧
      Z * (1 - 2 * δ) * condForm ν (fun x z => Z * (1 - R x z)) f ≤
        ∫ x, condGen ν (fun x z => Z * (1 - R x z)) f x ^ 2 ∂ν := by
  set c := Z * (1 - 2 * δ)
  set J := condForm ν (fun x z => Z * (1 - R x z)) f
  set Lf := condGen ν (fun x z => Z * (1 - R x z)) f
  have hvarJ := cond_form_ge_var ν hfm hf2 R hRm hRsym hR0 hR1 δ hrow Z hZ
  refine ⟨hvarJ, ?_⟩
  obtain ⟨hid, hzero⟩ := cond_gen_identities ν hfm hf2 R hRm hRsym hR0 hR1 Z hZ
  have hf1 := integrable_of_sq ν hfm hf2
  have hmemf : MemLp f 2 ν := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 hf2
  set m := ∫ x, f x ∂ν
  have hmemg : MemLp (fun x => f x - m) 2 ν := hmemf.sub (memLp_const m)
  have hmemL := condGen_memLp ν hfm hf2 R hRm hR0 hR1 Z hZ
  have hLint : Integrable Lf ν := hmemL.integrable one_le_two
  -- `∫ (f - m) L f = -J`
  have hgL : ∫ x, (f x - m) * Lf x ∂ν = -J := by
    have : (fun x => (f x - m) * Lf x) = fun x => f x * Lf x - m * Lf x := by
      funext x; ring
    rw [this, integral_sub (f := fun x => f x * Lf x) (g := fun x => m * Lf x)
      (hmemf.integrable_mul hmemL) (hLint.const_mul m), integral_const_mul,
      hzero, hid]
    ring
  have hCS := sq_integral_mul_le_of_memLp ν hmemg hmemL
  rw [hgL, neg_sq, ← variance_eq_integral hfm.aemeasurable] at hCS
  have hJ0 : 0 ≤ J := mul_nonneg (by norm_num) (integral_nonneg fun q =>
    mul_nonneg (mul_nonneg hZ (by linarith [hR1 q.1 q.2])) (sq_nonneg _))
  have hW0 : 0 ≤ ∫ x, Lf x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hV0 : 0 ≤ Var[f; ν] := variance_nonneg _ _
  by_cases hc : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc hJ0).trans hW0
  rw [not_le] at hc
  -- `c J² ≤ c Var ‖Lf‖² ≤ J ‖Lf‖²`
  have h1 : c * J ^ 2 ≤ c * (Var[f; ν] * ∫ x, Lf x ^ 2 ∂ν) := mul_le_mul_of_nonneg_left hCS hc.le
  have h2 : c * Var[f; ν] * ∫ x, Lf x ^ 2 ∂ν ≤ J * ∫ x, Lf x ^ 2 ∂ν :=
    mul_le_mul_of_nonneg_right hvarJ hW0
  by_cases hJ : J = 0
  · rw [hJ, mul_zero]; exact hW0
  have hJpos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJ)
  nlinarith

end

end RieszPoincare.Providers.PeriodicBulk
