module

public import RieszPoincare.Providers.PeriodicBulk.RieszKernelPSD
public import RieszPoincare.Providers.PeriodicBulkFull.KernelFacts

@[expose] public section

/- T-G3 (PeriodicBulkFull): script copy of `RieszPoincare/Providers/PeriodicBulk/RieszKernelPSD.lean`
(sha256 b576b42673f6963a8a83b5fd09ec822cfcce09644a15b5c7f4f256dbb2c62048) with `(d : ℝ) - 2 < s` replaced by `0 < s` (1 binders),
every declaration not depending on that hypothesis removed (it is imported unchanged from the
original module), and the retained declarations renamed with suffix `Full`.
Removed (imported from the original): none. -/
/-
`prop:periodic-bulk#kernel-facts` (App. A L4357–L4358, used at L4512–L4515): for
`G = g + c`, `c ≥ 0`, and `σ = q dm` with `0 ≤ q ≤ Q`, the kernel `a' G(z - v)` is positive
semidefinite on `L²(σ)`:
`⟨F, a' G F⟩_{L²(σ)} = a' (∫∫ (qF)(x) g(x-y) (qF)(y) + c (∫ qF)²) ≥ 0`.
-/
set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Filter

variable {d : ℕ}

local notation "𝕋" => UnitAddTorus (Fin d)

/-- **Positive-definiteness of `a'(g + c)` on `L²(σ)`**, `σ = q·volume`. -/
theorem rieszKernel_kform_nonnegFull (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (a' c : ℝ) (ha' : 0 ≤ a') (hc : 0 ≤ c) (q : 𝕋 → ℝ) (hqm : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (Q : ℝ) (hqQ : ∀ x, q x ≤ Q)
    [IsProbabilityMeasure ((volume : Measure 𝕋).withDensity fun x => ENNReal.ofReal (q x))]
    (F : 𝕋 → ℝ) (hFm : Measurable F)
    (hF2 : Integrable (fun x => F x ^ 2) ((volume : Measure 𝕋).withDensity fun x => ENNReal.ofReal (q x))) :
    0 ≤ kform ((volume : Measure 𝕋).withDensity fun x => ENNReal.ofReal (q x))
      (fun z v => a' * (RieszKernel d s a 0 (z - v) + c)) F F := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  obtain ⟨hgm, hgi, -, -⟩ := RieszPoincare.Providers.TorusKernel.rieszKernel_factsFull d hd s a hs hsd ha
  set f : 𝕋 → ℝ := fun x => q x * F x
  have hfm : Measurable f := hqm.mul hFm
  have hqF : Integrable (fun x => q x * F x ^ 2) (volume : Measure 𝕋) :=
    (integrable_withDensity_ofReal _ hqm hq0 _).1 hF2
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have hf2 : Integrable (fun x => f x ^ 2) (volume : Measure 𝕋) := by
    refine (hqF.const_mul Q).mono (hfm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg hQ (mul_nonneg (hq0 x) (sq_nonneg _)))]
    have h1 := hq0 x; have h2 := hqQ x
    simp only [f]
    calc (q x * F x) ^ 2 = q x * (q x * F x ^ 2) := by ring
      _ ≤ Q * (q x * F x ^ 2) := mul_le_mul_of_nonneg_right h2 (mul_nonneg h1 (sq_nonneg _))
  have hf1 : Integrable f (volume : Measure 𝕋) :=
    ((memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 hf2).integrable one_le_two
  -- change of measure to `volume ⊗ volume`
  have hprod : (((volume : Measure 𝕋).withDensity fun x => ENNReal.ofReal (q x)).prod
      ((volume : Measure 𝕋).withDensity fun x => ENNReal.ofReal (q x))) =
      ((volume : Measure 𝕋).prod volume).withDensity
        (fun p : 𝕋 × 𝕋 => ENNReal.ofReal (q p.1 * q p.2)) := by
    rw [prod_withDensity (f := fun x => ENNReal.ofReal (q x)) (g := fun x => ENNReal.ofReal (q x))
      hqm.ennreal_ofReal hqm.ennreal_ofReal]
    congr 1
    funext p
    rw [ENNReal.ofReal_mul (hq0 _)]
  have hkf : kform ((volume : Measure 𝕋).withDensity fun x => ENNReal.ofReal (q x))
      (fun z v => a' * (RieszKernel d s a 0 (z - v) + c)) F F =
      a' * (∫ p : 𝕋 × 𝕋, f p.1 * RieszKernel d s a 0 (p.1 - p.2) * f p.2
        ∂((volume : Measure 𝕋).prod volume) +
        c * ∫ p : 𝕋 × 𝕋, f p.1 * f p.2 ∂((volume : Measure 𝕋).prod volume)) := by
    rw [kform, hprod, integral_withDensity_ofReal (d := fun p : 𝕋 × 𝕋 => q p.1 * q p.2) _
      ((hqm.comp measurable_fst).mul (hqm.comp measurable_snd))
      (fun p => mul_nonneg (hq0 _) (hq0 _))]
    have i1 := quad_L1_bound _ hgm hgi f hfm hf2
    have i2 : Integrable (fun p : 𝕋 × 𝕋 => f p.1 * f p.2) ((volume : Measure 𝕋).prod volume) :=
      hf1.mul_prod hf1
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul c), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [f]
    ring
  rw [hkf]
  have hpsd := rieszKernel_quadratic_nonneg hd s a hsd ha.le f hfm hf2
  have hmean : 0 ≤ ∫ p : 𝕋 × 𝕋, f p.1 * f p.2 ∂((volume : Measure 𝕋).prod volume) := by
    rw [integral_prod_mul f f]; exact mul_self_nonneg _
  exact mul_nonneg ha' (add_nonneg hpsd (mul_nonneg hc hmean))

end RieszPoincare.Providers.PeriodicBulk
