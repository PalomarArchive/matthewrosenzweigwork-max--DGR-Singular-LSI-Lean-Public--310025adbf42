module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Shell
public import RieszPoincare.Providers.SmoothCase.MidTestCost.Pointwise

@[expose] public section

set_option autoImplicit false

/-!
# `eq:full-background-ibp` (source L1156–L1176), integrated form

* `bg_ibp` — for the field `v = a ∇b_ℓ` and a `SmoothCore` test `F`:
  `E_P[F² div_{X_N} D_v] = E_P[F² D_v U] - 2 E_P[F D_v F]`, all integrands integrable
  (the audited torus `eq:first`, `torus_ibp_first`, with `Y = (v(x_i))_i`).
* `cube_ibp` — the two summands `ℓ = 2, 3` together with the reserved gain:
  `E_P[F²(∑_i ∑_{ℓ=2,3}(a Δb_ℓ + ½∇a·∇b_ℓ)(x_i) + c_g β G)]
     = E_P[F² Φ] - 2E_P[F D_{v₂} F] - 2E_P[F D_{v₃} F]`
  with `Φ = D_{v₂}U + D_{v₃}U - ∑_i A h ∇h·∇(b₂+b₃)(x_i) + c_g β G` (the correction term is the
  source's `-½∇a·∇b_ℓ`).
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- **eq:full-background-ibp** for one summand. -/
theorem bg_ibp (hd : 2 ≤ d) {s a β : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hβ : 0 ≤ β) {b : UnitAddTorus (Fin d) → ℝ} (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (j : ℕ) (c : UnitAddTorus (Fin d)) (A : ℝ) {bl : UnitAddTorus (Fin d) → ℝ}
    (hbl : ContDiff ℝ ∞ (fun z => bl (torusProj d z)))
    {F : Configuration d N → ℝ} (hF : F ∈ SmoothCore d N) :
    Integrable (fun X => F X * commonDeriv (bgField d j c A bl) F X) (smoothLaw d s a N β b) ∧
    Integrable (fun X => F X ^ 2 * commonDiv (bgField d j c A bl) X) (smoothLaw d s a N β b) ∧
    Integrable (fun X => F X ^ 2 * commonDeriv (bgField d j c A bl) (Upot d s a N β b) X)
      (smoothLaw d s a N β b) ∧
    ∫ X, F X ^ 2 * commonDiv (bgField d j c A bl) X ∂(smoothLaw d s a N β b) =
      ∫ X, F X ^ 2 * commonDeriv (bgField d j c A bl) (Upot d s a N β b) X
          ∂(smoothLaw d s a N β b) -
        2 * ∫ X, F X * commonDeriv (bgField d j c A bl) F X ∂(smoothLaw d s a N β b) := by
  have hs0 : 0 < s := by have : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith
  set v := bgField d j c A bl
  set P := smoothLaw d s a N β b
  obtain ⟨hq, hq0, hqb, hqm, Q, hqQ⟩ := expRef_facts hb
  have hv := contDiff_bgField_lift j c A hbl
  have hF1 : ContDiff ℝ 1 (fun y => F (ConfigurationLift d N y)) := contDiff_one_of_smoothCore hF
  have hF2 : ContDiff ℝ 1 (fun y => (fun X => F X ^ 2) (ConfigurationLift d N y)) := hF1.pow 2
  obtain ⟨i1, i2, i3, heq⟩ := torus_ibp_first (N := N) hd hs0 hsd ha hβ
    (fun x => Real.exp (b x)) (hq.of_le (by simp)) hq0 (fun X => F X ^ 2) hF2
    (commonField v) (contDiff_commonField_lift hv)
  have hdiv : ∀ X : Configuration d N,
      ∑ k, CoordinateGradient (fun X => commonField v X k) X k = commonDiv v X :=
    fun X => (commonDeformation (N := N) v (hv.differentiable one_ne_zero)).2 X
  have hsq : ∀ X, inner ℝ (CoordinateGradient (fun X => F X ^ 2) X) (commonField v X) =
      2 * (F X * commonDeriv v F X) :=
    fun X => commonDeriv_sq (hF1.differentiable one_ne_zero) v X
  simp only [hdiv, hsq, Real.log_exp] at i1 i2 i3 heq
  have i1' : Integrable (fun X => F X * commonDeriv v F X) P := by
    have := i1.const_mul (1 / 2)
    refine this.congr (ae_of_all _ fun X => ?_)
    simp only; ring
  have i3' : Integrable (fun X => F X ^ 2 * commonDeriv v (Upot d s a N β b) X) P := i3
  refine ⟨i1', i2, i3', ?_⟩
  rw [integral_const_mul] at heq
  have hsplit : ∫ X, F X ^ 2 * (commonDiv v X - inner ℝ (CoordinateGradient
      (fun X => -∑ i, b (X i) + β * PairEnergy (RieszKernel d s a 0) X) X) (commonField v X)) ∂P =
      ∫ X, F X ^ 2 * commonDiv v X ∂P -
        ∫ X, F X ^ 2 * commonDeriv v (Upot d s a N β b) X ∂P := by
    rw [← integral_sub i2 i3']
    congr 1; funext X
    rw [show Upot d s a N β b = (fun X => -∑ i, b (X i) + β * PairEnergy (RieszKernel d s a 0) X)
      from rfl]
    simp only [commonDeriv]; ring
  rw [hsplit] at heq
  linarith

/-! ### Integrability helpers -/

lemma integrable_sq_mul_sum_rep {P : Measure (Configuration d N)} [IsFiniteMeasure P]
    {F : Configuration d N → ℝ} (hF : F ∈ SmoothCore d N) {φ : (E d) → ℝ} (hφ : Continuous φ) :
    Integrable (fun X => F X ^ 2 * ∑ i, φ (torusRep d (X i))) P := by
  have hF1 := contDiff_one_of_smoothCore hF
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hF1.continuous
  obtain ⟨Cφ, hCφ⟩ := exists_abs_le_torusRep (d := d) hφ
  refine integrable_sq_mul (measurable_of_lift hF1.continuous) hCf
    (integrable_of_abs_le (Finset.measurable_sum _ fun i _ => measurable_torusRep_comp hφ i)
      (C := N * Cφ) fun X => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |φ (torusRep d (X i))| ≤ ∑ _i : Fin N, Cφ := sum_le_sum fun i _ => hCφ _
    _ = N * Cφ := by simp

lemma measurable_pairRho (i k : Fin N) :
    Measurable (fun X : Configuration d N => pairRho X i k) := by
  unfold pairRho
  exact continuous_norm.measurable.comp
    (measurable_shortLift.comp ((measurable_pi_apply i).sub (measurable_pi_apply k)))

lemma continuous_chiL (j : ℕ) (c : UnitAddTorus (Fin d)) :
    Continuous (fun y : E d => profL d j c y ^ 2) :=
  ((contDiff_profL j c).continuous).pow 2

lemma chiP_rep (j : ℕ) (c x : UnitAddTorus (Fin d)) :
    chiP d j c x = profL d j c (torusRep d x) ^ 2 := by
  rw [← chiP_proj, TorusKernel.torusProj_torusRep]

lemma chiP_le_one' (j : ℕ) (c x : UnitAddTorus (Fin d)) : chiP d j c x ≤ 1 :=
  MidTestCost.chiP_le_one j c x

/-- The reserved gain is Gibbs integrable (`t < d`). -/
theorem integrable_closeGain (hd : 2 ≤ d) {s a β : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) {b : UnitAddTorus (Fin d) → ℝ}
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z))) {t : ℝ} (htd : t < (d : ℝ)) (j : ℕ)
    (c : UnitAddTorus (Fin d)) (c₁ : ℝ) (mexp : ℕ) :
    Integrable (fun X => closeGain d j c s t c₁ mexp X) (smoothLaw d s a N β b) := by
  obtain ⟨hq, hq0, hqb, hqm, Q, hqQ⟩ := expRef_facts hb
  have : IsFiniteMeasure (smoothLaw d s a N β b) :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hr0 : 0 < r := by positivity
  set ε : ℝ := c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp
  unfold closeGain
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
  by_cases hik : i < k
  · simp only [hik, if_true]
    have hint : Integrable (fun X : Configuration d N => r ^ (t - s) * torusDist (X i) (X k) ^ (-t))
        (smoothLaw d s a N β b) :=
      (integrable_torusDist_rpow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ htd
        hik.ne).const_mul _
    refine hint.mono' ?_ (ae_of_all _ fun X => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.ite (measurableSet_le (measurable_pairRho i k) measurable_const) ?_
        measurable_const
      have hχ : Measurable (fun X : Configuration d N => chiP d j c (X i)) := by
        simp only [chiP_rep]
        exact measurable_torusRep_comp (continuous_chiL j c) i
      exact (measurable_const.mul hχ).mul ((measurable_pairRho i k).pow_const _)
    · have hρ := pairRho_nonneg X i k
      have hχ0 : 0 ≤ chiP d j c (X i) := sq_nonneg _
      have hχ1 := chiP_le_one' j c (X i)
      have hD : torusDist (X i) (X k) = pairRho X i k := torusDist_eq _ _
      rw [hD]
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        have h1 : 0 ≤ r ^ (t - s) * pairRho X i k ^ (-t) := by positivity
        calc r ^ (t - s) * chiP d j c (X i) * pairRho X i k ^ (-t)
            = chiP d j c (X i) * (r ^ (t - s) * pairRho X i k ^ (-t)) := by ring
          _ ≤ 1 * (r ^ (t - s) * pairRho X i k ^ (-t)) := by gcongr
          _ = _ := one_mul _
      · simp only [norm_zero]; positivity
  · simp only [hik, if_false]
    exact integrable_zero _ _ _

/-- The per-cube identity for the two IBP summands and the reserved gain. -/
theorem cube_ibp (hd : 2 ≤ d) {s a β : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hβ : 0 ≤ β) {b b₂ b₃ : UnitAddTorus (Fin d) → ℝ}
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (hb₂ : ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)))
    (hb₃ : ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)))
    (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ R lam cg : ℝ) (G : Configuration d N → ℝ)
    (hG : Integrable G (smoothLaw d s a N β b))
    {F : Configuration d N → ℝ} (hF : F ∈ SmoothCore d N) :
    let A := lam * aJ d ξ R
    let corr : (E d) → ℝ := fun y => A * profL d j c y *
      (fderiv ℝ (fun z => b₂ (torusProj d z)) y (gradient (profL d j c) y) +
        fderiv ℝ (fun z => b₃ (torusProj d z)) y (gradient (profL d j c) y))
    let Φ : Configuration d N → ℝ := fun X =>
      commonDeriv (bgField d j c A b₂) (Upot d s a N β b) X +
        commonDeriv (bgField d j c A b₃) (Upot d s a N β b) X -
        ∑ i, corr (torusRep d (X i)) + cg * (β * G X)
    Integrable (fun X => F X ^ 2 * (∑ i, (secVar d j c ξ R lam (b₂ ∘ torusProj d)
        (torusRep d (X i)) + secVar d j c ξ R lam (b₃ ∘ torusProj d) (torusRep d (X i))) +
        cg * (β * G X))) (smoothLaw d s a N β b) ∧
    Integrable (fun X => F X ^ 2 * Φ X) (smoothLaw d s a N β b) ∧
    Integrable (fun X => F X * commonDeriv (bgField d j c A b₂) F X) (smoothLaw d s a N β b) ∧
    Integrable (fun X => F X * commonDeriv (bgField d j c A b₃) F X) (smoothLaw d s a N β b) ∧
    ∫ X, F X ^ 2 * (∑ i, (secVar d j c ξ R lam (b₂ ∘ torusProj d)
        (torusRep d (X i)) + secVar d j c ξ R lam (b₃ ∘ torusProj d) (torusRep d (X i))) +
        cg * (β * G X)) ∂(smoothLaw d s a N β b) =
      ∫ X, F X ^ 2 * Φ X ∂(smoothLaw d s a N β b) -
        2 * ∫ X, F X * commonDeriv (bgField d j c A b₂) F X ∂(smoothLaw d s a N β b) -
        2 * ∫ X, F X * commonDeriv (bgField d j c A b₃) F X ∂(smoothLaw d s a N β b) := by
  intro A corr Φ
  set P := smoothLaw d s a N β b
  obtain ⟨hq, hq0, hqb, hqm, Q, hqQ⟩ := expRef_facts hb
  have : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  obtain ⟨a2, b2, c2, e2⟩ := bg_ibp (N := N) hd hs hsd ha hβ hb j c A hb₂ hF
  obtain ⟨a3, b3, c3, e3⟩ := bg_ibp (N := N) hd hs hsd ha hβ hb j c A hb₃ hF
  have hcorr : Continuous corr := by
    have hp : Continuous (profL d j c) := (contDiff_profL j c).continuous
    have hg : Continuous (gradient (profL d j c)) :=
      (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
        ((contDiff_profL j c).continuous_fderiv (by simp))
    have h2 : Continuous (fderiv ℝ (fun z => b₂ (torusProj d z))) := hb₂.continuous_fderiv (by simp)
    have h3 : Continuous (fderiv ℝ (fun z => b₃ (torusProj d z))) := hb₃.continuous_fderiv (by simp)
    exact (continuous_const.mul hp).mul ((h2.clm_apply hg).add (h3.clm_apply hg))
  have hF1 := contDiff_one_of_smoothCore hF
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hF1.continuous
  have iC : Integrable (fun X => F X ^ 2 * ∑ i, corr (torusRep d (X i))) P :=
    integrable_sq_mul_sum_rep hF hcorr
  have iG : Integrable (fun X => F X ^ 2 * (cg * (β * G X))) P :=
    integrable_sq_mul (measurable_of_lift hF1.continuous) hCf ((hG.const_mul β).const_mul cg)
  set Rr : Configuration d N → ℝ := fun X =>
    F X ^ 2 * (cg * (β * G X)) - F X ^ 2 * ∑ i, corr (torusRep d (X i))
  have iR : Integrable Rr P := iG.sub iC
  -- pointwise identities
  have hpt1 : ∀ X : Configuration d N, F X ^ 2 * (∑ i, (secVar d j c ξ R lam (b₂ ∘ torusProj d)
      (torusRep d (X i)) + secVar d j c ξ R lam (b₃ ∘ torusProj d) (torusRep d (X i))) +
      cg * (β * G X)) =
      F X ^ 2 * commonDiv (bgField d j c A b₂) X + F X ^ 2 * commonDiv (bgField d j c A b₃) X +
        Rr X := by
    intro X
    simp only [Rr, commonDiv, corr]
    have e : ∀ i, secVar d j c ξ R lam (b₂ ∘ torusProj d) (torusRep d (X i)) +
        secVar d j c ξ R lam (b₃ ∘ torusProj d) (torusRep d (X i)) =
        torusDiv (bgField d j c A b₂) (X i) + torusDiv (bgField d j c A b₃) (X i) -
          A * profL d j c (torusRep d (X i)) *
            (fderiv ℝ (fun z => b₂ (torusProj d z)) (torusRep d (X i))
              (gradient (profL d j c) (torusRep d (X i))) +
            fderiv ℝ (fun z => b₃ (torusProj d z)) (torusRep d (X i))
              (gradient (profL d j c) (torusRep d (X i)))) := by
      intro i
      rw [secVar_eq_torusDiv j c ξ R lam hb₂, secVar_eq_torusDiv j c ξ R lam hb₃]
      ring
    simp only [e, sum_sub_distrib, sum_add_distrib]
    ring
  have hpt2 : ∀ X : Configuration d N, F X ^ 2 * Φ X =
      F X ^ 2 * commonDeriv (bgField d j c A b₂) (Upot d s a N β b) X +
        F X ^ 2 * commonDeriv (bgField d j c A b₃) (Upot d s a N β b) X + Rr X := by
    intro X; simp only [Φ, Rr]; ring
  have i1 : Integrable (fun X => F X ^ 2 * commonDiv (bgField d j c A b₂) X +
      F X ^ 2 * commonDiv (bgField d j c A b₃) X + Rr X) P := (b2.add b3).add iR
  have i2 : Integrable (fun X => F X ^ 2 * commonDeriv (bgField d j c A b₂) (Upot d s a N β b) X +
      F X ^ 2 * commonDeriv (bgField d j c A b₃) (Upot d s a N β b) X + Rr X) P :=
    (c2.add c3).add iR
  refine ⟨i1.congr (ae_of_all _ fun X => (hpt1 X).symm),
    i2.congr (ae_of_all _ fun X => (hpt2 X).symm), a2, a3, ?_⟩
  have b23 : Integrable (fun X => F X ^ 2 * commonDiv (bgField d j c A b₂) X +
      F X ^ 2 * commonDiv (bgField d j c A b₃) X) P := b2.add b3
  have c23 : Integrable (fun X => F X ^ 2 * commonDeriv (bgField d j c A b₂) (Upot d s a N β b) X +
      F X ^ 2 * commonDeriv (bgField d j c A b₃) (Upot d s a N β b) X) P := c2.add c3
  rw [integral_congr_ae (ae_of_all _ hpt1), integral_congr_ae (ae_of_all _ hpt2),
    integral_add b23 iR, integral_add b2 b3, integral_add c23 iR,
    integral_add c2 c3, e2, e3]
  ring

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
