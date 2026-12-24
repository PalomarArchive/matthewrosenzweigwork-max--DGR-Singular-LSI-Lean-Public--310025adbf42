module

public import RieszPoincare.Providers.SmoothCase.MidFreq.Bounds
public import RieszPoincare.Providers.SmoothCase.MidFreq.Damping
public import RieszPoincare.Providers.TorusPair.RegBackground

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middle#frequency-limit` (source §2.5, L1070–L1078): `FrequencyLimitStmt`

`eq:general-second` for the full localized family (all `|k| ≥ R`), with integrable left side.

**Proof-route deviation (recorded).** The source applies `eq:general-second` to finite radial
cutoffs of the family and passes to the upper frequency limit by dominated convergence.  We
apply the audited per-field `eq:general-second` (`TorusIBP.torus_general_second`, common
deformation form) to *each* member `v` and sum over the countable family directly
(`integral_tsum` / `hasSum_integral_of_summable_integral_norm`): with `w_k = |k|^{-d-ξ}`,
summable over the family,
* `|F²(D_v div D_v - D_v² U)| ≤ w_k G` a.e. with `G = C_F²(N C + M)`,
  `M = N A₀ + β N⁻¹ ∑_{i<k} (A₁ ρ^{-s-1} + A₂ ρ^{-s-2})` (`MidFreq/Bounds.lean`);
* `G` is integrable: for `β > 0` by **collision damping** (`MidFreq/Damping.lean`,

  part vanishes;
* `|D_v F|² ≤ w_k N C`.
This is the same dominated-convergence argument (the partial sums over finite subfamilies are
dominated by `(∑ w_k) G`), organised as an interchange of `∫` and `∑'`.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MidFreq

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase

variable {d N : ℕ}

/-- `eq:general-second` for one common deformation, keeping the integrability facts of the
audited `torus_general_second`. -/
lemma common_general_second_int (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ContDiff ℝ 2 (fun z => v (torusProj d z)))
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    Integrable (fun X => h X ^ 2 *
      (commonDeriv v (commonDiv v) X - commonDeriv v (commonDeriv v U) X)) P ∧
    Integrable (fun X => commonDeriv v h X ^ 2) P ∧
    ∫ X, h X ^ 2 * (commonDeriv v (commonDiv v) X - commonDeriv v (commonDeriv v U) X) ∂P ≤
      ∫ X, commonDeriv v h X ^ 2 ∂P := by
  intro P U
  obtain ⟨i1, i2, -, -, h2⟩ := torus_general_second (N := N) hd hs hsd ha hβ q hq hq0 h hh
    (commonField v) (contDiff_commonField_lift hv)
  rw [commonField_eq v (hv.differentiable two_ne_zero)] at i1 h2
  exact ⟨i1, i2, h2⟩

/-- The weights `w_k` are summable over the localized family. -/
lemma summable_locWeight (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) :
    Summable (fun v : LocIdx d R => rieszWeight d ξ v.1.1) := by
  obtain ⟨W, -, hW⟩ := rieszWeight_sum_le hd hξ
  have hs : Summable (rieszWeight d ξ) :=
    summable_of_sum_le (fun k => rieszWeight_nonneg ξ k) hW
  have hs' : Summable (fun k : HighFreq d R => rieszWeight d ξ k.1) := hs.subtype _
  rw [summable_prod_of_nonneg (fun _ => rieszWeight_nonneg ξ _)]
  refine ⟨fun k => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact hs'.mul_left _

/-- The pair majorant `M(X) = N A₀ + β N⁻¹ ∑_{i<k} (A₁ ρ^{-s-1} + A₂ ρ^{-s-2})`. -/
noncomputable def majM (d N : ℕ) (s β A₀ A₁ A₂ : ℝ) (X : Configuration d N) : ℝ :=
  N * A₀ + β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then
    A₁ * torusDist (X i) (X k) ^ (-(s + 1)) + A₂ * torusDist (X i) (X k) ^ (-(s + 2)) else 0)

/-- **`eq:middle#frequency-limit`** (L1070–L1078). -/
theorem frequencyLimit : FrequencyLimitStmt := by
  intro d hd s a hs hsd ha ξ hξ hξ2 N β hβ b hb j c R hR F hF
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hq, hq0, -, hqm, Q, hqQ⟩ := expRef_facts hb
  have : IsFiniteMeasure (smoothLaw d s a N β b) :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  have hF1 : ContDiff ℝ 1 (fun y => F (ConfigurationLift d N y)) :=
    (show ContDiff ℝ ∞ (fun y => F (ConfigurationLift d N y)) from hF).of_le
      (by exact_mod_cast RieszPoincare.Providers.TorusCrs.nat_le_inf 1)
  have hq2 : ContDiff ℝ 2 (fun z => (fun x => Real.exp (b x)) (TorusLift d z)) :=
    hq.of_le (by exact_mod_cast RieszPoincare.Providers.TorusCrs.nat_le_inf 2)
  obtain ⟨CF, hCF⟩ := exists_abs_le_of_lift hF1.continuous
  obtain ⟨CgF, hCgF⟩ := exists_norm_coordinateGradient_le hF1
  obtain ⟨Cd, -, hCd⟩ := abs_divDer_le j c ξ hR (d := d)
  obtain ⟨A₀, A₁, A₂, -, -, -, hAU⟩ := abs_secondU_le hd hs hsd ha hβ hb j c ξ hR
  set P := smoothLaw d s a N β b with hPdef
  set U := Upot d s a N β b with hUdef
  set V := locField d j c ξ R with hVdef
  set wt : LocIdx d R → ℝ := fun v => rieszWeight d ξ v.1.1 with hwtdef
  have hwt0 : ∀ v, 0 ≤ wt v := fun v => rieszWeight_nonneg ξ _
  have hwts : Summable wt := summable_locWeight hd1 hξ R
  set A : LocIdx d R → Configuration d N → ℝ := fun v X => F X ^ 2 *
    (commonDeriv (V v) (commonDiv (N := N) (V v)) X - commonDeriv (V v) (commonDeriv (V v) U) X)
    with hAdef
  set B : LocIdx d R → Configuration d N → ℝ := fun v X => commonDeriv (V v) F X ^ 2 with hBdef
  set G : Configuration d N → ℝ := fun X => CF ^ 2 * (N * Cd + majM d N s β A₀ A₁ A₂ X)
    with hGdef
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  -- per-field `eq:general-second`
  have hper : ∀ v, Integrable (A v) P ∧ Integrable (B v) P ∧
      ∫ X, A v X ∂P ≤ ∫ X, B v X ∂P := fun v => by
    have hv2 : ContDiff ℝ 2 (fun z => V v (torusProj d z)) :=
      (contDiff_locField_lift j c ξ v).of_le (by exact_mod_cast RieszPoincare.Providers.TorusCrs.nat_le_inf 2)
    have h := common_general_second_int (N := N) hd hs0 hsd ha hβ (fun x => Real.exp (b x)) hq2
      (fun x => Real.exp_pos _) (V v) hv2 F hF1
    simp only at h
    rw [upot_eq] at h
    exact h
  -- pointwise domination
  have hAb : ∀ v, ∀ᵐ X ∂P, |A v X| ≤ wt v * G X := fun v => by
    filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0)
      (fun x => Real.exp (b x)) β] with X hX
    have h1 := hCd N v X
    have h2 := hAU N v X hX
    have hF2 : F X ^ 2 ≤ CF ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCF X) 2
    simp only [hAdef, hGdef]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hdiff := (abs_sub _ _).trans (add_le_add h1 h2)
    calc F X ^ 2 * |commonDeriv (V v) (commonDiv (N := N) (V v)) X -
          commonDeriv (V v) (commonDeriv (V v) U) X|
        ≤ CF ^ 2 * (rieszWeight d ξ v.1.1 * (N * Cd) + rieszWeight d ξ v.1.1 *
            majM d N s β A₀ A₁ A₂ X) :=
          mul_le_mul hF2 hdiff (abs_nonneg _) (sq_nonneg _)
      _ = wt v * (CF ^ 2 * (N * Cd + majM d N s β A₀ A₁ A₂ X)) := by simp only [hwtdef]; ring
  have hBb : ∀ v X, B v X ≤ wt v * (N * CgF ^ 2) := fun v X => sq_commonDeriv_le j c ξ hCgF v X
  -- the majorant is integrable (collision damping)
  have hM : Integrable (majM d N s β A₀ A₁ A₂) P := by
    rcases hβ.eq_or_lt with h0 | hpos
    · have e : majM d N s β A₀ A₁ A₂ = fun _ => (N : ℝ) * A₀ := by
        funext X; simp [majM, ← h0]
      rw [e]; exact integrable_const _
    · refine (integrable_const _).add (((integrable_pairSum fun i k hik => ?_).const_mul _).const_mul _)
      exact ((integrable_torusDist_rpow_damped hd hs hsd ha hpos hqm (fun x => (hq0 x).le) hqQ
        (by linarith : (0 : ℝ) ≤ s + 1) hik.ne).const_mul A₁).add
        ((integrable_torusDist_rpow_damped hd hs hsd ha hpos hqm (fun x => (hq0 x).le) hqQ
        (by linarith : (0 : ℝ) ≤ s + 2) hik.ne).const_mul A₂)
  have hG : Integrable G P := ((integrable_const _).add hM).const_mul _
  -- summability of the integrals
  have hAsum : Summable (fun v => ∫ X, ‖A v X‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun v => integral_nonneg fun X => norm_nonneg _)
      (fun v => ?_) (hwts.mul_right (∫ X, G X ∂P))
    rw [← integral_const_mul]
    exact integral_mono_ae (hper v).1.norm (hG.const_mul _)
      ((hAb v).mono fun X h => by simp only [Real.norm_eq_abs]; exact h)
  have hBsum : Summable (fun v => ∫ X, ‖B v X‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun v => integral_nonneg fun X => norm_nonneg _)
      (fun v => ?_) (hwts.mul_right (∫ _X, (N : ℝ) * CgF ^ 2 ∂P))
    rw [← integral_const_mul]
    exact integral_mono (hper v).2.1.norm (integrable_const _) fun X => by
      simp only [hBdef]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hBb v X
  have hAhas := hasSum_integral_of_summable_integral_norm (fun v => (hper v).1) hAsum
  have hBhas := hasSum_integral_of_summable_integral_norm (fun v => (hper v).2.1) hBsum
  -- identification of the left integrand
  have hAe : ∀ᵐ X ∂P, F X ^ 2 * (famDivDer (N := N) V X - famSecond V U X) = ∑' v, A v X := by
    filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0)
      (fun x => Real.exp (b x)) β] with X hX
    have s1 : Summable (fun v => commonDeriv (V v) (commonDiv (N := N) (V v)) X) :=
      Summable.of_norm_bounded (hwts.mul_right ((N : ℝ) * Cd)) fun v => by
        rw [Real.norm_eq_abs]; exact hCd N v X
    have s2 : Summable (fun v => commonDeriv (V v) (commonDeriv (V v) U) X) :=
      Summable.of_norm_bounded (hwts.mul_right (majM d N s β A₀ A₁ A₂ X)) fun v => by
        rw [Real.norm_eq_abs]; exact hAU N v X hX
    simp only [hAdef, famDivDer, famSecond]
    rw [← s1.tsum_sub s2, ← tsum_mul_left]
  have hmeas : AEStronglyMeasurable (fun X => ∑' v, A v X) P :=
    AEStronglyMeasurable.tsum fun v => (hper v).1.1
  have hbd : ∀ᵐ X ∂P, ‖∑' v, A v X‖ ≤ (∑' v, wt v) * G X := by
    filter_upwards [ae_all_iff.2 hAb] with X hX
    calc ‖∑' v, A v X‖ ≤ ∑' v, wt v * G X :=
          tsum_of_norm_bounded (hwts.mul_right (G X)).hasSum fun v => by
            rw [Real.norm_eq_abs]; exact hX v
      _ = (∑' v, wt v) * G X := tsum_mul_right
  have hintA : Integrable (fun X => ∑' v, A v X) P :=
    Integrable.mono' (hG.const_mul (∑' v, wt v)) hmeas hbd
  refine ⟨hintA.congr (hAe.mono fun X h => h.symm), ?_⟩
  rw [integral_congr_ae hAe]
  exact hasSum_le (fun v => (hper v).2.2) hAhas hBhas

end RieszPoincare.Providers.SmoothCase.MidFreq
