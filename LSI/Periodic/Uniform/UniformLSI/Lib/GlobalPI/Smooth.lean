module

public import Mathlib
public import UniformLSI.Lib.GlobalPI.Basic
public import UniformLSI.Lib.GlobalPI.Slice
public import UniformLSI.Lib.ReplGap.Main

/-!
# The global labeled Poincaré inequality (`thm:common-global-pi`)

For a kernel `G` as in the replacement gap with `ΔG ≤ M_G`, the laws
`P = repLaw (heatSmooth G ε) β q` satisfy `Var_P(f) ≤ C_P 𝓔_P(f)` with `C_P` depending only on
`G, M_G, B, q₋, q₊`:

* `Var_P(f) ≤ A 𝓔_J(f)` by the replacement gap for `N ≥ N_B` and the finite gap for `N < N_B`;
* `𝓔_J(f) = ∑_i P[Z_i Var_{ν_i}(f)] ≤ ∑_i P[Var_{ν_i}(f)]` since `Z_i ≤ 1`;
* `Var_{ν_i}(f) ≤ C_cond ν_i |∇_i f|²` by the uniform conditional Poincaré inequality, the one-site
  potential being the charge potential of `(β/N) ∑_{j≠i} δ_{x_j}`;
* `P ν_i = P` turns `∑_i P ν_i |∇_i f|²` into `𝓔_P(f)`.

The a.e. bounds `q₋ ≤ q_i ≤ q₊` are replaced by pointwise ones through the clamp
`max q₋ (min q_i q₊)`, which leaves the law unchanged. The closure step is
`variance_le_of_mem_closure`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.GlobalPI

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState

variable {d : ℕ}

/-- The one-site Poincaré inequality on the slices, in terms of the resampling operator. -/
theorem siteVar_le_siteOp {G : Torus d → ℝ} {Cc B qlo qhi : ℝ}
    (hCc : ∀ (η : Measure (Torus d)), η Set.univ ≤ ENNReal.ofReal B →
      ∀ (ε : ℝ≥0) (q : Torus d → ℝ), Measurable q → (∀ z, qlo ≤ q z ∧ q z ≤ qhi) →
      ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
        ∫ X, (f X - ∫ Y, f Y ∂condRef q (chargePotential G ε η)) ^ 2
            ∂condRef q (chargePotential G ε η) ≤
          Cc * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂condRef q (chargePotential G ε η))
    {N : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B) (ε : ℝ≥0) {q : Fin N → Torus d → ℝ} {qp : ℝ}
    (hs : Std (heatSmooth G ε) β q qp) (hqb : ∀ i z, qlo ≤ q i z ∧ q i z ≤ qhi)
    {f : Config d N → ℝ} (hf : IsSmoothTest f) (X : Config d N) (i : Fin N) :
    siteVar (heatSmooth G ε) β q f X i ≤
      Cc * siteOp (heatSmooth G ε) β q i (fun Z => blk (labeledGradient f hf Z) i) X := by
  have hν : siteCond (heatSmooth G ε) β q X i =
      condRef (q i) (chargePotential G ε (siteCharge β X i)) := by
    unfold siteCond
    rw [sitePot_heatSmooth_eq G ε hβ0 X i]
  have h := hCc (siteCharge β X i) (siteCharge_univ_le hβ0 hβB X i) ε (q i) (hs.qm i) (hqb i)
    (slice f X i) (isSmoothTest_slice hf X i)
  rw [← hν] at h
  have hg : ∫ Y, ‖labeledGradient (slice f X i) (isSmoothTest_slice hf X i) Y‖ ^ 2
      ∂siteCond (heatSmooth G ε) β q X i =
        ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i
          ∂siteCond (heatSmooth G ε) β q X i :=
    integral_congr_ae (Eventually.of_forall fun Y => norm_sq_labeledGradient_slice hf X i Y)
  rw [hg] at h
  have hop : ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i
      ∂siteCond (heatSmooth G ε) β q X i =
        siteOp (heatSmooth G ε) β q i (fun Z => blk (labeledGradient f hf Z) i) X :=
    integral_siteCond hs X i (fun z => blk (labeledGradient f hf (Function.update X i z)) i)
  rw [hop] at h
  exact h

/-- **Global labeled Poincaré inequality, smooth tests.** -/
theorem global_pi_smooth {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G)
    (MG : ℝ)
    (hΔG : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ MG * ∫ X, φ X ∂configHaar d 1)
    (B qlo qhi : ℝ) (hqlo : 0 < qlo) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0,
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      IsProbabilityMeasure (repLaw (heatSmooth G ε) β q) ∧
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        variance f (repLaw (heatSmooth G ε) β q) ≤
          CP * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (heatSmooth G ε) β q := by
  obtain ⟨Cc, hCc0, hCc⟩ := torus_conditional_pi d G hGm hG0 hGi MG hΔG B qlo qhi hqlo
  obtain ⟨NB, hNB⟩ := replacement_gap hGm hG0 hGe hGi hGF B qhi
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∫ x, G x ∂torusHaar d = c := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = 2 * Real.exp (B * qhi * c) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = 4 * (NB : ℝ) * Real.exp (|B * qhi * c| * (3 * NB) / 2) :=
    ⟨_, rfl⟩
  have hA1p : 0 ≤ A1 := by rw [hA1]; positivity
  have hA2p : 0 ≤ A2 := by rw [hA2]; positivity
  refine ⟨(A1 + A2) * Cc, mul_nonneg (add_nonneg hA1p hA2p) hCc0, ?_⟩
  intro N hN β hβ0 hβB ε q hqm hqb hq1
  have hN0 : 0 < N := by omega
  -- the bounds are consistent
  have hlohi : qlo ≤ qhi := by
    obtain ⟨x, hx⟩ := (hqb ⟨0, hN0⟩).exists
    exact hx.1.trans hx.2
  -- clamp the densities
  set q' : Fin N → Torus d → ℝ := fun i x => max qlo (min (q i x) qhi) with hq'
  have hq'm : ∀ i, Measurable (q' i) := fun i =>
    measurable_const.max ((hqm i).min measurable_const)
  have hq'b : ∀ i z, qlo ≤ q' i z ∧ q' i z ≤ qhi := fun i z =>
    ⟨le_max_left _ _, max_le hlohi (min_le_right _ _)⟩
  have hq'ae : ∀ i, q i =ᵐ[torusHaar d] q' i := fun i => by
    filter_upwards [hqb i] with x hx
    show q i x = max qlo (min (q i x) qhi)
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hq'1 : ∀ i, ∫ x, q' i x ∂torusHaar d = 1 := fun i => by
    rw [← integral_congr_ae (hq'ae i), hq1 i]
  have hq'p : ∀ i z, 0 ≤ q' i z ∧ q' i z ≤ qhi := fun i z =>
    ⟨hqlo.le.trans (hq'b i z).1, (hq'b i z).2⟩
  rw [repLaw_congr_ae _ _ hq'ae]
  have hs := UniformLSI.Lib.ReplGap.Std.heat hGm hG0 hGe hGi ε hβ0 hq'm hq'p hq'1
  have hprob := hs.isProb
  refine ⟨hprob, fun f hf => ?_⟩
  set P := repLaw (heatSmooth G ε) β q' with hP
  have hfm : Measurable f := measurable_of_isSmoothTest hf
  have hfb : ∃ C, ∀ X, |f X| ≤ C := exists_bound_of_isSmoothTest hf
  have hfB : BM f := ⟨hfm, hfb⟩
  have hEJ0 : 0 ≤ jumpEnergy (heatSmooth G ε) β q' f := hs.jumpEnergy_nonneg hfB
  -- the gap: `Var_P(f) ≤ (A1 + A2) 𝓔_J(f)`
  have hgap : varP P f ≤ (A1 + A2) * jumpEnergy (heatSmooth G ε) β q' f := by
    by_cases hNB' : NB ≤ N
    · have h := hNB ε N hNB' β hβ0 hβB q' hq'm hq'p hq'1 f hfm hfb
      rw [hc] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hEJ0)
      rw [hA1]
      linarith
    · have h := replacement_finite_gap hGm hG0 hGe hGi B qhi ε N β hβ0 hβB q' hq'm hq'p hq'1 f
        hfm hfb
      rw [hc] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hEJ0)
      have hNle : (N : ℝ) ≤ NB := by exact_mod_cast (not_le.1 hNB').le
      have hN1 : (0 : ℝ) ≤ (3 * N - 1) / 2 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hexp : B * qhi * c * (3 * N - 1) / 2 ≤ |B * qhi * c| * (3 * NB) / 2 := by
        have h1 : B * qhi * c * ((3 * N - 1) / 2) ≤ |B * qhi * c| * ((3 * N - 1) / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hN1
        have h2 : |B * qhi * c| * ((3 * N - 1) / 2) ≤ |B * qhi * c| * (3 * NB / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        calc B * qhi * c * (3 * N - 1) / 2 = B * qhi * c * ((3 * N - 1) / 2) := by ring
          _ ≤ |B * qhi * c| * (3 * NB / 2) := h1.trans h2
          _ = |B * qhi * c| * (3 * NB) / 2 := by ring
      have h4 : 4 * (N : ℝ) * Real.exp (B * qhi * c * (3 * N - 1) / 2) ≤ A2 := by
        rw [hA2]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hNle (by norm_num)) (Real.exp_le_exp.2 hexp)
          (Real.exp_pos _).le (by positivity)
      linarith
  -- the energy: `𝓔_J(f) ≤ Cc 𝓔_P(f)`
  set H : Fin N → Config d N → ℝ := fun i Z => blk (labeledGradient f hf Z) i with hH
  have hhB : ∀ i, BM (H i) := fun i => bm_blk_labeledGradient hf i
  have hEJ : jumpEnergy (heatSmooth G ε) β q' f ≤
      Cc * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P := by
    rw [(replacement_energy hs.gm hs.g0 hs.ge hs.gi hβ0 hq'm hq'p hq'1 hfm hfb).2]
    have hsite : ∀ i, ∫ X, siteZ (heatSmooth G ε) β q' X i * siteVar (heatSmooth G ε) β q' f X i
        ∂P ≤ Cc * ∫ X, H i X ∂P := by
      intro i
      have hop : BM (siteOp (heatSmooth G ε) β q' i (H i)) := bm_foldOp hs [i] (hhB i)
      rw [← integral_siteOp hs i (hhB i), ← integral_const_mul]
      refine integral_mono (hs.bm_Zvar hfB i).integrable (hop.const_mul Cc).integrable
        fun X => ?_
      calc siteZ (heatSmooth G ε) β q' X i * siteVar (heatSmooth G ε) β q' f X i
          ≤ siteVar (heatSmooth G ε) β q' f X i :=
            mul_le_of_le_one_left (siteVar_nonneg f X i) (hs.siteZ_le_one X i)
        _ ≤ Cc * siteOp (heatSmooth G ε) β q' i (H i) X :=
            siteVar_le_siteOp hCc hβ0 hβB ε hs hq'b hf X i
    have hsum : ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P = ∑ i, ∫ X, H i X ∂P := by
      rw [← integral_finsetSum _ fun i _ => (hhB i).integrable]
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      exact norm_sq_eq_sum_blk _
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hsite i
  have hvar : variance f P = varP P f := variance_eq_integral hfm.aemeasurable
  rw [hvar]
  calc varP P f ≤ (A1 + A2) * jumpEnergy (heatSmooth G ε) β q' f := hgap
    _ ≤ (A1 + A2) * (Cc * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hEJ (add_nonneg hA1p hA2p)
    _ = (A1 + A2) * Cc * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P := by ring

/-- **Global labeled Poincaré inequality** (`thm:common-global-pi`) on the gradient-graph
closure. -/
theorem global_pi {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G)
    (MG : ℝ)
    (hΔG : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ MG * ∫ X, φ X ∂configHaar d 1)
    (B qlo qhi : ℝ) (hqlo : 0 < qlo) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0,
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      let P := repLaw (heatSmooth G ε) β q
      ∃ _ : IsProbabilityMeasure P,
      ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
        (f, v) ∈ gradientGraphClosure P → variance (fun X => f X) P ≤ CP * ‖v‖ ^ 2 := by
  obtain ⟨CP, hCP0, hCP⟩ := global_pi_smooth hGm hG0 hGe hGi hGF MG hΔG B qlo qhi hqlo
  refine ⟨CP, hCP0, fun N hN β hβ0 hβB ε q hqm hqb hq1 => ?_⟩
  obtain ⟨hprob, hsm⟩ := hCP N hN β hβ0 hβB ε q hqm hqb hq1
  exact ⟨hprob, fun f v hfv =>
    @variance_le_of_mem_closure d N (repLaw (heatSmooth G ε) β q) hprob CP hsm f v hfv⟩

end UniformLSI.Lib.GlobalPI
