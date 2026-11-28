import RieszPoincare.Providers.EuclidBulkCore.Basic

/-!
# Assembly of `EuclideanCenteredCore` from the node Props (E-13)

`euclideanCenteredCore_of_parts` proves `EuclideanCenteredCore` (`EuclidBulk/Reduction.lean`)
from the four top-level node Props of `Interfaces.lean`.  This is the last paragraph of the proof
of `pr:euclidean-bulk` (L2511): "The replacement gap proves the asserted centered bulk bound after
multiplication by `P(Ω_N^N)`.  At the finitely many smaller `N`, the fixed-number rectangle
estimate applies to the entire bounded `Ω_N`."

For `N ≥ N₀` (`ReplacementGapStmt`, `JComparisonStmt`, `CondVarSumStmt`):
`∫_{G_N} |f - E_P[f|G_N]|² dP = P(Ω_N^N) p Var_{P*} f ≤ P(Ω_N^N) C_gap p J(f)
  ≤ P(Ω_N^N) C_gap C_cv ℰ_{P^Ω}(f) ≤ C_gap C_cv ℰ_P(f)`, using `Z_Y ≤ 1`.
For `2 ≤ N < N₀` (`SmallNStmt`): `E_P[f|Ω_N^N]` is a comparison constant on `G_N ⊆ Ω_N^N`, so
`∫_{G_N} |f - E_P[f|G_N]|² dP ≤ P(Ω_N^N) Var_{P^Ω} f ≤ C_N ℰ_P(f)`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidBulkCore

open RieszPoincare.Providers.EuclidBulk

/-! ### Bounds used in the assembly -/

section Bounds

variable {d N : ℕ}

lemma tagZ_le_one {s b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (q : OneParticle d → ℝ) (i : Fin N)
    (X : Fin N → OneParticle d) : tagZ d N s b β q i X ≤ 1 := by
  have hσ : (bulkSigma d N q).real Set.univ ≤ 1 := by
    rw [measureReal_def]
    have : bulkSigma d N q Set.univ ≤ 1 := by unfold bulkSigma; exact prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hU : ∀ z, 0 ≤ tagPot s b β i X z := fun z =>
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ =>
      mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _))
  have : IsFiniteMeasure (bulkSigma d N q) := by unfold bulkSigma; infer_instance
  calc tagZ d N s b β q i X ≤ ∫ _z, (1 : ℝ) ∂bulkSigma d N q :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)
          (integrable_const _) (Filter.Eventually.of_forall fun z =>
            Real.exp_le_one_iff.2 (by linarith [hU z]))
    _ = (bulkSigma d N q).real Set.univ := by simp
    _ ≤ 1 := hσ

lemma tagZ_nonneg {s b β : ℝ} (q : OneParticle d → ℝ) (i : Fin N) (X : Fin N → OneParticle d) :
    0 ≤ tagZ d N s b β q i X :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- Energy on `Ω_N^N` versus the full energy: `P(Ω_N^N) ℰ_{P^Ω}(F) ≤ ℰ_P(F)`. -/
lemma cube_energy_le {s b β : ℝ} (q : OneParticle d → ℝ)
    [IsFiniteMeasure (bulkLaw d N s b β q)] {F : ParticleConfig d N → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    (piLaw d N s b β q).real (cubePi d N) * cubeEnergy d N s b β q F ≤
      PhysicalEnergy (bulkLaw d N s b β q) F := by
  have : IsFiniteMeasure (piLaw d N s b β q) := by rw [piLaw]; infer_instance
  have hgc : Continuous (EuclideanGradient F) := by
    have h1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
    unfold EuclideanGradient gradient
    exact (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm.continuous.comp h1
  have hgs : HasCompactSupport (EuclideanGradient F) := by
    unfold EuclideanGradient gradient
    exact (hFc.fderiv (𝕜 := ℝ)).comp_left (by simp)
  obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support hgs
  have hint : Integrable (fun Y : Fin N → OneParticle d => ‖EuclideanGradient F (cfgOf Y)‖ ^ 2)
      (piLaw d N s b β q) := by
    refine Integrable.of_bound
      ((hgc.comp continuous_cfgOf).norm.pow 2).aestronglyMeasurable (Cg ^ 2)
      (Filter.Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCg _) 2
  have hE : PhysicalEnergy (bulkLaw d N s b β q) F =
      ∫ Y, ‖EuclideanGradient F (cfgOf Y)‖ ^ 2 ∂piLaw d N s b β q := by
    rw [PhysicalEnergy, piLaw_eq, integral_map_equiv]; rfl
  rw [cubeEnergy, cubeLaw, real_mul_integral_cond, hE]
  exact setIntegral_le_integral hint
    (Filter.Eventually.of_forall fun Y => sq_nonneg ‖EuclideanGradient F (cfgOf Y)‖)

end Bounds

/-! ### The assembly -/

/-- **Assembly** (`pr:euclidean-bulk#centered-bulk-assembly` applied to `Ω_N`, multiplied by
`P(Ω_N^N)`, with the small-`N` case; L2511): the four top-level node Props imply
`EuclideanCenteredCore`. -/
theorem euclideanCenteredCore_of_parts (hgap : ReplacementGapStmt) (hJ : JComparisonStmt)
    (hcv : CondVarSumStmt) (hsmall : SmallNStmt) : EuclideanCenteredCore := by
  intro d s b B u hd hs hsd hb hsu hud 𝒬 qh Cg CP m hm hF
  have hset : BulkSetting d s b u 𝒬 qh Cg CP m := ⟨hd, hs, hsd, hb, hsu, hud, hm, hF⟩
  obtain ⟨K₁, M₁, hg⟩ := hgap d s b B u 𝒬 qh Cg CP m hset
  obtain ⟨K₂, M₂, hc⟩ := hcv d s b B u 𝒬 qh Cg CP m hset
  refine ⟨max (max K₁ K₂) 1, max M₁ M₂, fun K hK M hM => ?_⟩
  have hK1 : K₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hK2 : K₂ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hKpos : 0 < K := zero_lt_one.trans_le ((le_max_right _ _).trans hK)
  obtain ⟨Cgap, Ng, hCgap, hgapK⟩ := hg K hK1 M ((le_max_left _ _).trans hM)
  obtain ⟨Ccv, Nc, hCcv, hcvK⟩ := hc K hK2 M ((le_max_right _ _).trans hM)
  set N₀ := max Ng Nc with hN₀
  -- the small-`N` constants
  set CS : ℕ → ℝ := fun N => if h : 2 ≤ N then
    Classical.choose (hsmall d s b B u 𝒬 qh Cg CP m hset N h) else 0 with hCSdef
  have hCS0 : ∀ N, 0 ≤ CS N := by
    intro N
    simp only [hCSdef]
    split_ifs with h
    · exact (Classical.choose_spec (hsmall d s b B u 𝒬 qh Cg CP m hset N h)).1
    · exact le_rfl
  have hSum0 : 0 ≤ ∑ N ∈ Finset.range N₀, CS N := Finset.sum_nonneg fun N _ => hCS0 N
  refine ⟨Cgap * Ccv + ∑ N ∈ Finset.range N₀, CS N,
    add_nonneg (mul_nonneg hCgap hCcv) hSum0, fun N hN β hβ hβB q hq F hFs hFc => ?_⟩
  -- the laws
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have hP : IsProbabilityMeasure (bulkLaw d N s b β q) :=
    (RieszPoincare.Providers.Norm.gibbsLaw_density_isProbability (N := N) (by omega) hs
      (by positivity) q (fun x => (hq0 x).le) hq1).1
  have hPπ : IsProbabilityMeasure (piLaw d N s b β q) := by
    rw [piLaw]; exact Measure.isProbabilityMeasure_map measurable_ofCfg.aemeasurable
  set P := bulkLaw d N s b β q with hPdef
  set Pπ := piLaw d N s b β q with hPπdef
  set f : (Fin N → OneParticle d) → ℝ := F ∘ cfgOf with hfdef
  have hfm : Measurable f := (hFs.continuous.comp continuous_cfgOf).measurable
  obtain ⟨cF, hcF⟩ := hFs.continuous.bounded_above_of_compact_support hFc
  have hfb : ∃ c : ℝ, ∀ X, |f X| ≤ c := ⟨cF, fun X => by
    rw [← Real.norm_eq_abs]; exact hcF _⟩
  have hEP : 0 ≤ PhysicalEnergy P F := integral_nonneg fun X => sq_nonneg _
  have hEc : 0 ≤ cubeEnergy d N s b β q F := integral_nonneg fun X => sq_nonneg _
  have hcube := cube_energy_le (s := s) (b := b) (β := β) q hFs hFc
  have hPc0 : 0 ≤ Pπ.real (cubePi d N) := measureReal_nonneg
  -- transfer the left side to labelled positions
  set S := cubePi d N ∩ admPi d N s K u M with hSdef
  have hLHS : ∫ X in bulkGood d s K u M N,
        (F X - (∫ Y in bulkGood d s K u M N, F Y ∂P) / P.real (bulkGood d s K u M N)) ^ 2 ∂P =
      ∫ Y in S, (f Y - (∫ Z in S, f Z ∂Pπ) / Pπ.real S) ^ 2 ∂Pπ := by
    have hpre : (cfgEquiv d N) ⁻¹' S = bulkGood d s K u M N := preimage_good s K u M
    have hreal : Pπ.real S = P.real (bulkGood d s K u M N) := by
      rw [hPπdef, piLaw_eq, measureReal_def, measureReal_def, MeasurableEquiv.map_apply, hpre]
    rw [hreal, hPπdef, piLaw_eq, setIntegral_map_equiv, setIntegral_map_equiv, hpre]
    rfl
  rw [hLHS]
  by_cases hNN : N₀ ≤ N
  · -- large `N`
    have hS : MeasurableSet S := measurableSet_cubePi.inter (measurableSet_admPi s K u M)
    have hstar : cond Pπ S = starLaw d N s b β K u M q := by
      rw [starLaw, cubeLaw, cond_cond_eq_cond_inter measurableSet_cubePi
        (measurableSet_admPi s K u M)]
    have hPS : Pπ.real S = Pπ.real (cubePi d N) * (cubeLaw d N s b β q).real (admPi d N s K u M) :=
      (real_mul_cond_real Pπ measurableSet_cubePi _).symm
    rw [setIntegral_centered_eq Pπ S hfm, hstar, hPS]
    set p := (cubeLaw d N s b β q).real (admPi d N s K u M) with hpdef
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hgap1 := hgapK N ((le_max_left _ _).trans hNN) β hβ hβB q hq f hfm hfb
    have hJ1 := hJ d s b B u 𝒬 qh Cg CP m hset K hKpos M N hN β hβ hβB q hq f hfm hfb
    have hcv1 := hcvK N ((le_max_right _ _).trans hNN) β hβ hβB q hq F hFs hFc
    have hmid : ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
          (fun X => tagZ d N s b β q i X * tagVar d N s b β q f i X) X)
          ∂cubeLaw d N s b β q ≤
        ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
          (tagVar d N s b β q (F ∘ cfgOf) i) X) ∂cubeLaw d N s b β q := by
      refine Finset.sum_le_sum fun i _ => lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
      by_cases hX : X ∈ {X | extAdm s K u M i X}
      · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX]
        exact mul_le_of_le_one_left (variance_nonneg _ _) (tagZ_le_one hb.le hβ q i X)
      · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX]
    have hpJ : p * replJ d N s b β K u M q f ≤ Ccv * cubeEnergy d N s b β q F := by
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCcv hEc)]
      exact hJ1.trans (hmid.trans hcv1)
    have hR : Pπ.real (cubePi d N) * Ccv * cubeEnergy d N s b β q F ≤ Ccv * PhysicalEnergy P F := by
      rw [mul_comm (Pπ.real (cubePi d N)) Ccv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcube hCcv
    calc Pπ.real (cubePi d N) * p * Var[f; starLaw d N s b β K u M q]
        ≤ Pπ.real (cubePi d N) * p * (Cgap * replJ d N s b β K u M q f) :=
          mul_le_mul_of_nonneg_left hgap1 (mul_nonneg hPc0 hp0)
      _ = Pπ.real (cubePi d N) * Cgap * (p * replJ d N s b β K u M q f) := by ring
      _ ≤ Pπ.real (cubePi d N) * Cgap * (Ccv * cubeEnergy d N s b β q F) :=
          mul_le_mul_of_nonneg_left hpJ (mul_nonneg hPc0 hCgap)
      _ = Cgap * (Pπ.real (cubePi d N) * Ccv * cubeEnergy d N s b β q F) := by ring
      _ ≤ Cgap * (Ccv * PhysicalEnergy P F) := mul_le_mul_of_nonneg_left hR hCgap
      _ ≤ (Cgap * Ccv + ∑ N ∈ Finset.range N₀, CS N) * PhysicalEnergy P F := by
          nlinarith [mul_nonneg hSum0 hEP]
  · -- small `N`
    have hNlt : N < N₀ := lt_of_not_ge hNN
    obtain ⟨-, hCSN⟩ := Classical.choose_spec (hsmall d s b B u 𝒬 qh Cg CP m hset N hN)
    have hCSeq : CS N = Classical.choose (hsmall d s b B u 𝒬 qh Cg CP m hset N hN) := by
      simp only [hCSdef, dif_pos hN]
    have hvar := hCSN β hβ hβB q hq F hFs hFc
    rw [← hCSeq] at hvar
    have hle : CS N ≤ Cgap * Ccv + ∑ N ∈ Finset.range N₀, CS N := by
      have := Finset.single_le_sum (fun N _ => hCS0 N) (Finset.mem_range.2 hNlt)
      linarith [mul_nonneg hCgap hCcv]
    have hfi : IntegrableOn (fun Y => (f Y - (∫ Z in cubePi d N, f Z ∂Pπ) /
        Pπ.real (cubePi d N)) ^ 2) (cubePi d N) Pπ := by
      refine Integrable.of_bound
        ((hfm.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((cF + |(∫ Z in cubePi d N, f Z ∂Pπ) / Pπ.real (cubePi d N)|) ^ 2)
        (Filter.Eventually.of_forall fun Y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (abs_sub _ _).trans ?_
      have : |f Y| ≤ cF := by rw [← Real.norm_eq_abs]; exact hcF _
      linarith
    calc ∫ Y in S, (f Y - (∫ Z in S, f Z ∂Pπ) / Pπ.real S) ^ 2 ∂Pπ
        ≤ ∫ Y in S, (f Y - (∫ Z in cubePi d N, f Z ∂Pπ) / Pπ.real (cubePi d N)) ^ 2 ∂Pπ :=
          setIntegral_centered_le_const Pπ S hfm _
      _ ≤ ∫ Y in cubePi d N, (f Y - (∫ Z in cubePi d N, f Z ∂Pπ) /
            Pπ.real (cubePi d N)) ^ 2 ∂Pπ :=
          setIntegral_mono_set hfi (Filter.Eventually.of_forall fun Y => sq_nonneg _)
            (Filter.Eventually.of_forall Set.inter_subset_left)
      _ = Pπ.real (cubePi d N) * Var[f; cubeLaw d N s b β q] := by
          rw [setIntegral_centered_eq Pπ _ hfm]; rfl
      _ ≤ Pπ.real (cubePi d N) * (CS N * cubeEnergy d N s b β q F) :=
          mul_le_mul_of_nonneg_left hvar hPc0
      _ = CS N * (Pπ.real (cubePi d N) * cubeEnergy d N s b β q F) := by ring
      _ ≤ CS N * PhysicalEnergy P F := mul_le_mul_of_nonneg_left hcube (hCS0 N)
      _ ≤ (Cgap * Ccv + ∑ N ∈ Finset.range N₀, CS N) * PhysicalEnergy P F :=
          mul_le_mul_of_nonneg_right hle hEP

end RieszPoincare.Providers.EuclidBulkCore
