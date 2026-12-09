module

public import Mathlib
public import UniformLSI.Lib.Seeds.ShortTrig

/-!
# `LapBound` for the short kernel

For `s = d - 2` and `S_{R,ε} = e^{εΔ} S_R`: `S_R = g - K_R + M_R` with `K_R` smooth, so against
nonnegative trigonometric tests `∫ S_R Λ ≤ (a + B) ∫ φ - a φ(0)`, `B` bounding `-ΔK_R` from
below; heat smoothing and the Fejér transfer then give `LapBound S_{R,ε} ε (a + B) a` uniformly in
`ε ≥ 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ComplexOrder ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI UniformLSI.Lib.PosSplit

section ShortLap

variable {d : ℕ}

theorem integrable_of_continuous {F : Torus d → ℝ} (hF : Continuous F) :
    Integrable F (torusHaar d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact integrable_of_bound hF.measurable (C := C) fun z => by
    simpa [Real.norm_eq_abs] using hC z (Set.mem_univ z)

/-- `∫ S_R Λ ≤ (a + B) ∫ φ - a φ(0)` against nonnegative trigonometric tests, `s = d - 2`. -/
theorem short_trig_bound (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) (φ : Torus d → ℝ),
      (∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) → (∀ z, 0 ≤ φ z) →
        ∫ z, shortKernel d ((d : ℝ) - 2) a p R 0 z * trigLap κ c z ∂torusHaar d ≤
          K * ∫ z, φ z ∂torusHaar d - a * φ 0 := by
  set s : ℝ := (d : ℝ) - 2 with hs_def
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ s := by linarith
  have hsd : s < d := by linarith
  have hpR : ((d : ℝ) - s) / 2 < p := by
    have : ((d : ℝ) - s) / 2 = 1 := by rw [hs_def]; ring
    rw [this]; exact_mod_cast hp
  obtain ⟨hsm, hs0, _, hsi, _⟩ := shortKernel_regular d s a hd hs hsd ha p hpR hR 0
  obtain ⟨hLsm, _, _⟩ := longKernel_regular d s a hd hs hsd ha p hpR hR
  set L := longKernel d s a p R with hL_def
  have hLc : Continuous L := continuous_of_isSmoothTorus hLsm
  have hT : IsSmoothTest (fun X : Config d 1 => L (X 0)) := isSmoothTest_of_isSmoothTorus hLsm
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ X, |covLap (fun X : Config d 1 => L (X 0)) X| ≤ B := by
    obtain ⟨h, hhc, hh⟩ := liftCont_covLap hT
    obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hhc
    exact ⟨C, fun X => by rw [hh X, ← Real.norm_eq_abs]; exact hC X⟩
  set M := shortMass d s a p R with hM_def
  refine ⟨a + B, ?_⟩
  intro ι _ κ c φ hφ hφ0
  have hgi := integrable_kernel d s a hd hs hsd ha 0
  obtain ⟨CΛ, hCΛ0, hCΛ⟩ := exists_bound_trigLap κ c
  have hΛc := continuous_trigLap κ c
  have hgΛ : Integrable (fun z => kernel d s a hd hs hsd ha 0 z * trigLap κ c z) (torusHaar d) :=
    hgi.mul_bdd hΛc.aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hCΛ z))
  have hLΛ : Integrable (fun z => L z * trigLap κ c z) (torusHaar d) :=
    integrable_of_continuous (hLc.mul hΛc)
  have hMΛ : Integrable (fun z => M * trigLap κ c z) (torusHaar d) :=
    (integrable_of_continuous hΛc).const_mul M
  have hae : (fun z => shortKernel d s a p R 0 z * trigLap κ c z) =ᵐ[torusHaar d]
      fun z => (kernel d s a hd hs hsd ha 0 z * trigLap κ c z - L z * trigLap κ c z) +
        M * trigLap κ c z := by
    filter_upwards [ae_ne_zero (d := d) (by omega : 1 ≤ d)] with z hz
    have := longKernel_eq d s a hd hs hsd ha p hpR hR z hz
    rw [← hL_def] at this
    show _ = _
    rw [this]
    ring
  have hΦ := isSmoothTest_trig κ c hφ
  have hI0 : ∫ z, trigLap κ c z ∂torusHaar d = 0 := by
    have h0 := integral_covLap_eq_zero hΦ
    simp_rw [covLap_trig κ c hφ] at h0
    rwa [integral_config_one (trigLap κ c)] at h0
  have hLge : -(B * ∫ z, φ z ∂torusHaar d) ≤ ∫ z, L z * trigLap κ c z ∂torusHaar d := by
    have e1 : ∫ z, L z * trigLap κ c z ∂torusHaar d =
        ∫ X, L (X 0) * covLap (fun X : Config d 1 => φ (X 0)) X ∂configHaar d 1 := by
      simp_rw [covLap_trig κ c hφ]
      exact (integral_config_one (fun z => L z * trigLap κ c z)).symm
    have e2 := integral_mul_covLap_swap hT hΦ
    have hint : Integrable (fun X : Config d 1 =>
        φ (X 0) * covLap (fun X : Config d 1 => L (X 0)) X) (configHaar d 1) :=
      ((liftCont_of_isSmoothTest hΦ).mul (liftCont_covLap hT)).integrable
    have hΦi : Integrable (fun X : Config d 1 => φ (X 0)) (configHaar d 1) :=
      (liftCont_of_isSmoothTest hΦ).integrable
    have hmono : ∫ X : Config d 1, -B * φ (X 0) ∂configHaar d 1 ≤
        ∫ X, φ (X 0) * covLap (fun X : Config d 1 => L (X 0)) X ∂configHaar d 1 :=
      integral_mono (hΦi.const_mul _) hint fun X => by
        have h1 := mul_nonneg (hφ0 (X 0)) (by linarith [(abs_le.1 (hB X)).1] :
          0 ≤ covLap (fun X : Config d 1 => L (X 0)) X + B)
        nlinarith
    rw [integral_const_mul, integral_config_one φ] at hmono
    rw [e1]
    rw [e2]
    linarith
  have hsub : Integrable (fun z => kernel d s a hd hs hsd ha 0 z * trigLap κ c z -
      L z * trigLap κ c z) (torusHaar d) := hgΛ.sub hLΛ
  rw [integral_congr_ae hae, integral_add hsub hMΛ, integral_sub hgΛ hLΛ,
    integral_const_mul, hI0, mul_zero, add_zero,
    trig_pairing_kernel d s a hd hs hsd ha hs_def κ c hφ]
  linarith

/-- `LapBound S_{R,ε} ε K a` for the short kernel at `s = d - 2`, uniformly in `ε`. -/
theorem short_lapBound (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) :
    ∃ K : ℝ, ∀ ε : ℝ≥0, LapBound (shortKernel d ((d : ℝ) - 2) a p R ε) ε K a := by
  obtain ⟨K, hK⟩ := short_trig_bound hd a ha p hp hR
  refine ⟨K, fun ε => ?_⟩
  set s : ℝ := (d : ℝ) - 2 with hs_def
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ s := by linarith
  have hsd : s < d := by linarith
  have hpR : ((d : ℝ) - s) / 2 < p := by
    have : ((d : ℝ) - s) / 2 = 1 := by rw [hs_def]; ring
    rw [this]; exact_mod_cast hp
  obtain ⟨hsm, hs0, _, hsi, _⟩ := shortKernel_regular d s a hd hs hsd ha p hpR hR 0
  by_cases hε : 0 < (ε : ℝ)
  · have hfun : shortKernel d s a p R ε = heatSmooth (shortKernel d s a p R 0) ε :=
      funext fun x => shortKernel_eq_heatSmooth (by omega) hsd hpR hR hε x
    rw [hfun]
    refine lapBound_of_trigBound (measurable_heatSmooth hsm ε)
      (integrable_heatSmooth hsm hs0 hsi ε) ?_
    intro ι _ κ c φ hφ hφ0
    exact trigBound_heatSmooth hsm hs0 hsi hK hε ι κ c φ hφ hφ0
  · obtain rfl : ε = 0 := by
      have h1 : (ε : ℝ) ≤ 0 := not_lt.1 hε
      exact NNReal.coe_eq_zero.1 (le_antisymm h1 ε.2)
    obtain ⟨hsm0, _, _, hsi0, _⟩ := shortKernel_regular d s a hd hs hsd ha p hpR hR 0
    refine lapBound_of_trigBound hsm0 hsi0 ?_
    intro ι _ κ c φ hφ hφ0
    rw [heatSmooth_zero_apply]
    exact hK ι κ c φ hφ hφ0

end ShortLap

end UniformLSI.Lib.Seeds

end
