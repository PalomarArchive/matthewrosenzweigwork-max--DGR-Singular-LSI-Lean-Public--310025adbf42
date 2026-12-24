module

public import Mathlib
public import UniformLSI.Lib.Seeds.Heat
public import UniformLSI.Lib.Seeds.SourceRough
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# From trigonometric tests to smooth tests

A Laplacian bound of the form `∫ G Λ ≤ K ∫ φ - a (p_ε ⋆ φ)(0)` against nonnegative trigonometric
polynomials `φ` with symbol `Λ` gives `LapBound G ε K a` against nonnegative smooth tests.  The
proof mollifies the kernel `G` by the Fejér means, applies the trigonometric bound to the translate
of the Fejér kernel, and passes to the limit in the pairing with the test function.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI UniformLSI.Lib.PosSplit

section Transfer

variable {d : ℕ}

/-- The Laplacian of a Fejér mean is the pairing of the kernel with a translate of the Fejér kernel. -/
theorem covLap_moll_eq_integral {U : Torus d → ℝ} (hUi : Integrable U (torusHaar d)) (n : ℕ)
    (X : Config d 1) :
    ∃ (ι : Type) (_ : Fintype ι) (κ : ι → Fin d → ℤ) (c : ι → ℂ),
      (∀ s, (fejer n (s - X 0) : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) s) ∧
      covLap (fun X : Config d 1 => moll n U (X 0)) X =
        ∫ s, U s * trigLap κ c s ∂torusHaar d := by
  obtain ⟨ι, _, κ, c, hF⟩ := isTrig_fejer (d := d) n
  refine ⟨ι, inferInstance, κ, fun i => c i * UnitAddTorus.mFourier (κ i) (-(X 0)), ?_, ?_⟩
  · intro s
    rw [sub_eq_add_neg]
    exact trig_translate κ c hF (-(X 0)) s
  · rw [covLap_trig (fun i => -κ i) (fun i => c i * fc U (κ i)) (moll_rep hUi n κ c hF),
      integral_mul_trigLap hUi]
    unfold trigLap
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mFourier_neg_apply, freqSq_neg]
    ring

/-- Fejér means of a continuous function converge pointwise. -/
theorem tendsto_moll_of_continuous {g : Torus d → ℝ} (hg : Continuous g) (x : Torus d) :
    Tendsto (fun n => moll n g x) atTop (𝓝 (g x)) := by
  obtain ⟨Mg, hMg⟩ : ∃ Mg : ℝ, ∀ z, |g z| ≤ Mg := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨C, fun z => by simpa [Real.norm_eq_abs] using hC z (Set.mem_univ z)⟩
  have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans (hMg 0)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) (η / 2) hη2
  have hu : ∀ u y : Torus d, ‖u‖ < δ → |g (u + y) - g y| < η / 2 := by
    intro u y huy
    have h := hδu (a := u + y) (b := y) (by rw [dist_add_self_left]; exact huy)
    rwa [Real.dist_eq] at h
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Mg * (d / (4 * δ ^ 2)) / (η / 2))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_moll_sub_le_of_uniform g hg hMg hη2.le hu n x
  have h2 := integral_indicator_fejer_le (d := d) n hδ
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have h3 : 2 * Mg * (d * (1 / (4 * ((n : ℝ) + 1) * δ ^ 2))) < η / 2 := by
    have h4 : 2 * Mg * (d / (4 * δ ^ 2)) < η / 2 * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hη2).1 hN
      nlinarith
    have e : 2 * Mg * (d * (1 / (4 * ((n : ℝ) + 1) * δ ^ 2))) =
        2 * Mg * (d / (4 * δ ^ 2)) / ((n : ℝ) + 1) := by
      field_simp
    rw [e, div_lt_iff₀ hpos]
    exact h4
  have h5 : 2 * Mg * ∫ u, Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) u ∂torusHaar d ≤
      2 * Mg * (d * (1 / (4 * ((n : ℝ) + 1) * δ ^ 2))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- The Fejér kernel concentrates at the origin. -/
theorem tendsto_integral_mul_fejer_neg {ψ : Torus d → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun n => ∫ x, ψ x * fejer n (0 - x) ∂torusHaar d) atTop (𝓝 (ψ 0)) := by
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  have : (torusHaar d).Regular := inferInstance
  have : (torusHaar d).IsNegInvariant := inferInstance
  have h : Tendsto (fun n => moll n (fun v => ψ (-v)) 0) atTop (𝓝 (ψ 0)) := by
    have := tendsto_moll_of_continuous (g := fun v : Torus d => ψ (-v)) (hψ.comp continuous_neg) 0
    simpa only [neg_zero] using this
  refine h.congr fun n => ?_
  unfold moll
  rw [← integral_neg_eq_self (fun x => ψ x * fejer n (0 - x)) (torusHaar d)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [zero_sub, neg_neg, add_zero]
  ring

theorem heatSmooth_fejer_eq_moll {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (n : ℕ) (x : Torus d) :
    heatSmooth (fun s => fejer n (s - x)) ε 0 = moll n (hk d ε) x := by
  rw [heatSmooth_of_pos _ hε, moll_eq]
  show ∫ w, hk d ε (0 - w) * fejer n (w - x) ∂torusHaar d = _
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [zero_sub, hk_neg_apply]
  exact mul_comm _ _

theorem isSmoothTest_heatFejer (ε : ℝ≥0) (n : ℕ) :
    IsSmoothTest (fun X : Config d 1 => heatSmooth (fun s => fejer n (s - X 0)) ε 0) := by
  by_cases hε : 0 < (ε : ℝ)
  · have h : (fun X : Config d 1 => heatSmooth (fun s => fejer n (s - X 0)) ε 0) =
        fun X => moll n (hk d ε) (X 0) := funext fun X => heatSmooth_fejer_eq_moll hε n _
    rw [h]
    exact isSmoothTest_moll (integrable_hk hε) n
  · obtain ⟨ι, _, κ, c, hF⟩ := isTrig_fejer (d := d) n
    have h : (fun X : Config d 1 => heatSmooth (fun s => fejer n (s - X 0)) ε 0) =
        fun X => fejer n (0 - X 0) := by
      funext X
      rw [heatSmooth_of_not_pos _ hε]
    rw [h]
    refine isSmoothTest_trig (φ := fun z => fejer n (0 - z)) (fun i => -κ i) c (fun z => ?_)
    show (fejer n (0 - z) : ℂ) = _
    rw [zero_sub, hF (-z)]
    simp_rw [mFourier_neg_apply]

theorem tendsto_integral_mul_heatFejer {ψ : Torus d → ℝ} (hψ : Continuous ψ) (ε : ℝ≥0) :
    Tendsto (fun n => ∫ x, ψ x * heatSmooth (fun s => fejer n (s - x)) ε 0 ∂torusHaar d) atTop
      (𝓝 (heatSmooth ψ ε 0)) := by
  by_cases hε : 0 < (ε : ℝ)
  · simp_rw [heatSmooth_fejer_eq_moll hε]
    have e : heatSmooth ψ ε 0 = ∫ x, ψ x * hk d ε x ∂torusHaar d := by
      rw [heatSmooth_of_pos _ hε]
      show ∫ w, hk d ε (0 - w) * ψ w ∂torusHaar d = _
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [zero_sub, hk_neg_apply]
      exact mul_comm _ _
    obtain ⟨Cψ, hCψ⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
    have hkm : Measurable (hk d (ε : ℝ)) := (continuous_hk hε).measurable
    have hki : Integrable (hk d (ε : ℝ)) (torusHaar d) := integrable_hk hε
    have hmi : ∀ n, Integrable (moll n (hk d (ε : ℝ))) (torusHaar d) := integrable_moll hkm hki
    have hmul : ∀ F : Torus d → ℝ, Integrable F (torusHaar d) →
        Integrable (fun x => ψ x * F x) (torusHaar d) := fun F hF =>
      hF.bdd_mul hψ.aestronglyMeasurable (Eventually.of_forall fun x => hCψ x (Set.mem_univ x))
    have h0 : Tendsto (fun n => Cψ * ∫ x, |moll n (hk d (ε : ℝ)) x - hk d (ε : ℝ) x| ∂torusHaar d)
        atTop (𝓝 0) := by
      simpa using (tendsto_integral_abs_moll_sub hkm hki).const_mul Cψ
    rw [e, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [← integral_sub (hmul _ (hmi n)) (hmul _ hki)]
    have hb : Integrable (fun x => Cψ * |moll n (hk d (ε : ℝ)) x - hk d (ε : ℝ) x|)
        (torusHaar d) := ((hmi n).sub hki).abs.const_mul Cψ
    calc ‖∫ x, (ψ x * moll n (hk d (ε : ℝ)) x - ψ x * hk d (ε : ℝ) x) ∂torusHaar d‖
        ≤ ∫ x, Cψ * |moll n (hk d (ε : ℝ)) x - hk d (ε : ℝ) x| ∂torusHaar d := by
          refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun x => ?_)
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCψ x (Set.mem_univ x))
            (abs_nonneg _)
      _ = Cψ * ∫ x, |moll n (hk d (ε : ℝ)) x - hk d (ε : ℝ) x| ∂torusHaar d := by
          rw [integral_const_mul]
  · simp_rw [heatSmooth_of_not_pos _ hε]
    exact tendsto_integral_mul_fejer_neg hψ

/-- A trigonometric Laplacian bound with the heat-smoothed point term gives `LapBound`. -/
theorem lapBound_of_trigBound {G : Torus d → ℝ} (hGm : Measurable G)
    (hGi : Integrable G (torusHaar d)) {ε : ℝ≥0} {K a : ℝ}
    (hT : ∀ (ι : Type) [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) (φ : Torus d → ℝ),
      (∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) → (∀ z, 0 ≤ φ z) →
        ∫ z, G z * trigLap κ c z ∂torusHaar d ≤
          K * ∫ z, φ z ∂torusHaar d - a * heatSmooth φ ε 0) :
    LapBound G ε K a := by
  intro ψ hψ hψ0
  obtain ⟨ψt, hψt⟩ : ∃ ψt : Torus d → ℝ, ψt = fun w => ψ (fun _ => w) := ⟨_, rfl⟩
  have hψeq : ∀ X : Config d 1, ψ X = ψt (X 0) := fun X => by
    rw [hψt]
    show ψ X = ψ (fun _ => X 0)
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  have hψc : Continuous ψt := by
    rw [hψt]; exact continuous_slice_of_isSmoothTest hψ
  have hintψ : Integrable ψ (configHaar d 1) := (liftCont_of_isSmoothTest hψ).integrable
  have hstep : ∀ n, ∫ X, moll n G (X 0) * covLap ψ X ∂configHaar d 1 ≤
      K * ∫ X, ψ X ∂configHaar d 1 -
        a * ∫ x, ψt x * heatSmooth (fun s => fejer n (s - x)) ε 0 ∂torusHaar d := by
    intro n
    have hs := isSmoothTest_moll hGi n
    have hE := isSmoothTest_heatFejer (d := d) ε n
    have e : ∫ X, moll n G (X 0) * covLap ψ X ∂configHaar d 1 =
        ∫ X, ψ X * covLap (fun X : Config d 1 => moll n G (X 0)) X ∂configHaar d 1 :=
      integral_mul_covLap_swap hs hψ
    have hpt : ∀ X : Config d 1, ψ X * covLap (fun X : Config d 1 => moll n G (X 0)) X ≤
        K * ψ X - a * (ψ X * heatSmooth (fun s => fejer n (s - X 0)) ε 0) := by
      intro X
      obtain ⟨ι, _, κ, c, hrep, hlap⟩ := covLap_moll_eq_integral hGi n X
      have hb := hT ι κ c (fun s => fejer n (s - X 0)) hrep (fun s => fejer_nonneg n _)
      have hmass : ∫ s, fejer n (s - X 0) ∂torusHaar d = 1 := by
        rw [integral_sub_right_eq_self (fun s => fejer n s) (X 0), integral_fejer]
      rw [hmass, mul_one] at hb
      rw [hlap]
      have := mul_le_mul_of_nonneg_left hb (hψ0 X)
      linarith
    have hint1 : Integrable (fun X : Config d 1 =>
        ψ X * covLap (fun X : Config d 1 => moll n G (X 0)) X) (configHaar d 1) :=
      ((liftCont_of_isSmoothTest hψ).mul (liftCont_covLap hs)).integrable
    have hintψE : Integrable (fun X : Config d 1 =>
        ψ X * heatSmooth (fun s => fejer n (s - X 0)) ε 0) (configHaar d 1) :=
      ((liftCont_of_isSmoothTest hψ).mul (liftCont_of_isSmoothTest hE)).integrable
    have hg : Integrable (fun X : Config d 1 =>
        K * ψ X - a * (ψ X * heatSmooth (fun s => fejer n (s - X 0)) ε 0)) (configHaar d 1) :=
      (hintψ.const_mul K).sub (hintψE.const_mul a)
    have hmono := integral_mono hint1 hg hpt
    have hR : ∫ X, (K * ψ X - a * (ψ X * heatSmooth (fun s => fejer n (s - X 0)) ε 0))
        ∂configHaar d 1 = K * ∫ X, ψ X ∂configHaar d 1 -
          a * ∫ x, ψt x * heatSmooth (fun s => fejer n (s - x)) ε 0 ∂torusHaar d := by
      rw [integral_sub (hintψ.const_mul K) (hintψE.const_mul a), integral_const_mul,
        integral_const_mul]
      congr 2
      simp_rw [hψeq]
      exact integral_config_one (fun x => ψt x * heatSmooth (fun s => fejer n (s - x)) ε 0)
    rw [e]
    linarith
  have hlim1 := tendsto_integral_moll_mul_covLap hGm hGi hψ
  have hlim2 : Tendsto (fun n => K * ∫ X, ψ X ∂configHaar d 1 -
      a * ∫ x, ψt x * heatSmooth (fun s => fejer n (s - x)) ε 0 ∂torusHaar d) atTop
      (𝓝 (K * ∫ X, ψ X ∂configHaar d 1 - a * heatSmooth ψt ε 0)) :=
    tendsto_const_nhds.sub ((tendsto_integral_mul_heatFejer hψc ε).const_mul a)
  rw [← hψt]
  exact le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hstep)

end Transfer

end UniformLSI.Lib.Seeds

end
