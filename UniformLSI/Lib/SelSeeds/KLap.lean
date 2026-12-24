module

public import Mathlib
public import UniformLSI.Lib.Seeds.Transfer
public import UniformLSI.Lib.Seeds.Source
public import UniformLSI.Lib.Regular.Translate

/-!
# Pointwise Laplacian bound for a smooth kernel

For a smooth kernel the weak bound `LapBound G ε K a` (`a ≥ 0`) gives `ΔG ≤ K` pointwise: test
against the translated Fejér kernels and let the Fejér means of `ΔG` converge
(`covLap_le_of_lapBound`), also for translates (`covLap_translate_le`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap UniformLSI.Lib.Seeds
  UniformLSI.Lib.CondPI UniformLSI.Lib.Regular UniformLSI.Lib.PosSplit

noncomputable section

section KLap

variable {d N : ℕ}

theorem continuous_laplacian_of_isSmoothTest {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    Continuous fun y => Laplacian.laplacian (F ∘ coverProj) y := by
  have hvs : ContDiff ℝ ∞ (F ∘ coverProj) := hF
  have : (fun y => Laplacian.laplacian (F ∘ coverProj) y) = fun y =>
      ∑ c, fderiv ℝ (fderiv ℝ (F ∘ coverProj)) y (EuclideanSpace.single c 1)
        (EuclideanSpace.single c 1) := funext fun y => laplacian_eq_sum_fderiv _ y
  rw [this]
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (F ∘ coverProj))) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hvs).2).2
  exact continuous_finsetSum _ fun c _ =>
    (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

theorem covLap_coverProj (F : Config d N → ℝ) (y : Cover d N) :
    covLap F (coverProj y) = Laplacian.laplacian (F ∘ coverProj) y := by
  unfold covLap
  exact laplacian_comp_coverProj_eq F (Calculus.coverProj_coverRep _).symm

theorem continuous_covLap_slice {F : Config d 1 → ℝ} (hF : IsSmoothTest F) :
    Continuous fun w : Torus d => covLap F (fun _ => w) := by
  rw [← isOpenQuotientMap_liftTorus.continuous_comp_iff]
  have hι : Continuous (fun v : Fin d → ℝ =>
      (WithLp.toLp 2 (fun p : Fin 1 × Fin d => v p.2) : Cover d 1)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_apply p.2)
  have e : (fun w : Torus d => covLap F (fun _ => w)) ∘ liftTorus = fun v : Fin d → ℝ =>
      Laplacian.laplacian (F ∘ coverProj)
        (WithLp.toLp 2 (fun p : Fin 1 × Fin d => v p.2) : Cover d 1) := by
    funext v
    rw [← covLap_coverProj]
    rfl
  rw [e]
  exact (continuous_laplacian_of_isSmoothTest hF).comp hι

theorem config_one_eq (Y : Config d 1) : Y = fun _ => Y 0 := by
  funext k
  rw [Subsingleton.elim k 0]

/-- **Pointwise Laplacian bound** from the weak bound, for a smooth kernel. -/
theorem covLap_le_of_lapBound {G : Torus d → ℝ} (hG : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
    {ε : ℝ≥0} {K a : ℝ} (ha : 0 ≤ a) (hL : LapBound G ε K a) (X : Config d 1) :
    covLap (fun Y : Config d 1 => G (Y 0)) X ≤ K := by
  set G1 : Config d 1 → ℝ := fun Y => G (Y 0) with hG1
  set H : Torus d → ℝ := fun z => covLap G1 (fun _ => z) with hH
  have hHc : Continuous H := continuous_covLap_slice hG
  set x := X 0 with hx
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  have hstep : ∀ n, moll n H x ≤ K := by
    intro n
    obtain ⟨ι, _, κ, c, hF⟩ := isTrig_fejer (d := d) n
    have hrep : ∀ z, (fejer n (z - x) : ℂ) =
        ∑ i, (c i * UnitAddTorus.mFourier (κ i) (-x)) * UnitAddTorus.mFourier (κ i) z := by
      intro z
      rw [sub_eq_add_neg]
      exact trig_translate κ c hF (-x) z
    set φ : Config d 1 → ℝ := fun Y => fejer n (Y 0 - x) with hφdef
    have hφ : IsSmoothTest φ := isSmoothTest_trig κ _ hrep
    have hφ0 : ∀ Y, 0 ≤ φ Y := fun Y => fejer_nonneg n _
    have h1 := hL φ hφ hφ0
    have hint : ∫ Y, φ Y ∂configHaar d 1 = 1 := by
      rw [hφdef, integral_config_one (fun z => fejer n (z - x)),
        integral_sub_right_eq_self (fun z => fejer n z) x, integral_fejer]
    have hheat : 0 ≤ heatSmooth (fun w : Torus d => φ (fun _ => w)) ε 0 :=
      heatSmooth_nonneg (fun w => fejer_nonneg n _) ε 0
    have h2 := integral_mul_covLap_swap hG hφ
    have h3 : ∫ Y, φ Y * covLap G1 Y ∂configHaar d 1 = moll n H x := by
      rw [moll_eq, ← integral_config_one (fun s => fejer n (s - x) * H s)]
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      simp only [hφdef, hH]
      rw [← config_one_eq Y]
    have h4 : a * heatSmooth (fun w : Torus d => φ (fun _ => w)) ε 0 ≥ 0 := mul_nonneg ha hheat
    rw [hint] at h1
    have h5 : ∫ Y, G1 Y * covLap φ Y ∂configHaar d 1 = moll n H x := h2.trans h3
    rw [hG1] at h5
    linarith
  have hlim := tendsto_moll_of_continuous hHc x
  have hHx : H x = covLap G1 X := by
    rw [hH]; simp only; rw [← config_one_eq X]
  rw [← hHx]
  exact le_of_tendsto' hlim hstep

/-- The bound for translates and nonnegative multiples. -/
theorem covLap_translate_le {G : Torus d → ℝ} (hG : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
    {ε : ℝ≥0} {K a : ℝ} (ha : 0 ≤ a) (hL : LapBound G ε K a) (c : Torus d) (X : Config d 1) :
    covLap (fun Y : Config d 1 => G (Y 0 - c)) X ≤ K := by
  have e : (fun Y : Config d 1 => G (Y 0 - c)) = (fun Y : Config d 1 => G (Y 0)) ∘ shiftC (-c) := by
    funext Y
    simp only [Function.comp_apply, shiftC, sub_eq_add_neg]
  rw [e, covLap_shift]
  exact covLap_le_of_lapBound hG ha hL _

theorem isSmoothTest_translate {G : Torus d → ℝ}
    (hG : IsSmoothTest (fun Y : Config d 1 => G (Y 0))) (c : Torus d) :
    IsSmoothTest (fun Y : Config d 1 => G (Y 0 - c)) := by
  have e : (fun Y : Config d 1 => G (Y 0 - c)) = (fun Y : Config d 1 => G (Y 0)) ∘ shiftC (-c) := by
    funext Y
    simp only [Function.comp_apply, shiftC, sub_eq_add_neg]
  rw [e]
  exact isSmoothTest_shift hG _

end KLap

end

end UniformLSI.Lib.SelSeeds

end
