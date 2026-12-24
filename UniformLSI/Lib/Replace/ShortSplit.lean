module

public import Mathlib
public import UniformLSI.Lib.Replace.Defs
public import UniformLSI.Lib.SelSeeds.KLap
public import UniformLSI.Lib.Seeds.Profile

/-!
# The split form bound for the positive Coulomb core

The near part `G₁ = S 1_{|x| < √ε}` of a kernel with the profile bound
`S ≤ C (1 + p_ε)` on `|x| ≤ √ε` and the Laplacian bound
`∫ S Δφ ≤ K ∫ φ - a (p_ε * φ)(0)` satisfies (4.1) with `A = 0`, `θ = C / a`, `C₀ = C`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds
  UniformLSI.Lib.PosSplit
open UniformLSI.Lib.Kernel (hk hk_pos continuous_hk)

noncomputable section

variable {d : ℕ}

/-- The near part of a kernel at scale `h`. -/
def nearPart (S : Torus d → ℝ) (h : ℝ) (x : Torus d) : ℝ :=
  if h ≤ torusDist x then 0 else S x

/-- The far part of a kernel at scale `h`. -/
def farPart (S : Torus d → ℝ) (h : ℝ) (x : Torus d) : ℝ :=
  if h ≤ torusDist x then S x else 0

theorem near_add_far (S : Torus d → ℝ) (h : ℝ) (x : Torus d) :
    S x = nearPart S h x + farPart S h x := by
  unfold nearPart farPart
  split_ifs <;> ring

theorem measurable_nearPart {S : Torus d → ℝ} (hSm : Measurable S) (h : ℝ) :
    Measurable (nearPart S h) :=
  Measurable.ite (measurableSet_le measurable_const continuous_torusDist.measurable)
    measurable_const hSm

theorem measurable_farPart {S : Torus d → ℝ} (hSm : Measurable S) (h : ℝ) :
    Measurable (farPart S h) :=
  Measurable.ite (measurableSet_le measurable_const continuous_torusDist.measurable)
    hSm measurable_const

theorem nearPart_nonneg {S : Torus d → ℝ} (hS0 : ∀ x, 0 ≤ S x) (h : ℝ) (x : Torus d) :
    0 ≤ nearPart S h x := by
  unfold nearPart; split_ifs
  · exact le_rfl
  · exact hS0 x

theorem farPart_nonneg {S : Torus d → ℝ} (hS0 : ∀ x, 0 ≤ S x) (h : ℝ) (x : Torus d) :
    0 ≤ farPart S h x := by
  unfold farPart; split_ifs
  · exact hS0 x
  · exact le_rfl

/-- The heat term of the Laplacian bound as a configuration integral. -/
theorem heatSmooth_sq_eq {u : Config d 1 → ℝ} {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    heatSmooth (fun w : Torus d => (fun X => u X ^ 2) (fun _ => w)) ε 0 =
      ∫ X, hk d ε (X 0) * u X ^ 2 ∂configHaar d 1 := by
  rw [heatSmooth_of_pos _ hε]
  simp only
  have e1 : ∫ X, hk d ε (X 0) * u X ^ 2 ∂configHaar d 1 =
      ∫ X, hk d ε (X 0) * u (fun _ => X 0) ^ 2 ∂configHaar d 1 :=
    integral_congr_ae (Eventually.of_forall fun X => by
      simp only; rw [← SelSeeds.config_one_eq X])
  rw [e1, integral_config_one (fun z => hk d ε z * u (fun _ => z) ^ 2)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [zero_sub, CondPI.hk_neg_apply]

/-- **The split form bound for a profile-bounded kernel.** -/
theorem splitForm_of_profile {S : Torus d → ℝ}
    (hS : IsSmoothTest (fun Y : Config d 1 => S (Y 0))) {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {K a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hL : LapBound S ε K a)
    (hprof : ∀ x, torusDist x ≤ Real.sqrt ε → S x ≤ C * (1 + hk d ε x)) :
    SplitSourceForm (nearPart S (Real.sqrt ε)) S (max K 0) 0 (C / a) C := by
  intro u hu
  have hSm : Measurable S := (measurable_of_isSmoothTest hS).comp
    (measurable_pi_iff.2 fun _ => measurable_id : Measurable fun x : Torus d => fun _ : Fin 1 => x)
  obtain ⟨CS, hCS⟩ := exists_bound_of_isSmoothTest hS
  obtain ⟨Ch, -, hCh⟩ := exists_bound_hk (d := d) hε
  obtain ⟨Cu, hCu⟩ := exists_bound_of_isSmoothTest hu
  have hum := measurable_of_isSmoothTest hu
  have hu2 : IsSmoothTest (fun X => u X ^ 2) := Seeds.isSmoothTest_sq hu
  have b2 : BddMeas (fun X => u X ^ 2) := ⟨hum.pow_const 2, Cu ^ 2, fun X => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := hCu X
    nlinarith [abs_nonneg (u X), sq_abs (u X)]⟩
  have bN : BddMeas (fun X : Config d 1 => nearPart S (Real.sqrt ε) (X 0)) :=
    ⟨(measurable_nearPart hSm _).comp (measurable_pi_apply 0), |CS|, fun X => by
      unfold nearPart; simp only; split_ifs
      · simp
      · exact (hCS (fun _ => X 0)).trans (le_abs_self _)⟩
  have bH : BddMeas (fun X : Config d 1 => hk d ε (X 0)) :=
    ⟨(continuous_hk hε).measurable.comp (measurable_pi_apply 0), Ch, fun X => hCh _⟩
  have hL' := hL (fun X => u X ^ 2) hu2 fun X => sq_nonneg _
  rw [heatSmooth_sq_eq hε] at hL'
  set Q := ∫ X, u X ^ 2 ∂configHaar d 1 with hQ
  set H := ∫ X, hk d ε (X 0) * u X ^ 2 ∂configHaar d 1 with hH
  set T := ∫ X, S (X 0) * covLap (fun Y => u Y ^ 2) X ∂configHaar d 1 with hT
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hpt : ∀ X : Config d 1, nearPart S (Real.sqrt ε) (X 0) * u X ^ 2 ≤
      C * u X ^ 2 + C * (hk d ε (X 0) * u X ^ 2) := by
    intro X
    have hnear : nearPart S (Real.sqrt ε) (X 0) ≤ C * (1 + hk d ε (X 0)) := by
      unfold nearPart; split_ifs with hc
      · exact mul_nonneg hC (by linarith [hk_pos hε (X 0)])
      · exact hprof _ (not_le.1 hc).le
    nlinarith [mul_le_mul_of_nonneg_right hnear (sq_nonneg (u X))]
  have hint : ∫ X, nearPart S (Real.sqrt ε) (X 0) * u X ^ 2 ∂configHaar d 1 ≤ C * Q + C * H := by
    have i1 := (bN.mul b2).integrable
    have i2 : Integrable (fun X => C * u X ^ 2) (configHaar d 1) := b2.integrable.const_mul C
    have i3 : Integrable (fun X => C * (hk d ε (X 0) * u X ^ 2)) (configHaar d 1) :=
      (bH.mul b2).integrable.const_mul C
    calc _ ≤ ∫ X, (C * u X ^ 2 + C * (hk d ε (X 0) * u X ^ 2)) ∂configHaar d 1 :=
          integral_mono i1 (i2.add i3) hpt
      _ = C * Q + C * H := by
          rw [integral_add i2 i3, integral_const_mul, integral_const_mul]
  have hCH : C * H ≤ C / a * (max K 0 * Q - T) := by
    have h1 : a * H ≤ K * Q - T := by linarith
    have h2 : K * Q ≤ max K 0 * Q := mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0
    have h3 : H ≤ (max K 0 * Q - T) / a := by
      rw [le_div_iff₀ ha]; linarith
    calc C * H ≤ C * ((max K 0 * Q - T) / a) := mul_le_mul_of_nonneg_left h3 hC
      _ = C / a * (max K 0 * Q - T) := by ring
  simp only [zero_mul, zero_add]
  linarith

end

end UniformLSI.Lib.Replace

end
