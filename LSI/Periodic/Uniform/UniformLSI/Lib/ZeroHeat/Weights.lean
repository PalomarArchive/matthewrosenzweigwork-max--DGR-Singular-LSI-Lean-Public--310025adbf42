module

public import Mathlib
public import UniformLSI.Lib.ZeroHeat.Local
public import UniformLSI.Lib.Gibbs.WellDefined
public import UniformLSI.Lib.ReplGap.Basic
public import UniformLSI.Lib.Core.PairMeasure
public import UniformLSI.Lib.CoreFact.Bridge

/-!
# Convergence of the Gibbs integrals as the heat time tends to zero

For the kernel `g_ε`, `ε → 0`: the Gibbs weights converge a.e. (off the null collision set), are
bounded uniformly in `ε` by the uniform lower bound of the kernel, and so `∫ h dP_ε → ∫ h dP_0` for
every bounded measurable `h` (dominated convergence for `∫ w_ε h` and `Z_ε`, `Z_0 > 0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.ZeroHeat

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

/-- Integral against the Gibbs law as a ratio (general measurable `g`). -/
theorem integral_repLaw_gen {g : Torus d → ℝ} (hgm : Measurable g) {β : ℝ}
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z)
    (hZ : 0 < ∫ Y, gibbsWeight g β q Y ∂configHaar d N) (h : Config d N → ℝ) :
    ∫ X, h X ∂repLaw g β q =
      (∫ X, gibbsWeight g β q X * h X ∂configHaar d N) /
        ∫ Y, gibbsWeight g β q Y ∂configHaar d N := by
  have hm : Measurable fun X : Config d N =>
      ENNReal.ofReal (gibbsWeight g β q X / ∫ Y, gibbsWeight g β q Y ∂configHaar d N) :=
    ENNReal.measurable_ofReal.comp ((Gibbs.measurable_gibbsWeight hgm β hqm).div_const _)
  rw [repLaw, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (gibbsWeight_nonneg hq0 X) hZ.le)]
  ring

/-- Uniform bound of the weight for a kernel bounded below by `-L`. -/
theorem gibbsWeight_le_of_lower {g : Torus d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ x, -L ≤ g x)
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} {M : ℝ} (hq0 : ∀ i z, 0 ≤ q i z)
    (hqM : ∀ i z, q i z ≤ M) (X : Config d N) :
    gibbsWeight g β q X ≤ Real.exp (β / N * (N * N * L)) * M ^ N := by
  unfold gibbsWeight
  have hexp : Real.exp (-(β / N) * pairEnergy g X) ≤ Real.exp (β / N * (N * N * L)) := by
    rw [Real.exp_le_exp]
    have h1 := Gibbs.pairEnergy_ge hL hg X
    have h2 : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg N)
    have := mul_le_mul_of_nonneg_left (neg_le.mp h1) h2
    linarith
  exact mul_le_mul hexp (prodq_le hq0 hqM X) (prodq_nonneg hq0 X) (Real.exp_pos _).le

/-- Off-diagonal pointwise convergence of the pair energy. -/
theorem tendsto_pairEnergy_kernel (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (X : Config d N) (hX : ∀ i j : Fin N, i ≠ j → X i - X j ≠ 0) :
    Tendsto (fun ε : ℝ≥0 => pairEnergy (kernel d s a hd hs hsd ha ε) X) (𝓝 0)
      (𝓝 (pairEnergy (kernel d s a hd hs hsd ha 0) X)) := by
  unfold pairEnergy
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact kernel_tendsto_offDiag d s a hd hs hsd ha (X i - X j) (hX i j h.ne)
  · simp only [h, ↓reduceIte]
    exact tendsto_const_nhds

/-- Collisions are Haar-null. -/
theorem ae_noCollision (hd : 1 ≤ d) :
    ∀ᵐ X ∂configHaar d N, ∀ i j : Fin N, i ≠ j → X i - X j ≠ 0 := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun X h => absurd hij h
  · filter_upwards [(Core.measurePreserving_pairSub (d := d) (N := N) hij).quasiMeasurePreserving.ae
      (Kernel.ae_ne_zero hd)] with X hX _
    exact hX

theorem tendsto_gibbsWeight_ae (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (β : ℝ) (q : Fin N → Torus d → ℝ) :
    ∀ᵐ X ∂configHaar d N, Tendsto
      (fun ε : ℝ≥0 => gibbsWeight (kernel d s a hd hs hsd ha ε) β q X) (𝓝 0)
      (𝓝 (gibbsWeight (kernel d s a hd hs hsd ha 0) β q X)) := by
  filter_upwards [ae_noCollision (N := N) (by omega)] with X hX
  unfold gibbsWeight
  have h1 := tendsto_pairEnergy_kernel s a hd hs hsd ha X hX
  exact (((Real.continuous_exp.tendsto _).comp (h1.const_mul (-(β / N)))).mul tendsto_const_nhds)

theorem tendsto_integral_weight_mul (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i z, 0 ≤ q i z) {M : ℝ} (hqM : ∀ i z, q i z ≤ M) {h : Config d N → ℝ}
    (hhm : Measurable h) {H : ℝ} (hH : ∀ X, |h X| ≤ H) :
    Tendsto (fun ε : ℝ≥0 => ∫ X, gibbsWeight (kernel d s a hd hs hsd ha ε) β q X * h X
        ∂configHaar d N) (𝓝 0)
      (𝓝 (∫ X, gibbsWeight (kernel d s a hd hs hsd ha 0) β q X * h X ∂configHaar d N)) := by
  obtain ⟨L, hL, hLb⟩ := Kernel.kernel_lower_bound d s a hd hs hsd ha
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => Real.exp (β / N * (N * N * L)) * M ^ N * H) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun ε =>
      ((Gibbs.measurable_gibbsWeight (Kernel.measurable_kernel d s a hd hs hsd ha ε) β hqm).mul
        hhm).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsWeight_nonneg hq0 X)]
    have hle := gibbsWeight_le_of_lower hL (hLb ε) hβ hq0 hqM X
    exact mul_le_mul hle (hH X) (abs_nonneg _) ((gibbsWeight_nonneg hq0 X).trans hle)
  · filter_upwards [tendsto_gibbsWeight_ae s a hd hs hsd ha β q] with X hX
    exact hX.mul_const (h X)

/-- `∫ h dP_ε → ∫ h dP_0` for bounded measurable `h`. -/
theorem tendsto_integral_repLaw (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i z, 0 ≤ q i z) {M : ℝ} (hqM : ∀ i z, q i z ≤ M)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) {h : Config d N → ℝ}
    (hhm : Measurable h) {H : ℝ} (hH : ∀ X, |h X| ≤ H) :
    Tendsto (fun ε : ℝ≥0 => ∫ X, h X ∂repLaw (kernel d s a hd hs hsd ha ε) β q) (𝓝 0)
      (𝓝 (∫ X, h X ∂repLaw (kernel d s a hd hs hsd ha 0) β q)) := by
  obtain ⟨L, hL, hLb⟩ := Kernel.kernel_lower_bound d s a hd hs hsd ha
  have hZpos : ∀ ε : ℝ≥0, 0 < ∫ Y, gibbsWeight (kernel d s a hd hs hsd ha ε) β q Y
      ∂configHaar d N := fun ε =>
    (Gibbs.gibbs_wellDefined_of_lowerBound (Kernel.measurable_kernel d s a hd hs hsd ha ε) hL
      (hLb ε) hβ hqm (fun i => Eventually.of_forall (hq0 i)) hq1).2.1
  have hnum := tendsto_integral_weight_mul s a hd hs hsd ha hβ hqm hq0 hqM hhm hH
  have hden := tendsto_integral_weight_mul s a hd hs hsd ha hβ hqm hq0 hqM
    (measurable_const (a := (1 : ℝ))) (H := 1) (fun _ => by simp)
  simp only [mul_one] at hden
  have hq := hnum.div hden (hZpos 0).ne'
  have hfun : (fun ε : ℝ≥0 => ∫ X, h X ∂repLaw (kernel d s a hd hs hsd ha ε) β q) =
      (fun ε : ℝ≥0 => ∫ X, gibbsWeight (kernel d s a hd hs hsd ha ε) β q X * h X
        ∂configHaar d N) / fun ε : ℝ≥0 => ∫ Y, gibbsWeight (kernel d s a hd hs hsd ha ε) β q Y
        ∂configHaar d N := by
    funext ε
    exact integral_repLaw_gen (Kernel.measurable_kernel d s a hd hs hsd ha ε) hqm hq0 (hZpos ε) h
  rw [hfun, integral_repLaw_gen (Kernel.measurable_kernel d s a hd hs hsd ha 0) hqm hq0 (hZpos 0) h]
  exact hq

end

end UniformLSI.Lib.ZeroHeat

end
