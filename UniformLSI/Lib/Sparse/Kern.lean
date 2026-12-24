module

public import Mathlib
public import UniformLSI.Lib.Sparse.Hess
public import UniformLSI.Lib.Mobile.ChartCmp
public import UniformLSI.Lib.Seeds.ShortLap
public import UniformLSI.Lib.Seeds.Heat
public import UniformLSI.Lib.Completion.HeatFacts
public import UniformLSI.Lib.SelSeeds.HeatSmooth
public import UniformLSI.Lib.Replace.Basic
public import UniformLSI.Lib.Kernel.Fubini

/-!
# Chart facts for the positive Coulomb core

In the chart, the second derivatives of the short core `S_ε` differ from those of the Newton heat
profile by a bounded amount, uniformly in `0 < ε ≤ 1`; the Newton heat profile has trace
`-a γ_ε` and its contraction with a matrix splits into a Newton part and a Gaussian part.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState
open UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI

noncomputable section

variable {d : ℕ}

/-! ### Second derivatives of sums -/

theorem fderiv2_add {f g : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (w : Eucl d) :
    fderiv ℝ (fderiv ℝ (fun z => f z + g z)) w =
      fderiv ℝ (fderiv ℝ f) w + fderiv ℝ (fderiv ℝ g) w := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => ((hf1 z).hasFDerivAt.add (hg1 z).hasFDerivAt).fderiv
  rw [e]
  exact ((hf2 w).hasFDerivAt.add (hg2 w).hasFDerivAt).fderiv

theorem fderiv2_sub {f g : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (w : Eucl d) :
    fderiv ℝ (fderiv ℝ (fun z => f z - g z)) w =
      fderiv ℝ (fderiv ℝ f) w - fderiv ℝ (fderiv ℝ g) w := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (fun z => f z - g z) = fun z => fderiv ℝ f z - fderiv ℝ g z :=
    funext fun z => ((hf1 z).hasFDerivAt.sub (hg1 z).hasFDerivAt).fderiv
  rw [e]
  exact ((hf2 w).hasFDerivAt.sub (hg2 w).hasFDerivAt).fderiv

theorem fderiv2_add_const (f : Eucl d → ℝ) (c : ℝ) (w : Eucl d) :
    fderiv ℝ (fderiv ℝ (fun z => f z + c)) w = fderiv ℝ (fderiv ℝ f) w := by
  have e : fderiv ℝ (fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  rw [e]

theorem abs_apply_single_le (T : Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ) (p q : Fin d) :
    |T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ ‖T‖ := by
  have h1 := (T (EuclideanSpace.single p 1)).le_opNorm (EuclideanSpace.single q 1)
  have h2 := T.le_opNorm (EuclideanSpace.single p 1)
  have hn : ∀ r : Fin d, ‖(EuclideanSpace.single r (1 : ℝ) : Eucl d)‖ = 1 := fun r => by simp
  rw [hn, mul_one] at h1 h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

/-! ### The torus decomposition `S_ε = g_ε + M - e^{εΔ}K` -/

theorem integrable_of_isSmoothTorus' {f : Torus d → ℝ} (hf : IsSmoothTorus f) :
    Integrable f (torusHaar d) :=
  (Seeds.continuous_of_isSmoothTorus hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)

theorem short_decomp (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (x : Torus d) :
    shortKernel d ((d : ℝ) - 2) a p R ε x =
      gKernel d hd a ha ε x + shortMass d ((d : ℝ) - 2) a p R -
        heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε x := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  set M := shortMass d ((d : ℝ) - 2) a p R
  have hK := (longKernel_regular d ((d : ℝ) - 2) a hd2 hs0 hsd ha p hpR hR).1
  have hKi := integrable_of_isSmoothTorus' hK
  have hgi : Integrable (fun z => kernel d ((d : ℝ) - 2) a hd2 hs0 hsd ha 0 z + M) (torusHaar d) :=
    (Kernel.integrable_kernel d _ a hd2 hs0 hsd ha 0).add (integrable_const M)
  have hg := kernel_add_const_eq_heatSmooth d ((d : ℝ) - 2) a hd2 hs0 hsd ha M ε x
  have hgK : gKernel d hd a ha ε x = kernel d ((d : ℝ) - 2) a hd2 hs0 hsd ha ε x := rfl
  rw [Seeds.shortKernel_eq_heatSmooth hd1 hsd hpR hR hε x, hgK, hg]
  rw [heatSmooth_of_pos _ hε, heatSmooth_of_pos _ hε, heatSmooth_of_pos _ hε]
  simp only
  rw [← integral_sub (Completion.integrable_hk_sub_mul hgi hε x)
    (Completion.integrable_hk_sub_mul hKi hε x)]
  refine integral_congr_ae ?_
  filter_upwards [Kernel.ae_ne_zero hd1] with w hw
  rw [longKernel_eq d _ a hd2 hs0 hsd ha p hpR hR w hw]
  ring

/-- **Chart Hessian comparison**: the chart Hessian of `S_ε` differs from that of the Newton heat
profile by a bounded amount on `‖w‖ ≤ 1/4`. -/
theorem short_hess_chart (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ 1 → ∀ w : Eucl d, ‖w‖ ≤ 1 / 4 →
      ∀ i j : Fin d,
        |fderiv ℝ (fderiv ℝ (chartFn (shortKernel d ((d : ℝ) - 2) a p R ε))) w
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ (newtonHeat d a ε)) w
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ CR := by
  have hd2 : 2 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  have hK := (longKernel_regular d ((d : ℝ) - 2) a hd2 hs0 hsd ha p hpR hR).1
  have hKi := integrable_of_isSmoothTorus' hK
  obtain ⟨C1, hC1, hC⟩ := chart_comparison d hd a ha
  obtain ⟨C2, hC2⟩ := heatSmooth_c2_bound hK
  refine ⟨C1 + |C2|, by positivity, fun ε hε hε1 w hw i j => ?_⟩
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  set M := shortMass d ((d : ℝ) - 2) a p R
  set s : Eucl d → ℝ := chartFn (shortKernel d ((d : ℝ) - 2) a p R ε) with hs
  set N : Eucl d → ℝ := newtonHeat d a ε with hN
  set h : Eucl d → ℝ := fun z => heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε (liftE d z)
    with hh
  set D : Eucl d → ℝ := fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z with hD
  have hsC : ContDiff ℝ 2 s :=
    (contDiff_chartFn (Replace.isSmoothTest_short d hd a hp hR hε)).of_le (by simp)
  have hNC : ContDiff ℝ 2 N := (newtonHeat_contDiff d hd a hε').of_le (by simp)
  have hhC : ContDiff ℝ 2 h :=
    (contDiff_chartFn (SelSeeds.isSmoothTest_heatSmooth hKi hε')).of_le (by simp)
  have hDe : D = fun z => (fun z => s z - N z) z + h z + (-M) := by
    funext z
    simp only [hD, hs, hN, hh, chartFn]
    rw [short_decomp hd ha hp hR hε']
    ring
  have hsN : (fun z => s z - N z) = fun z => (fun z => D z - h z) z + M := by
    funext z
    rw [hDe]
    ring
  have hDC : ContDiff ℝ 2 D := by
    rw [hDe]
    exact ((hsC.sub hNC).add hhC).add contDiff_const
  have key : fderiv ℝ (fderiv ℝ s) w - fderiv ℝ (fderiv ℝ N) w =
      fderiv ℝ (fderiv ℝ D) w - fderiv ℝ (fderiv ℝ h) w := by
    rw [← fderiv2_sub hsC hNC, hsN, fderiv2_add_const, fderiv2_sub hDC hhC]
  obtain ⟨-, -, hD2⟩ := hC ε hε1 w hw (Or.inl hε.ne')
  obtain ⟨-, -, hh2⟩ := hC2 ε w
  have e : fderiv ℝ (fderiv ℝ s) w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ N) w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (fderiv ℝ (fderiv ℝ D) w - fderiv ℝ (fderiv ℝ h) w) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    rw [← key]; rfl
  rw [e]
  refine (abs_apply_single_le _ i j).trans ?_
  refine (norm_sub_le (fderiv ℝ (fderiv ℝ D) w) (fderiv ℝ (fderiv ℝ h) w)).trans ?_
  exact add_le_add hD2 (hh2.trans (le_abs_self _))

/-- The chart Laplacian of `S_ε` is bounded above, uniformly in `ε`. -/
theorem short_lapE_le (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ≥0, 0 < ε → ∀ w : Eucl d,
      lapE (chartFn (shortKernel d ((d : ℝ) - 2) a p R ε)) w ≤ K := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨K, hK⟩ := Seeds.short_lapBound hd2 a ha p hp hR
  refine ⟨max K 0, le_max_right _ _, fun ε hε w => ?_⟩
  exact (lapE_le_of_lapBound (Replace.isSmoothTest_short d hd a hp hR hε) ha.le (hK ε) w).trans
    (le_max_left _ _)

/-! ### Newton heat profile -/

theorem inner_single_right' (w : Eucl d) (p : Fin d) :
    ⟪w, EuclideanSpace.single p (1 : ℝ)⟫ = w p := by
  simp [EuclideanSpace.inner_single_right]

theorem inner_single_single (p q : Fin d) :
    ⟪(EuclideanSpace.single p (1 : ℝ) : Eucl d), EuclideanSpace.single q (1 : ℝ)⟫ =
      if p = q then 1 else 0 := by
  rw [inner_single_right']
  simp [eq_comm]

theorem newtonPot_trace (hd : 3 ≤ d) (a : ℝ) {w : Eucl d} (hw : w ≠ 0) :
    ∑ p, fderiv ℝ (fderiv ℝ (newtonPot d a)) w (EuclideanSpace.single p 1)
      (EuclideanSpace.single p 1) = 0 := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  simp only [newton_hessian d hd a hw, inner_single_right']
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ p : Fin d, (d : ℝ) * (w p * w p) / ‖w‖ ^ 2 = d := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have := sum_sq_eq_norm_sq w
    simp only [sq] at this ⊢
    rw [this]
    field_simp
  rw [h1]
  simp

theorem newtonHeat_trace (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) {w : Eucl d} (hw : w ≠ 0) :
    ∑ p, fderiv ℝ (fderiv ℝ (newtonHeat d a τ)) w (EuclideanSpace.single p 1)
      (EuclideanSpace.single p 1) = -(a * gaussE d τ w) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  simp_rw [newton_pair_hessian d hd a hτ hw]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, newtonPot_trace hd a hw, mul_zero, zero_sub]
  simp_rw [inner_single_right']
  rw [← Finset.mul_sum]
  have h1 : ∑ p : Fin d, w p * w p / ‖w‖ ^ 2 = 1 := by
    rw [← Finset.sum_div]
    have := sum_sq_eq_norm_sq w
    simp only [sq] at this ⊢
    rw [this]
    field_simp
  rw [h1, mul_one]

theorem newtonHeat_contract (hd : 3 ≤ d) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) {w : Eucl d} (hw : w ≠ 0)
    (E : Matrix (Fin d) (Fin d) ℝ) :
    ∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ (newtonHeat d a τ)) w (EuclideanSpace.single p 1)
      (EuclideanSpace.single q 1) =
      gaussMass d τ ‖w‖ * (∑ p, ∑ q, E p q *
        fderiv ℝ (fderiv ℝ (newtonPot d a)) w (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1)) -
      a * gaussE d τ w * ∑ p, ∑ q, E p q * (w p * w q / ‖w‖ ^ 2) := by
  simp_rw [newton_pair_hessian d hd a hτ hw, inner_single_right', Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- A uniform lower bound on the Gaussian mass on balls of radius at least `√τ / 2`. -/
theorem gaussMass_lower (d : ℕ) (hd : 1 ≤ d) :
    ∃ g0 : ℝ, 0 < g0 ∧ ∀ τ r : ℝ, 0 < τ → τ ≤ 4 * r ^ 2 → 0 ≤ r → g0 ≤ gaussMass d τ r := by
  refine ⟨gaussMass d 1 (1 / 2), ?_, ?_⟩
  · rw [gaussMass_polar hd 1 (by norm_num)]
    have hV : 0 < ballVol d := by
      rw [ballVol_eq hd]
      exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
        (Real.Gamma_pos_of_pos (by positivity))
    have hI : 0 < ∫ s in (0 : ℝ)..(1 / 2), s ^ (d - 1) * gS d 1 s := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (((continuous_pow _).mul (continuous_gS d 1)).intervalIntegrable _ _) ?_ (by norm_num)
      intro s hs
      exact mul_pos (pow_pos hs.1 _) (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.exp_pos _))
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  · intro τ r hτ hτr hr
    have hR : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    rw [gaussMass_scale hτ]
    have hρ : 1 / 2 ≤ r / Real.sqrt τ := by
      rw [le_div_iff₀ hR]
      have : Real.sqrt τ ≤ 2 * r := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      linarith
    unfold gaussMass
    refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun z => gaussE_nonneg d one_pos z)
      (Filter.Eventually.of_forall (Metric.ball_subset_ball hρ))
    exact (((continuous_gaussE d 1).continuousOn).integrableOn_compact
      (isCompact_closedBall (0 : Eucl d) (r / Real.sqrt τ))).mono_set Metric.ball_subset_closedBall

end

end UniformLSI.Lib.Sparse
