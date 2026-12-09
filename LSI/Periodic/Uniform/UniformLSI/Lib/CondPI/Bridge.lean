module

public import Mathlib
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Lib.CondPI.Main
public import UniformLSI.Lib.Kernel.LowerBound

/-!
# Bridge from the frozen interaction kernel to `heatSmooth`

* `heatKernel_conv`: the heat semigroup `p_s * p_t = p_{s+t}` in convolution form;
* `exists_kernel_lower`: a lower bound for `kernel … ε x`, uniform in `ε` and `x`;
* `kernel_add_const_eq_heatSmooth`: `g_ε + c = heatSmooth (g_0 + c) ε` pointwise;
* `condRef_add_const`: constant shifts of the potential leave `condRef` unchanged.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal

namespace UniformLSI.Lib.CondPI

open UniformLSI UniformLSI.Lib.Kernel

variable {d : ℕ}

/-! ### Heat kernel symmetry and convolution -/

theorem hk_neg_apply {τ : ℝ} (y : Torus d) : hk d τ (-y) = hk d τ y := by
  unfold hk
  congr 1
  funext k
  rw [mFourier_neg_apply, UnitAddTorus.mFourier_neg, Complex.conj_re]

theorem hk_sub_comm {τ : ℝ} (x w : Torus d) : hk d τ (x - w) = hk d τ (w - x) := by
  rw [← neg_sub, hk_neg_apply]

theorem integrable_hk_sub {τ : ℝ} (hτ : 0 < τ) (x : Torus d) :
    Integrable (fun w => hk d τ (x - w)) (torusHaar d) := by
  simp_rw [hk_sub_comm x]
  exact (integrable_hk hτ).comp_sub_right x

theorem integral_hk_sub {τ : ℝ} (hτ : 0 < τ) (x : Torus d) :
    ∫ w, hk d τ (x - w) ∂torusHaar d = 1 := by
  simp_rw [hk_sub_comm x]
  rw [integral_sub_right_eq_self (fun w => hk d τ w) x, integral_hk hτ]

/-- Heat semigroup in convolution form: `p_s * p_t = p_{s+t}`. -/
theorem heatKernel_conv (d : ℕ) (s t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    ∫ w, heatKernel d s (x - w) * heatKernel d t w ∂torusHaar d =
      heatKernel d ⟨(s : ℝ) + t, Set.mem_Ioi.2 (add_pos s.2 t.2)⟩ x := by
  have hs : 0 < (s : ℝ) := s.2
  have ht : 0 < (t : ℝ) := t.2
  set F : (Fin d → ℤ) → Torus d → ℂ := fun k w =>
    ((Port.heatCoeff (s : ℝ) k : ℂ) * UnitAddTorus.mFourier k x) *
      ((hk d t w : ℂ) * UnitAddTorus.mFourier (-k) w) with hF
  have hpt : ∀ w, ((heatKernel d s (x - w) * heatKernel d t w : ℝ) : ℂ) = ∑' k, F k w := by
    intro w
    rw [Complex.ofReal_mul, Port.heatKernel_eq_tsum s (x - w), ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [hF, mFourier_sub_apply, heatKernel_eq_hk]
    ring
  have hint : ∀ k, Integrable (F k) (torusHaar d) := fun k =>
    (integrable_hk_mul_mFourier ht (-k)).const_mul _
  have hnorm : ∀ k, ∫ w, ‖F k w‖ ∂torusHaar d = Port.heatCoeff (s : ℝ) k := by
    intro k
    have e : ∀ w, ‖F k w‖ = Port.heatCoeff (s : ℝ) k * hk d t w := by
      intro w
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, Port.norm_mFourier_apply,
        mul_one]
      rw [abs_of_pos (Port.heatCoeff_pos _ k), abs_of_pos (hk_pos ht w)]
    simp_rw [e]
    rw [integral_const_mul, integral_hk ht, mul_one]
  have hswap := integral_tsum_of_summable_integral_norm hint
    ((Port.summable_heatCoeff (d := d) hs).congr fun k => (hnorm k).symm)
  apply Complex.ofReal_injective
  have hcoe : ((∫ w, heatKernel d s (x - w) * heatKernel d t w ∂torusHaar d : ℝ) : ℂ) =
      ∫ w, ((heatKernel d s (x - w) * heatKernel d t w : ℝ) : ℂ) ∂torusHaar d :=
    integral_ofReal.symm
  rw [hcoe, integral_congr_ae (Eventually.of_forall hpt), ← hswap,
    Port.heatKernel_eq_tsum]
  refine tsum_congr fun k => ?_
  have hcoef : Port.heatCoeff ((s : ℝ) + t) k =
      Port.heatCoeff (s : ℝ) k * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * t)) := by
    unfold Port.heatCoeff
    rw [← Real.exp_add]
    congr 1
    ring
  show ∫ w, ((Port.heatCoeff (s : ℝ) k : ℂ) * UnitAddTorus.mFourier k x) *
      ((hk d t w : ℂ) * UnitAddTorus.mFourier (-k) w) ∂torusHaar d =
    (Port.heatCoeff ((s : ℝ) + t) k : ℂ) * UnitAddTorus.mFourier k x
  rw [integral_const_mul, integral_hk_mul_mFourier ht, freqSq_neg, hcoef]
  push_cast
  ring

/-! ### Uniform lower bound -/

/-- Nonnegativity shift: the kernels are bounded below uniformly in the heat time. -/
theorem exists_kernel_lower (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ε : ℝ≥0) (x : Torus d), -c ≤ kernel d s a hd hs hsd ha ε x :=
  Lib.Kernel.kernel_lower_bound d s a hd hs hsd ha

/-! ### The bridge -/

/-- Heat smoothing of the time integrand at heat time `0`. -/
theorem integral_hk_sub_mul_integrand {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (s : ℝ) (x : Torus d)
    {u : ℝ} (hu : 0 < u) :
    ∫ w, hk d ε (x - w) * integrand d s 0 w u ∂torusHaar d = integrand d s ε x u := by
  have hconv : ∫ w, hk d ε (x - w) * hk d u w ∂torusHaar d = hk d (ε + u) x :=
    heatKernel_conv d ⟨(ε : ℝ), hε⟩ ⟨u, hu⟩ x
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hε
  have hI : Integrable (fun w => hk d ε (x - w) * hk d u w) (torusHaar d) :=
    (integrable_hk hu).bdd_mul
      ((continuous_hk hε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC _)
  have e : ∀ w, hk d ε (x - w) * integrand d s 0 w u =
      u ^ (((d : ℝ) - s) / 2 - 1) * (hk d ε (x - w) * hk d u w) -
        u ^ (((d : ℝ) - s) / 2 - 1) * hk d ε (x - w) := by
    intro w
    simp only [integrand, NNReal.coe_zero, add_zero]
    ring
  simp_rw [e]
  rw [integral_sub (hI.const_mul _) ((integrable_hk_sub hε x).const_mul _), integral_const_mul,
    integral_const_mul, hconv, integral_hk_sub hε x, integrand, add_comm (ε : ℝ) u]
  ring

/-- Bridge: the shifted kernel at heat time `ε` is the heat smoothing of the shifted kernel at
time `0`. -/
theorem kernel_add_const_eq_heatSmooth (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (c : ℝ) (ε : ℝ≥0) (x : Torus d) :
    kernel d s a hd hs hsd ha ε x + c =
      heatSmooth (fun z => kernel d s a hd hs hsd ha 0 z + c) ε x := by
  by_cases hε : 0 < (ε : ℝ)
  swap
  · rw [heatSmooth_of_not_pos _ hε]
    have h0 : ε = 0 := NNReal.coe_eq_zero.1 (le_antisymm (not_lt.1 hε) ε.2)
    subst h0
    rfl
  rw [heatSmooth_of_pos _ hε]
  show _ = ∫ w, hk d ε (x - w) * (kernel d s a hd hs hsd ha 0 w + c) ∂torusHaar d
  have hx : ¬ (ε = 0 ∧ x = 0) := fun h => hε.ne' (by simp [h.1])
  rw [kernel_eq_integral d s a hd hs hsd ha ε hx]
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hε
  have hsubc : Continuous fun w : Torus d => hk d ε (x - w) :=
    (continuous_hk hε).comp (continuous_const.sub continuous_id)
  have hI1 : Integrable (fun w => hk d ε (x - w) * kernel d s a hd hs hsd ha 0 w)
      (torusHaar d) :=
    (integrable_kernel d s a hd hs hsd ha 0).bdd_mul hsubc.aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC _)
  have step1 : ∫ w, hk d ε (x - w) * (kernel d s a hd hs hsd ha 0 w + c) ∂torusHaar d =
      ∫ w, hk d ε (x - w) * kernel d s a hd hs hsd ha 0 w ∂torusHaar d + c := by
    have e : ∀ w, hk d ε (x - w) * (kernel d s a hd hs hsd ha 0 w + c) =
        hk d ε (x - w) * kernel d s a hd hs hsd ha 0 w + c * hk d ε (x - w) := fun w => by ring
    simp_rw [e]
    rw [integral_add hI1 ((integrable_hk_sub hε x).const_mul c), integral_const_mul,
      integral_hk_sub hε x, mul_one]
  have hP : Integrable (fun q : Torus d × ℝ => hk d ε (x - q.1) * integrand d s 0 q.1 q.2)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) :=
    (integrable_integrand_prod d hsd 0).bdd_mul (hsubc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC _)
  have hae : ∀ᵐ w ∂torusHaar d, hk d ε (x - w) * kernel d s a hd hs hsd ha 0 w =
      a / Real.Gamma (((d : ℝ) - s) / 2) *
        ∫ u in Set.Ioi 0, hk d ε (x - w) * integrand d s 0 w u := by
    filter_upwards [kernel_ae_eq d s a hd hs hsd ha 0] with w hw
    simp only [hw, integral_const_mul]
    ring
  have step2 : ∫ w, hk d ε (x - w) * kernel d s a hd hs hsd ha 0 w ∂torusHaar d =
      a / Real.Gamma (((d : ℝ) - s) / 2) * ∫ u in Set.Ioi 0, integrand d s ε x u := by
    rw [integral_congr_ae hae, integral_const_mul, integral_integral_swap hP]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu =>
      integral_hk_sub_mul_integrand hε s x hu
  rw [step1, step2]

/-! ### Constant shifts of the potential -/

theorem condZ_add_const (q U : Torus d → ℝ) (b : ℝ) :
    condZ q (fun z => U z + b) = condZ q U * Real.exp (-b) := by
  show ∫ X, q (X 0) * Real.exp (-(U (X 0) + b)) ∂configHaar d 1 =
    (∫ X, q (X 0) * Real.exp (-U (X 0)) ∂configHaar d 1) * Real.exp (-b)
  rw [← integral_mul_const]
  congr 1
  funext X
  rw [neg_add, Real.exp_add]
  ring

/-- Constant shifts of the potential do not change the conditional reference measure. -/
theorem condRef_add_const {d : ℕ} (q U : Torus d → ℝ) (b : ℝ) :
    condRef q (fun z => U z + b) = condRef q U := by
  show (configHaar d 1).withDensity (fun X => ENNReal.ofReal
      (q (X 0) * Real.exp (-(U (X 0) + b)) / condZ q (fun z => U z + b))) =
    (configHaar d 1).withDensity (fun X => ENNReal.ofReal
      (q (X 0) * Real.exp (-U (X 0)) / condZ q U))
  rw [condZ_add_const]
  congr 1
  funext X
  congr 1
  rw [neg_add, Real.exp_add, ← mul_assoc, mul_div_mul_right _ _ (Real.exp_pos (-b)).ne']

end UniformLSI.Lib.CondPI
