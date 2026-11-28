import RieszPoincare.Providers.EuclidLimFirst.ThetaPair
import RieszPoincare.Providers.EuclidMacroCore.Assembly
import RieszPoincare.Providers.Norm.Normalization

/-!
# Consequences of the standing data `MacroSetting` used in the limit passage

* positivity facts, `P_N` and `ν_N` are probability measures;
* the difference quotients `loF`, `hiF` of `V_N` converge uniformly to those of `V`;
* the `ν_N`-level diagonal error, from `eq:eumoment` (`euMoment`): the expected cutoff error of
  the pair functional is `O(r^{t₀−s})` uniformly in `N` (`pairErr_le`, L2672–L2685).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

section Setting

variable {s b B lam Lam C₀ : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
  {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}

lemma MacroSetting.s_pos (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) : 0 < s := by
  obtain ⟨⟨hd, hs, -, -⟩, -⟩ := h
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

lemma MacroSetting.d_pos (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) : 0 < d := by
  obtain ⟨⟨hd, -⟩, -⟩ := h; omega

lemma MacroSetting.b_pos (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) : 0 < b :=
  h.1.2.2.2

lemma MacroSetting.beta_nonneg (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) :
    0 ≤ β :=
  ge_of_tendsto' h.2.2.2.1 fun k => (h.2.2.1 k).1

lemma MacroSetting.beta_le (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) : β ≤ B :=
  le_of_tendsto' h.2.2.2.1 fun k => (h.2.2.1 k).2

lemma MacroSetting.B_nonneg (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) : 0 ≤ B :=
  (h.2.2.1 0).1.trans (h.2.2.1 0).2

lemma MacroSetting.isProb_P (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) (k : ℕ) :
    IsProbabilityMeasure (macroLaw d (N k) s b (βs k) (Vs k)) := by
  have hd := MacroSetting.d_pos h
  have hs := MacroSetting.s_pos h
  have hb := MacroSetting.b_pos h
  obtain ⟨-, -, hβ, -, ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, -⟩, -⟩ := h
  have hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ ≤ Vs k y := fun y => by
    have := ray_lower_bound (hVs k) hlam.le hLam.le hC₀ (hH k) (hrad k) y
    rw [h0 k] at this; linarith
  have hint := integrable_exp_neg (hVs k).continuous hlam hlow
  exact (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (N := N k) hd hs
    (mul_nonneg (mul_nonneg (hβ k).1 hb.le) hs.le) (Vs k) hint).1

lemma MacroSetting.isProb_ν (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) (k : ℕ) :
    IsProbabilityMeasure (testLaw d (N k) s b (βs k) (Vs k) (f k)) :=
  isProbabilityMeasure_testLaw (h.2.2.2.2.2.2.2.1 k)

lemma MacroSetting.le_N (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) (k : ℕ) :
    k ≤ N k := h.2.1.id_le k

lemma MacroSetting.energy_nonneg (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) (k : ℕ) :
    0 ≤ PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k) :=
  integral_nonneg fun X => sq_nonneg _

lemma MacroSetting.V_cont (h : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) : Continuous V :=
  h.2.2.2.2.1.2.2.2.2.2.2.2.continuous
    (Eventually.of_forall fun k => (h.2.2.2.2.1.2.2.2.1 k).continuous).frequently

end Setting

/-! ### Uniform convergence of the difference quotients -/

lemma tendsto_sup_shift {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hV : TendstoLocallyUniformly Vs V atTop) {v : OneParticle d → OneParticle d}
    (hvc : Continuous v) (hv : HasCompactSupport v) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ tsupport v, |Vs k (x + c • v x) - V (x + c • v x)| ≤ ε := by
  have hK : IsCompact ((fun x => x + c • v x) '' tsupport v) :=
    hv.isCompact.image (by fun_prop : Continuous fun x => x + c • v x)
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hV) _ hK
  rw [Metric.tendstoUniformlyOn_iff] at hU
  filter_upwards [hU ε hε] with k hk x hx
  have := hk _ (mem_image_of_mem _ hx)
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

lemma tendsto_unif_hiF {Lam : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hV : TendstoLocallyUniformly Vs V atTop) {v : OneParticle d → OneParticle d}
    (hvc : Continuous v) (hv : HasCompactSupport v) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, |hiF Lam (Vs k) v t x - hiF Lam V v t x| ≤ ε := by
  filter_upwards [tendsto_sup_shift hV hvc hv 0 (by positivity : 0 < ε * t / 2),
    tendsto_sup_shift hV hvc hv (-t) (by positivity : 0 < ε * t / 2)] with k h0 h1 x
  by_cases hx : x ∈ tsupport v
  · have a0 := h0 x hx
    have a1 := h1 x hx
    simp only [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at a0 a1
    unfold hiF
    rw [show (Vs k x - Vs k (x - t • v x)) / t + Lam * t * ‖v x‖ ^ 2 / 2 -
        ((V x - V (x - t • v x)) / t + Lam * t * ‖v x‖ ^ 2 / 2) =
        ((Vs k x - V x) - (Vs k (x - t • v x) - V (x - t • v x))) / t by field_simp; ring,
      abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |Vs k x - V x - (Vs k (x - t • v x) - V (x - t • v x))|
        ≤ |Vs k x - V x| + |Vs k (x - t • v x) - V (x - t • v x)| := abs_sub _ _
      _ ≤ ε * t / 2 + ε * t / 2 := add_le_add a0 a1
      _ = ε * t := by ring
  · rw [hiF_eq_zero (image_eq_zero_of_notMem_tsupport hx),
      hiF_eq_zero (image_eq_zero_of_notMem_tsupport hx), sub_self, abs_zero]
    exact hε.le

lemma tendsto_unif_loF {Lam : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hV : TendstoLocallyUniformly Vs V atTop) {v : OneParticle d → OneParticle d}
    (hvc : Continuous v) (hv : HasCompactSupport v) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, |loF Lam (Vs k) v t x - loF Lam V v t x| ≤ ε := by
  filter_upwards [tendsto_sup_shift hV hvc hv 0 (by positivity : 0 < ε * t / 2),
    tendsto_sup_shift hV hvc hv t (by positivity : 0 < ε * t / 2)] with k h0 h1 x
  by_cases hx : x ∈ tsupport v
  · have a0 := h0 x hx
    have a1 := h1 x hx
    simp only [zero_smul, add_zero] at a0 a1
    unfold loF
    rw [show (Vs k (x + t • v x) - Vs k x) / t - Lam * t * ‖v x‖ ^ 2 / 2 -
        ((V (x + t • v x) - V x) / t - Lam * t * ‖v x‖ ^ 2 / 2) =
        ((Vs k (x + t • v x) - V (x + t • v x)) - (Vs k x - V x)) / t by field_simp; ring,
      abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |Vs k (x + t • v x) - V (x + t • v x) - (Vs k x - V x)|
        ≤ |Vs k (x + t • v x) - V (x + t • v x)| + |Vs k x - V x| := abs_sub _ _
      _ ≤ ε * t / 2 + ε * t / 2 := add_le_add a1 a0
      _ = ε * t := by ring
  · rw [loF_eq_zero (image_eq_zero_of_notMem_tsupport hx),
      loF_eq_zero (image_eq_zero_of_notMem_tsupport hx), sub_self, abs_zero]
    exact hε.le

end RieszPoincare.EuclidLimFirst
