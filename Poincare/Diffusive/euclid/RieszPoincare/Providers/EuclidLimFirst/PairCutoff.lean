import RieszPoincare.Providers.EuclidLimFirst.FiniteN

/-!
# Diagonal cutoffs (`pr:macroeu#diagonal-error`, source L2672–L2685, L2758–L2761)

* `chiR r z`: a continuous cutoff, `0` for `|z| ≤ r/2`, `1` for `|z| ≥ r`.
* `pfR = pairForce · chiR`: bounded and continuous;
  `|pairForce − pfR| ≤ b s L r^{t−s} |z|^{-t}` off the diagonal (`t ≥ s`).
* `kapM`: the truncated kernel `min(M, |z|^{-t})` of L2662, here `(max |z| (M+1)⁻¹)^{-t}`.
* continuity of `μ ↦ ∫ ψ d(μ⊗μ)` on `P(ℝ^d)` (`continuous_pairIntegral`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro

variable {d : ℕ}

/-- Cutoff `min 1 (max 0 (2|z|/r − 1))`. -/
noncomputable def chiR (r : ℝ) (z : OneParticle d) : ℝ := min 1 (max 0 (2 * ‖z‖ / r - 1))

lemma chiR_nonneg (r : ℝ) (z : OneParticle d) : 0 ≤ chiR r z :=
  le_min zero_le_one (le_max_left _ _)

lemma chiR_le_one (r : ℝ) (z : OneParticle d) : chiR r z ≤ 1 := min_le_left _ _

lemma continuous_chiR (r : ℝ) : Continuous (chiR (d := d) r) := by
  unfold chiR; fun_prop

lemma chiR_eq_zero {r : ℝ} (hr : 0 < r) {z : OneParticle d} (hz : ‖z‖ ≤ r / 2) :
    chiR r z = 0 := by
  unfold chiR
  have : 2 * ‖z‖ / r - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hr]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one]

lemma chiR_eq_one {r : ℝ} (hr : 0 < r) {z : OneParticle d} (hz : r ≤ ‖z‖) : chiR r z = 1 := by
  unfold chiR
  have : 1 ≤ 2 * ‖z‖ / r - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

/-- The cut-off pair force. -/
noncomputable def pfR (s b : ℝ) (v : OneParticle d → OneParticle d) (r : ℝ)
    (p : OneParticle d × OneParticle d) : ℝ :=
  pairForce s b v p * chiR r (p.1 - p.2)

lemma continuous_pfR (s b : ℝ) {v : OneParticle d → OneParticle d} (hv : Continuous v)
    {r : ℝ} (hr : 0 < r) : Continuous (pfR s b v r) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 = p.2
  · have hev : pfR s b v r =ᶠ[𝓝 p] fun _ => 0 := by
      have hopen : IsOpen {q : OneParticle d × OneParticle d | ‖q.1 - q.2‖ < r / 2} :=
        isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)) continuous_const
      have hmem : p ∈ {q : OneParticle d × OneParticle d | ‖q.1 - q.2‖ < r / 2} := by
        simp only [mem_ofPred_eq, hp, sub_self, norm_zero]; linarith
      filter_upwards [hopen.mem_nhds hmem] with q hq
      simp only [pfR, chiR_eq_zero hr (le_of_lt hq), mul_zero]
    exact (continuousAt_const).congr hev.symm
  · exact (continuousAt_pairForce s b hv hp).mul
      ((continuous_chiR r).comp (continuous_fst.sub continuous_snd)).continuousAt

lemma abs_pfR_le {s b L : ℝ} (hs : 0 < s) (hb : 0 ≤ b) {v : OneParticle d → OneParticle d}
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L) {r : ℝ} (hr : 0 < r)
    (p : OneParticle d × OneParticle d) : |pfR s b v r p| ≤ b * s * L * (r / 2) ^ (-s) := by
  unfold pfR
  by_cases hz : ‖p.1 - p.2‖ ≤ r / 2
  · rw [chiR_eq_zero hr hz, mul_zero, abs_zero]; positivity
  · push_neg at hz
    rw [abs_mul, abs_of_nonneg (chiR_nonneg _ _)]
    calc |pairForce s b v p| * chiR r (p.1 - p.2) ≤ |pairForce s b v p| * 1 :=
          mul_le_mul_of_nonneg_left (chiR_le_one _ _) (abs_nonneg _)
      _ ≤ b * s * L * ‖p.1 - p.2‖ ^ (-s) := by rw [mul_one]; exact abs_pairForce_le hs hb hv _ _
      _ ≤ b * s * L * (r / 2) ^ (-s) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hz.le (by linarith))
            (mul_nonneg (mul_nonneg hb hs.le) hL)

/-- Diagonal error: `|q − q_r| ≤ b s L r^{t−s} |z|^{-t}` for `z ≠ 0`, `s ≤ t`. -/
lemma abs_pairForce_sub_pfR_le {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {v : OneParticle d → OneParticle d} (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {r : ℝ} (hr : 0 < r) (p : OneParticle d × OneParticle d) :
    |pairForce s b v p - pfR s b v r p| ≤ b * s * L * r ^ (t - s) * ‖p.1 - p.2‖ ^ (-t) := by
  unfold pfR
  by_cases hp : p.1 = p.2
  · have : pairForce s b v p = 0 := by
      obtain ⟨x, y⟩ := p; simp only at hp; subst hp; exact pairForce_diag s b v x
    rw [this]; simp only [zero_mul, sub_zero, abs_zero]
    have := Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) (-t)
    positivity
  have hzpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  by_cases hz : r ≤ ‖p.1 - p.2‖
  · rw [chiR_eq_one hr hz, mul_one, sub_self, abs_zero]
    have := Real.rpow_nonneg hzpos.le (-t)
    have := Real.rpow_nonneg hr.le (t - s)
    positivity
  push_neg at hz
  rw [show pairForce s b v p - pairForce s b v p * chiR r (p.1 - p.2) =
    pairForce s b v p * (1 - chiR r (p.1 - p.2)) by ring, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 - chiR r (p.1 - p.2) by linarith [chiR_le_one r (p.1 - p.2)])]
  have h1 : |pairForce s b v p| * (1 - chiR r (p.1 - p.2)) ≤ |pairForce s b v p| :=
    mul_le_of_le_one_right (abs_nonneg _) (by linarith [chiR_nonneg r (p.1 - p.2)])
  refine h1.trans ((abs_pairForce_le hs hb hv p.1 p.2).trans ?_)
  have h2 : ‖p.1 - p.2‖ ^ (-s) = ‖p.1 - p.2‖ ^ (t - s) * ‖p.1 - p.2‖ ^ (-t) := by
    rw [← Real.rpow_add hzpos]; ring_nf
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg hb hs.le) hL)) (Real.rpow_nonneg hzpos.le _)
  exact Real.rpow_le_rpow hzpos.le hz.le (by linarith)

/-! ### Truncated energy kernel -/

/-- `κ_M(z) = (max |z| (M+1)⁻¹)^{-t}`. -/
noncomputable def kapM (t : ℝ) (M : ℕ) (z : OneParticle d) : ℝ :=
  (max ‖z‖ ((M : ℝ) + 1)⁻¹) ^ (-t)

lemma kapM_pos (t : ℝ) (M : ℕ) (z : OneParticle d) : 0 < kapM t M z :=
  Real.rpow_pos_of_pos (lt_max_of_lt_right (by positivity)) _

lemma continuous_kapM (t : ℝ) (M : ℕ) : Continuous (kapM (d := d) t M) := by
  unfold kapM
  exact (continuous_norm.max continuous_const).rpow_const fun z =>
    Or.inl (ne_of_gt (lt_max_of_lt_right (by positivity)))

lemma kapM_le_bound {t : ℝ} (ht : 0 ≤ t) (M : ℕ) (z : OneParticle d) :
    kapM t M z ≤ ((M : ℝ) + 1) ^ t := by
  unfold kapM
  calc (max ‖z‖ ((M : ℝ) + 1)⁻¹) ^ (-t) ≤ (((M : ℝ) + 1)⁻¹) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by linarith)
    _ = ((M : ℝ) + 1) ^ t := by rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
          inv_inv]

lemma kapM_le_of_ne {t : ℝ} (ht : 0 ≤ t) (M : ℕ) {z : OneParticle d} (hz : z ≠ 0) :
    kapM t M z ≤ ‖z‖ ^ (-t) :=
  Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hz) (le_max_left _ _) (by linarith)

lemma kapM_zero (t : ℝ) (M : ℕ) : kapM (d := d) t M 0 = ((M : ℝ) + 1) ^ t := by
  unfold kapM
  rw [norm_zero, max_eq_right (by positivity), Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv]

/-- `ofReal κ_M(x−y) ↑ |x−y|^{-t}` in `[0,∞]` (with `+∞` on the diagonal). -/
lemma tendsto_kapM {t : ℝ} (ht : 0 < t) (x y : OneParticle d) :
    Tendsto (fun M : ℕ => ENNReal.ofReal (kapM t M (x - y))) atTop (𝓝 (edist x y ^ (-t))) := by
  by_cases hxy : x = y
  · subst hxy
    rw [edist_self, ENNReal.zero_rpow_of_neg (by linarith), sub_self]
    simp only [kapM_zero]
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    exact (tendsto_rpow_atTop ht).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  · have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hev : ∀ᶠ M : ℕ in atTop, kapM t M (x - y) = ‖x - y‖ ^ (-t) := by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (‖x - y‖)⁻¹
      filter_upwards [eventually_ge_atTop M₀] with M hM
      unfold kapM
      congr 1
      refine max_eq_left (inv_le_of_inv_le₀ hz ?_)
      have : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hz]
    exact tendsto_const_nhds.congr' (hev.mono fun M hM => by simp only [hM])

lemma kapM_mono {t : ℝ} (ht : 0 ≤ t) (z : OneParticle d) : Monotone fun M : ℕ => kapM t M z := by
  intro M M' hMM'
  unfold kapM
  refine Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right (by positivity)) ?_ (by linarith)
  refine max_le_max le_rfl ?_
  have : (M : ℝ) ≤ M' := by exact_mod_cast hMM'
  exact inv_anti₀ (by positivity) (by linarith)

/-! ### Continuity of pair functionals on `P(ℝ^d)` -/

lemma continuous_pairIntegral (ψ : OneParticle d × OneParticle d →ᵇ ℝ) :
    Continuous fun μ : ProbabilityMeasure (OneParticle d) =>
      ∫ p, ψ p ∂((μ : Measure (OneParticle d)).prod (μ : Measure (OneParticle d))) := by
  have h1 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ
  have h2 : Continuous fun μ : ProbabilityMeasure (OneParticle d) => μ.prod μ :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact h1.comp h2

lemma continuous_oneIntegral (φ : OneParticle d →ᵇ ℝ) :
    Continuous fun μ : ProbabilityMeasure (OneParticle d) =>
      ∫ x, φ x ∂(μ : Measure (OneParticle d)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ

end RieszPoincare.EuclidLimFirst
