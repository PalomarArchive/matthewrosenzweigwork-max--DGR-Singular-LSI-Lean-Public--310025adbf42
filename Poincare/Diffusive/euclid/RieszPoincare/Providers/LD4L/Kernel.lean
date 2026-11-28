import RieszPoincare.Providers.LD4L.Tensor
import RieszPoincare.Providers.EuclidLimFirst.Limit

set_option autoImplicit false

/-!
# The pair kernel on sub-probability profiles (E-67, lane L-b)

* `pfR_escape`: the cut-off pair force `q_v χ_r` vanishes when one point escapes
  (`|q_v(x,y)| ≤ b s ‖v‖∞ |x−y|^{-s-1}` once `x ∉ supp v`), i.e. it is in `C₀(ℝ^{2d})`
  (L3927–L3929, "including when exactly one point escapes").
* Finite-measure versions of the `EuclidLimFirst.ThetaPair` energy lemmas (mass `≤ 1` replaces
  probability): `integrable_pairForce_fin`, `enorm_PF_le`, `ofReal_abs_PF_sub_PFr_le_fin`.
* `ucyl_PFr`: `μ ↦ ∬ q_vχ_r dμdμ` is a uniform limit of cylinder functionals on `𝓜≤1`.

*Copy-adaptation record.* `lintegral_prod_edist_fin`, `integrable_pairForce_fin` and
`ofReal_abs_PF_sub_PFr_le_fin` are adapted from
`RieszPoincare/Providers/EuclidLimFirst/ThetaPair.lean` (same root, sha256
`649ef5579e1bfc96299af7113cdc7f06dfe7b059503c737c7bf9562d99786326`), lemmas
`lintegral_prod_edist`, `integrable_pairForce`, `ofReal_abs_PF_sub_PFr_le`, with the
substitutions `[IsProbabilityMeasure μ] ↦ [IsFiniteMeasure μ]` (resp. `[SFinite μ]`),
`measure_univ, mul_one ↦ measure_lt_top` (finite total mass `(μ⊗μ)(ℝ^{2d})`), and
`lintegral_prod_edist ↦ lintegral_prod_edist_fin`.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4L

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit RieszPoincare.Providers.LD4
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst

variable {d : ℕ}

theorem ldDefect_eq (s bds β : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) :
    ldDefect s bds β v μ = ∫ x, divergence v x ∂μ - β / 2 * PF s bds v μ := rfl

theorem exists_lip {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) : ∃ Lv : ℝ, 0 < Lv ∧ ∀ x y, ‖v x - v y‖ ≤ Lv * ‖x - y‖ := by
  obtain ⟨L0, hL0⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hv (by simp)
  refine ⟨(L0 : ℝ) + 1, by positivity, fun x y => ?_⟩
  have := hL0.norm_sub_le x y
  nlinarith [norm_nonneg (x - y)]

/-! ### One-point escape -/

theorem abs_pairForce_escape {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    {v : OneParticle d → OneParticle d} {Rv Mv ρ : ℝ} (hsupp : tsupport v ⊆ closedBall 0 Rv)
    (hMv : ∀ x, ‖v x‖ ≤ Mv) (hρ1 : 1 ≤ ρ) {x y : OneParticle d} (hx : Rv + ρ < ‖x‖) :
    |pairForce s b v (x, y)| ≤ b * s * Mv / ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  have hvx : v x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hsupp h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  by_cases hvy : v y = 0
  · simp only [pairForce, hvx, hvy, sub_self, inner_zero_left, abs_zero]
    positivity
  have hy : ‖y‖ ≤ Rv := by
    have := hsupp (subset_tsupport v hvy)
    rwa [mem_closedBall, dist_zero_right] at this
  have hz : ρ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y; linarith
  have hz0 : 0 < ‖x - y‖ := by linarith
  have hxy : x ≠ y := fun h => by rw [h, sub_self, norm_zero] at hz0; exact lt_irrefl _ hz0
  rw [pairForce_of_ne s b v hxy, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
  have h1 : |⟪v x - v y, x - y⟫| ≤ Mv * ‖x - y‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ hz0.le)
    rw [hvx, zero_sub, norm_neg]; exact hMv y
  have h2 : ‖x - y‖ ^ (-s - 2) * ‖x - y‖ = ‖x - y‖ ^ (-s - 1) := by
    rw [show (-s - 1) = (-s - 2) + 1 by ring, Real.rpow_add hz0, Real.rpow_one]
  have h3 : ‖x - y‖ ^ (-s - 1) ≤ ‖x - y‖ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h4 : ‖x - y‖ ^ (-1 : ℝ) ≤ 1 / ρ := by
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ hρ0 hz
  calc b * s * ‖x - y‖ ^ (-s - 2) * |⟪v x - v y, x - y⟫|
      ≤ b * s * ‖x - y‖ ^ (-s - 2) * (Mv * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = b * s * Mv * (‖x - y‖ ^ (-s - 2) * ‖x - y‖) := by ring
    _ ≤ b * s * Mv * (1 / ρ) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = b * s * Mv / ρ := by ring

/-- **L-b, one-point escape.** -/
theorem pfR_escape {s b r : ℝ} (hs : 0 < s) (hb : 0 ≤ b) {v : OneParticle d → OneParticle d}
    (hvc : Continuous v) (hv : HasCompactSupport v) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y : OneParticle d, (R < ‖x‖ ∨ R < ‖y‖) → |pfR s b v r (x, y)| ≤ η := by
  obtain ⟨Rv0, hRv0⟩ := hv.isCompact.isBounded.subset_closedBall 0
  set Rv := max Rv0 0
  have hsupp : tsupport v ⊆ closedBall 0 Rv := hRv0.trans (closedBall_subset_closedBall
    (le_max_left _ _))
  obtain ⟨Mv0, hMv0⟩ := hvc.bounded_above_of_compact_support hv
  set Mv := max Mv0 0
  have hMv : ∀ x, ‖v x‖ ≤ Mv := fun x => (hMv0 x).trans (le_max_left _ _)
  set ρ := max 1 (b * s * Mv / η)
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hbd : b * s * Mv / ρ ≤ η := by
    rw [div_le_iff₀ (by linarith)]
    have := le_max_right 1 (b * s * Mv / η)
    rw [div_le_iff₀ hη] at this
    linarith
  have hR0 : 0 ≤ Rv + ρ := by have := le_max_right Rv0 0; linarith
  refine ⟨Rv + ρ, hR0, fun x y hxy => ?_⟩
  have hpf : |pfR s b v r (x, y)| ≤ |pairForce s b v (x, y)| := by
    unfold pfR
    rw [abs_mul, abs_of_nonneg (chiR_nonneg _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (chiR_le_one _ _)
  refine hpf.trans ?_
  rcases hxy with hx | hy
  · exact (abs_pairForce_escape hs hb hsupp hMv hρ1 hx).trans hbd
  · rw [← pairForce_symm]
    exact (abs_pairForce_escape hs hb hsupp hMv hρ1 hy).trans hbd

/-! ### Finite-measure energy lemmas (copy-adapted, see the module docstring) -/

lemma lintegral_prod_edist_fin (μ : Measure (OneParticle d)) [SFinite μ] (t : ℝ) :
    ∫⁻ p, edist p.1 p.2 ^ (-t) ∂(μ.prod μ) = pairEnergy t μ := by
  rw [lintegral_prod _ ((continuous_fst.edist continuous_snd).measurable.pow_const _).aemeasurable]
  rfl

lemma integrable_pairForce_fin {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {v : OneParticle d → OneParticle d} (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hE : pairEnergy t μ < ⊤) :
    Integrable (pairForce s b v) (μ.prod μ) := by
  refine ⟨(measurable_pairForce s b hvc).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hpt : ∀ p : OneParticle d × OneParticle d, ‖pairForce s b v p‖ₑ ≤
      ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) := by
    intro p
    rw [← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |pairForce s b v p| ≤ ENNReal.ofReal (b * s * L * (1 + ‖p.1 - p.2‖ ^ (-t))) :=
          ENNReal.ofReal_le_ofReal ((abs_pairForce_le hs hb hv p.1 p.2).trans
            (mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hs hst _)
              (mul_nonneg (mul_nonneg hb hs.le) hL)))
      _ = ENNReal.ofReal (b * s * L) * (1 + ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hb hs.le) hL),
            ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _
  calc ∫⁻ p, ‖pairForce s b v p‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ p, ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) ∂(μ.prod μ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (b * s * L) * ((μ.prod μ) Set.univ + pairEnergy t μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_prod_edist_fin]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, hE⟩)

lemma prod_univ_le_one {μ : Measure (OneParticle d)} (hμ : μ Set.univ ≤ 1) :
    (μ.prod μ) Set.univ ≤ 1 := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  calc μ Set.univ * μ Set.univ ≤ 1 * 1 := mul_le_mul' hμ hμ
    _ = 1 := one_mul 1

/-- `‖PF μ‖ₑ ≤ b s L (1 + pairEnergy t μ)` for `μ(ℝ^d) ≤ 1`. -/
lemma enorm_PF_le {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {v : OneParticle d → OneParticle d}
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {μ : Measure (OneParticle d)} (hμ : μ Set.univ ≤ 1) :
    ‖PF s b v μ‖ₑ ≤ ENNReal.ofReal (b * s * L) * (1 + pairEnergy t μ) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hpt : ∀ p : OneParticle d × OneParticle d, ‖pairForce s b v p‖ₑ ≤
      ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) := by
    intro p
    rw [← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |pairForce s b v p| ≤ ENNReal.ofReal (b * s * L * (1 + ‖p.1 - p.2‖ ^ (-t))) :=
          ENNReal.ofReal_le_ofReal ((abs_pairForce_le hs hb hv p.1 p.2).trans
            (mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hs hst _)
              (mul_nonneg (mul_nonneg hb hs.le) hL)))
      _ = ENNReal.ofReal (b * s * L) * (1 + ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hb hs.le) hL),
            ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _
  calc ∫⁻ p, ‖pairForce s b v p‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ p, ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) ∂(μ.prod μ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (b * s * L) * ((μ.prod μ) Set.univ + pairEnergy t μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_prod_edist_fin]
    _ ≤ _ := by gcongr; exact prod_univ_le_one hμ

/-- Single-measure diagonal error, finite `μ`. -/
lemma ofReal_abs_PF_sub_PFr_le_fin {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {v : OneParticle d → OneParticle d} (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 < L) {r : ℝ} (hr : 0 < r)
    (hb' : 0 < b) (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] :
    ENNReal.ofReal |PF s b v μ - PFr s b v r μ| ≤
      ENNReal.ofReal (b * s * L * r ^ (t - s)) * pairEnergy t μ := by
  by_cases hE : pairEnergy t μ = ⊤
  · rw [hE, ENNReal.mul_top (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have := Real.rpow_pos_of_pos hr (t - s)
      positivity)]
    exact le_top
  have hEl : pairEnergy t μ < ⊤ := lt_top_iff_ne_top.2 hE
  have hi1 := integrable_pairForce_fin hs hb hst hvc hv hL.le μ hEl
  have hi2 : Integrable (pfR s b v r) (μ.prod μ) :=
    (pfRBCF hs hb hvc hv hL.le hr).integrable _
  unfold PF PFr
  rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_prod_edist_fin, ← lintegral_const_mul _
    ((continuous_fst.edist continuous_snd).measurable.pow_const _)]
  refine lintegral_mono fun p => ?_
  rw [← ofReal_norm, Real.norm_eq_abs]
  calc ENNReal.ofReal |pairForce s b v p - pfR s b v r p|
      ≤ ENNReal.ofReal (b * s * L * r ^ (t - s) * ‖p.1 - p.2‖ ^ (-t)) :=
        ENNReal.ofReal_le_ofReal (abs_pairForce_sub_pfR_le hs hb hst hv hL.le hr p)
    _ = ENNReal.ofReal (b * s * L * r ^ (t - s)) * ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t)) :=
        ENNReal.ofReal_mul (by have := Real.rpow_pos_of_pos hr (t - s); positivity)
    _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _

/-! ### Uniform cylinder approximation of the cut-off pair functional -/

theorem ucyl_PFr {s b L : ℝ} (hs : 0 < s) (hb : 0 ≤ b) {v : OneParticle d → OneParticle d}
    (hvc : Continuous v) (hv : HasCompactSupport v)
    (hvL : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L) {r : ℝ} (hr : 0 < r) :
    UCyl (PFr s b v r) := by
  intro ε hε
  obtain ⟨R, -, hR⟩ := pfR_escape (r := r) hs hb hvc hv (half_pos hε)
  obtain ⟨T, hT, hTa⟩ := exists_tensor_approx (continuous_pfR s b hvc hr) (half_pos hε).le
    hR (half_pos hε)
  refine ⟨_, isCyl_integral_tensor hT, fun μ hμ => ?_⟩
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hi2 : Integrable (pfR s b v r) (μ.prod μ) :=
    (pfRBCF hs hb hvc hvL hL hr).integrable _
  unfold PFr
  rw [← integral_sub hi2 (hT.integrable μ), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε)
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; linarith [hTa p])).trans ?_
  have h1 : (μ.prod μ).real Set.univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prod_univ_le_one hμ)
  have := mul_le_mul_of_nonneg_left h1 hε.le
  simpa using this

theorem IsCyl.mul_ucyl {W P : Measure (OneParticle d) → ℝ} (hW : IsCyl W) (hP : UCyl P) :
    UCyl fun μ => W μ * P μ := by
  intro ε hε
  obtain ⟨M, hM⟩ := hW.exists_bound
  obtain ⟨G, hG, hPG⟩ := hP (ε / (|M| + 1)) (by positivity)
  refine ⟨_, hW.mul hG, fun μ hμ => ?_⟩
  rw [← mul_sub, abs_mul]
  calc |W μ| * |P μ - G μ| ≤ |M| * (ε / (|M| + 1)) :=
        mul_le_mul ((hM μ hμ).trans (le_abs_self M)) (hPG μ hμ) (abs_nonneg _) (abs_nonneg _)
    _ ≤ (|M| + 1) * (ε / (|M| + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

/-- `W · farIntegrand` is a uniform limit of cylinder functionals. -/
theorem ucyl_cylW_far {s bds : ℝ} (hs : 0 < s) (hb : 0 ≤ bds) {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (β L σ : ℝ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} {φ : Fin n → OneParticle d → ℝ} {Φ : (Fin n → ℝ) → ℝ} (hΦ : CylWeightData φ Φ) :
    UCyl fun μ => cylW φ Φ μ * farIntegrand s bds β L σ r v μ := by
  obtain ⟨Lv, hLv, hvL⟩ := exists_lip hv hvc
  have hA : IsCyl fun μ => cylW φ Φ μ *
      (σ * ∫ x, divergence v x ∂μ - L * ∫ x, ‖v x‖ ∂μ) :=
    (isCyl_cylW hΦ).mul (((isCyl_integral (continuous_divergence hv)
      (hasCompactSupport_divergence hvc)).const_mul σ).sub
      ((isCyl_integral hv.continuous.norm hvc.norm).const_mul L))
  have hP := ((isCyl_cylW hΦ).mul_ucyl (ucyl_PFr hs hb hv.continuous hvc hvL hLv.le hr)).const_mul
    (-(σ * β / 2))
  have := hA.ucyl.add hP
  have heq : (fun μ => cylW φ Φ μ * farIntegrand s bds β L σ r v μ) = fun μ =>
      cylW φ Φ μ * (σ * ∫ x, divergence v x ∂μ - L * ∫ x, ‖v x‖ ∂μ) +
        -(σ * β / 2) * (cylW φ Φ μ * PFr s bds v r μ) := by
    funext μ; simp only [farIntegrand, PFr]; ring
  rw [heq]; exact this

end RieszPoincare.Providers.LD4L
