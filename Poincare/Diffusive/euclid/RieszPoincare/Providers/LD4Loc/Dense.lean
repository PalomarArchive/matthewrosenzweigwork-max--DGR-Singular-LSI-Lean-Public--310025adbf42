import RieszPoincare.Providers.LD4.Steps
import RieszPoincare.Providers.MarkRep.Functional
import RieszPoincare.Providers.EuclidLimFirst.Extend
import RieszPoincare.Providers.EuclidLimFirst.Dense

set_option autoImplicit false

/-!
# LD4-D: the dual relation from a countable dense family (E-66)

`ld4Dense : LD4DenseStep` (source L3949–L3950, "separability of smooth compact vector fields").


`v` every member of an approximating sequence `u_m ∈ 𝒱` (uniform `C¹`) satisfies
`|D(u_m)| ≤ L∫‖u_m‖dμ`, and both sides converge, so the inequality passes to the limit.

## Copy-adaptations (same root, frozen code)
* `bpMarkedIneq_of_approx` is a copy-adaptation of `PLimLog.markedIneq_of_approx`
  (file `RieszPoincare/Providers/PLimLog/Marked.lean`, sha256
  `e5ff250893887a0f70b0e60b16904d95f8cf9f75f22ae6ef2b7e6a657e4b513a`). Substitutions:
  (a) `WellSeq hW` dropped: the well is `V = 0`, the well term vanishes (`gradient_fun_const`),
  so the `G`-estimate, `R` and the support hypotheses `huR`, `hvR` are deleted;
  (b) `IsProbabilityMeasure μ` → `IsFiniteMeasure μ` (constants carry `μ.real univ` and
  `(μ⊗μ)(univ)`; integrability via `MarkRep.integrable_divergence_of_finite`,
  `MarkRep.integrable_pairForce_of_finite`);
  (c) `hL : 0 ≤ L` removed: instead of the final `ε`-estimate (which used
  `mul_le_mul_of_nonneg_left … hL`), `D(u_m) → D(v)` and `∫‖u_m‖ → ∫‖v‖` are proved and the
  inequality `|D(u_m)| ≤ L∫‖u_m‖` is passed to the limit by `le_of_tendsto_of_tendsto'`;
  (d) `MarkedFirstOrderIneq … V` → `BPMarkedIneq` (the body at `V = 0`).
* `abs_PF_le_of_finite` is a copy-adaptation of `EuclidLimFirst.abs_PF_le`
  (file `RieszPoincare/Providers/EuclidLimFirst/Extend.lean`, sha256
  `18e70eeb2f75008cfd20ba434546a5a9d268335609a0ae4cc2e0c25d4855db00`). Substitutions:
  `IsProbabilityMeasure μ` → `IsFiniteMeasure μ`; the constant `1 + E` becomes
  `((μ⊗μ)(univ) + E).toReal`; `measure_univ, mul_one, lintegral_prod_edist` →
  `one_mul, MarkRep.lintegral_prod_edist_eq`; deprecated `ofReal_norm_eq_enorm` → `ofReal_norm`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4Loc

open RieszPoincare.Providers.LD4 RieszPoincare.Providers.BPLimit
open RieszPoincare.Providers.BoundedProfile
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.EuclidLimFirst
open RieszPoincare.Providers.MarkRep

variable {d : ℕ}

/-- Copy-adaptation of `EuclidLimFirst.abs_PF_le` to finite `μ` (see the module docstring). -/
lemma abs_PF_le_of_finite {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {w : OneParticle d → OneParticle d} (hw : ∀ x y, ‖w x - w y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hE : pairEnergy t μ < ⊤) :
    |PF s b w μ| ≤ b * s * L * ((μ.prod μ) univ + pairEnergy t μ).toReal := by
  have hpt : ∀ p : OneParticle d × OneParticle d, ‖pairForce s b w p‖ₑ ≤
      ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) := by
    intro p
    rw [← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |pairForce s b w p| ≤
          ENNReal.ofReal (b * s * L * (1 + ‖p.1 - p.2‖ ^ (-t))) :=
          ENNReal.ofReal_le_ofReal ((abs_pairForce_le hs hb hw p.1 p.2).trans
            (mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hs hst _)
              (mul_nonneg (mul_nonneg hb hs.le) hL)))
      _ = ENNReal.ofReal (b * s * L) * (1 + ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hb hs.le) hL),
            ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _
  have hle : ‖PF s b w μ‖ₑ ≤
      ENNReal.ofReal (b * s * L) * ((μ.prod μ) univ + pairEnergy t μ) := by
    unfold PF
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hpt).trans (le_of_eq ?_))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_const, one_mul, lintegral_prod_edist_eq]
  have hfin : ENNReal.ofReal (b * s * L) * ((μ.prod μ) univ + pairEnergy t μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hE.ne⟩)
  rw [← ofReal_norm, Real.norm_eq_abs] at hle
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hb hs.le) hL)] at this

/-- A real sequence with `|a m − a₀| ≤ K ε` eventually, for every `ε > 0`, converges to `a₀`. -/
lemma tendsto_of_eventually_abs_sub_le {a : ℕ → ℝ} {a₀ K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε > 0, ∀ᶠ m in atTop, |a m - a₀| ≤ K * ε) : Tendsto a atTop (𝓝 a₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / (K + 1)) (by positivity)] with m hm
  rw [Real.dist_eq]
  refine lt_of_le_of_lt hm ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- `BPMarkedIneq` in terms of the defect `∫ div w dμ − (β/2) PF w μ`. -/
lemma bpMarkedIneq_iff_PF {s bds β L : ℝ} {w : OneParticle d → OneParticle d}
    {μ : Measure (OneParticle d)} :
    BPMarkedIneq s bds β L w μ ↔
      |∫ x, divergence w x ∂μ - β / 2 * PF s bds w μ| ≤ L * ∫ x, ‖w x‖ ∂μ := by
  unfold BPMarkedIneq
  simp only [gradient_fun_const, inner_zero_right, sub_zero]
  rfl

/-- **Extension along uniform `C¹` approximation** for `BPMarkedIneq`, finite `μ`, any real `L`.
Copy-adaptation of `PLimLog.markedIneq_of_approx` (see the module docstring). -/
theorem bpMarkedIneq_of_approx {s bds β L : ℝ} (hs : 0 < s) (hb : 0 < bds)
    {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    (hE : β = 0 ∨ ∃ t, s ≤ t ∧ pairEnergy t μ < ⊤)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {u : ℕ → OneParticle d → OneParticle d}
    (hu : ∀ m, ContDiff ℝ ∞ (u m) ∧ HasCompactSupport (u m))
    (hconv : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x, ‖u m x - v x‖ ≤ ε ∧
      ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε)
    (hfo : ∀ m, BPMarkedIneq s bds β L (u m) μ) :
    BPMarkedIneq s bds β L v μ := by
  set D : (OneParticle d → OneParticle d) → ℝ := fun w =>
    ∫ x, divergence w x ∂μ - β / 2 * PF s bds w μ with hDdef
  have hDu : ∀ m, |D (u m)| ≤ L * ∫ x, ‖u m x‖ ∂μ := fun m => bpMarkedIneq_iff_PF.1 (hfo m)
  have hnI : ∀ w : OneParticle d → OneParticle d, Continuous w → HasCompactSupport w →
      Integrable (fun x => ‖w x‖) μ := fun w hw hwc => by
    obtain ⟨M, hM⟩ := hw.bounded_above_of_compact_support hwc
    exact Integrable.of_bound hw.norm.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hM x)
  set μr : ℝ := μ.real univ
  have hμr : 0 ≤ μr := measureReal_nonneg
  -- pair constant
  obtain ⟨Kp, hKp0, hKp⟩ : ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ ε > 0, ∀ m,
      (∀ x, ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε) →
      |β / 2 * PF s bds (u m) μ - β / 2 * PF s bds v μ| ≤ Kp * ε := by
    rcases hE with hβ | ⟨t, hst, hEt⟩
    · exact ⟨0, le_rfl, fun ε _ m _ => by simp [hβ]⟩
    refine ⟨|β| / 2 * (bds * s * ((μ.prod μ) univ + pairEnergy t μ).toReal), by positivity,
      fun ε hε m hm => ?_⟩
    obtain ⟨Lu, hLu⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hu m).2 (hu m).1 (by simp)
    obtain ⟨Lv, hLv⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hv (by simp)
    have hi1 := integrable_pairForce_of_finite hs hb.le hst (hu m).1.continuous
      (fun x y => hLu.norm_sub_le x y) Lu.2 μ hEt
    have hi2 := integrable_pairForce_of_finite hs hb.le hst hv.continuous
      (fun x y => hLv.norm_sub_le x y) Lv.2 μ hEt
    have hwL : ∀ x y, ‖(u m - v) x - (u m - v) y‖ ≤ ε * ‖x - y‖ := by
      intro x y
      have hd : ∀ z ∈ (univ : Set (OneParticle d)), DifferentiableAt ℝ (u m - v) z :=
        fun z _ => (((hu m).1.differentiable (by simp)) z).sub ((hv.differentiable (by simp)) z)
      have hbd : ∀ z ∈ (univ : Set (OneParticle d)), ‖fderiv ℝ (u m - v) z‖ ≤ ε := by
        intro z _
        rw [fderiv_sub (((hu m).1.differentiable (by simp)) z) ((hv.differentiable (by simp)) z)]
        exact hm z
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hbd (mem_univ y) (mem_univ x)
    have hdiff : PF s bds (u m) μ - PF s bds v μ = PF s bds (u m - v) μ := by
      unfold PF
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun p => pairForce_sub s bds _ _ p)
    rw [← mul_sub, hdiff, abs_mul, abs_div, abs_two]
    have := abs_PF_le_of_finite hs hb.le hst hwL hε.le μ hEt
    calc |β| / 2 * |PF s bds (u m - v) μ| ≤
          |β| / 2 * (bds * s * ε * ((μ.prod μ) univ + pairEnergy t μ).toReal) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = |β| / 2 * (bds * s * ((μ.prod μ) univ + pairEnergy t μ).toReal) * ε := by ring
  -- convergence of the defect
  have hDlim : Tendsto (fun m => D (u m)) atTop (𝓝 (D v)) := by
    refine tendsto_of_eventually_abs_sub_le (K := d * μr + Kp) (by positivity)
      fun ε hε => ?_
    filter_upwards [hconv ε hε] with m hm
    have h1 : |∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ| ≤ d * ε * μr := by
      rw [← integral_sub (integrable_divergence_of_finite (hu m).1 (hu m).2 μ)
        (integrable_divergence_of_finite hv hvc μ), ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_divergence_sub_le x).trans
        (mul_le_mul_of_nonneg_left (hm x).2 (Nat.cast_nonneg d))
    have h3 := hKp ε hε m fun x => (hm x).2
    have e : D (u m) - D v = (∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ) -
        (β / 2 * PF s bds (u m) μ - β / 2 * PF s bds v μ) := by simp only [hDdef]; ring
    rw [e]
    calc _ ≤ |∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ| +
          |β / 2 * PF s bds (u m) μ - β / 2 * PF s bds v μ| := abs_sub _ _
      _ ≤ d * ε * μr + Kp * ε := add_le_add h1 h3
      _ = (d * μr + Kp) * ε := by ring
  -- convergence of the mass term
  have hNlim : Tendsto (fun m => ∫ x, ‖u m x‖ ∂μ) atTop (𝓝 (∫ x, ‖v x‖ ∂μ)) := by
    refine tendsto_of_eventually_abs_sub_le (K := μr) hμr fun ε hε => ?_
    filter_upwards [hconv ε hε] with m hm
    rw [← integral_sub (hnI _ (hu m).1.continuous (hu m).2) (hnI v hv.continuous hvc),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε) (Eventually.of_forall fun x => ?_)).trans
      (le_of_eq (mul_comm _ _))
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (hm x).1
  rw [bpMarkedIneq_iff_PF]
  exact le_of_tendsto_of_tendsto' hDlim.abs (hNlim.const_mul L) hDu

/-- **LD4-D** (`LD4DenseStep`, source L3949–L3950). -/
theorem ld4Dense : LD4DenseStep := by
  intro d s bds β L hP hβ
  obtain ⟨hd2, hsd, -, hb⟩ := hP
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  obtain ⟨𝒱, h𝒱c, h𝒱, h𝒱d⟩ := exists_countable_dense_fields (d := d)
  refine ⟨𝒱, h𝒱c, h𝒱, fun μ hμ hE h𝒱I v hv hvc => ?_⟩
  obtain ⟨r, hr⟩ := hvc.isCompact.isBounded.subset_closedBall (0 : OneParticle d)
  have hvR : tsupport v ⊆ closedBall (0 : OneParticle d) (⌈r⌉₊ : ℕ) :=
    hr.trans (closedBall_subset_closedBall (Nat.le_ceil r))
  obtain ⟨u, hu𝒱, -, hconv⟩ := h𝒱d ⌈r⌉₊ v hv hvR
  have hE' : β = 0 ∨ ∃ t, s ≤ t ∧ pairEnergy t μ < ⊤ := by
    rcases hβ.eq_or_lt with h | h
    · exact Or.inl h.symm
    · obtain ⟨t₁, hst, -, hEt⟩ := hE h
      exact Or.inr ⟨t₁, hst.le, hEt⟩
  exact bpMarkedIneq_of_approx hs hb hE' hv hvc (fun m => h𝒱 _ (hu𝒱 m)) hconv
    (fun m => h𝒱I _ (hu𝒱 m))

end RieszPoincare.Providers.LD4Loc
