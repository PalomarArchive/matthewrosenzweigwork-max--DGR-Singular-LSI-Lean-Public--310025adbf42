module

public import RieszPoincare.Providers.SmoothCase.Micro.DiluteFlow

@[expose] public section

set_option autoImplicit false

/-!
# `lem:dilute#transport-variance`: the path estimate

INTERNAL PROVIDER STATEMENTS (no frozen counterpart), source `lem:dilute`, L1381–L1386:
`∫ |f - f∘T_{v_*}|² dν ≤ n v_* ∫_0^{v_*} ∫ |∇f|² d(T_v)_#ν dv`, here in unnormalized form
(weight `w`, `0 ≤ w ≤ 1`, on the chamber).

* `sq_intervalIntegral_le` — `(∫_0^a φ)² ≤ a ∫_0^a φ²`.
* `sq_flowT_sub_le` — pointwise: `|f(T_a x) - f(x)|² ≤ a n ∫_0^a |∇f|²(T_v x) dv`.
* `integrableOn_chamber_of_continuous` — bounded tests on the chamber are integrable.
* `setIntegral_sq_flowT_sub_le` — the integrated form (Fubini).
-/

open MeasureTheory Set
open RieszPoincare.Providers.Chamber

namespace RieszPoincare.Providers.SmoothCase.Micro

variable {n d : ℕ} (j0 : Fin d)

/-- Cauchy–Schwarz on `[0, a]`: `(∫_0^a φ)² ≤ a ∫_0^a φ²`. -/
lemma sq_intervalIntegral_le {φ : ℝ → ℝ} (hφ : Continuous φ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ v in (0 : ℝ)..a, φ v) ^ 2 ≤ a * ∫ v in (0 : ℝ)..a, φ v ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  set I := ∫ v in (0 : ℝ)..a, φ v
  set m := I / a
  have h1 : ∫ v in (0 : ℝ)..a, 2 * m * φ v ≤ ∫ v in (0 : ℝ)..a, (φ v ^ 2 + m ^ 2) := by
    refine intervalIntegral.integral_mono_on ha.le ((hφ.const_mul _).intervalIntegrable _ _)
      (((hφ.pow 2).add continuous_const).intervalIntegrable _ _) fun v _ => ?_
    nlinarith [sq_nonneg (φ v - m)]
  have h2 : ∫ v in (0 : ℝ)..a, (φ v ^ 2 + m ^ 2) = (∫ v in (0 : ℝ)..a, φ v ^ 2) + a * m ^ 2 := by
    rw [intervalIntegral.integral_add (f := fun v => φ v ^ 2) (g := fun _ => m ^ 2)
      ((hφ.pow 2).intervalIntegrable _ _) intervalIntegrable_const]
    simp
  have h3 : ∫ v in (0 : ℝ)..a, 2 * m * φ v = 2 * m * I := intervalIntegral.integral_const_mul _ _
  rw [h2, h3] at h1
  have hm : 2 * m * I = 2 * (I ^ 2 / a) := by simp only [m]; field_simp
  have hm2 : a * m ^ 2 = I ^ 2 / a := by simp only [m]; field_simp
  rw [hm, hm2] at h1
  have : I ^ 2 / a ≤ ∫ v in (0 : ℝ)..a, φ v ^ 2 := by linarith
  rwa [div_le_iff₀ ha, mul_comm] at this

lemma flowT_zero (x : Fin n × Fin d → ℝ) : flowT j0 0 x = x := by
  funext p; simp [flowT]

lemma continuous_flowT_uncurry :
    Continuous fun q : (Fin n × Fin d → ℝ) × ℝ => flowT j0 q.2 q.1 := by
  refine continuous_pi fun p => ?_
  unfold flowT
  split_ifs
  · exact ((continuous_const.sub continuous_snd).mul ((continuous_apply p).comp continuous_fst)).add
      (continuous_snd.mul continuous_const)
  · exact (continuous_apply p).comp continuous_fst

lemma continuous_flowT (v : ℝ) : Continuous (flowT (n := n) j0 v) :=
  (continuous_flowT_uncurry j0).comp (continuous_id.prodMk continuous_const)

lemma continuous_gradSq {f : (Fin n × Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradSq f) :=
  continuous_finsetSum _ fun p _ =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2

lemma gradSq_nonneg (f : (Fin n × Fin d → ℝ) → ℝ) (x : Fin n × Fin d → ℝ) : 0 ≤ gradSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Pointwise path estimate** (L1384–L1386): for `x` in the cube and `0 ≤ a ≤ 1`,
`|f(T_a x) - f(x)|² ≤ a n ∫_0^a |∇f|²(T_v x) dv`. -/
lemma sq_flowT_sub_le (hn : 1 ≤ n) {f : (Fin n × Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {x : Fin n × Fin d → ℝ} (hx : ∀ p, x p ∈ Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a) :
    (f (flowT j0 a x) - f x) ^ 2 ≤ a * n * ∫ v in (0 : ℝ)..a, gradSq f (flowT j0 v x) := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  set φ : ℝ → ℝ := fun v => fderiv ℝ f (flowT j0 v x) (dirT j0 x)
  have hφc : Continuous φ :=
    ((hf.continuous_fderiv one_ne_zero).comp
      ((continuous_flowT_uncurry j0).comp (continuous_const.prodMk continuous_id))).clm_apply
      continuous_const
  have hgc : Continuous fun v => gradSq f (flowT j0 v x) :=
    (continuous_gradSq hf).comp ((continuous_flowT_uncurry j0).comp
      (continuous_const.prodMk continuous_id))
  have hFTC : ∫ v in (0 : ℝ)..a, φ v = f (flowT j0 a x) - f x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hasDerivAt_flowT j0 hdiff x v) (hφc.intervalIntegrable _ _), flowT_zero]
  rw [← hFTC]
  refine (sq_intervalIntegral_le hφc ha).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ha ((hφc.pow 2).intervalIntegrable _ _)
    ((hgc.const_mul _).intervalIntegrable _ _) fun v _ => ?_
  refine (fderiv_apply_sq_le f _ _).trans ?_
  rw [mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_dirT_sq_le j0 hn hx) (gradSq_nonneg f _)

lemma cubeSet_isCompact : IsCompact {x : Fin n × Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1} := by
  have : {x : Fin n × Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1} = univ.pi fun _ => Icc (0 : ℝ) 1 := by
    exact Set.ext fun x => ⟨fun h p _ => h p, fun h p => h p (mem_univ _)⟩
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc

lemma exists_bound_cube {φ : (Fin n × Fin d → ℝ) → ℝ} (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, (∀ p, x p ∈ Icc (0 : ℝ) 1) → |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := cubeSet_isCompact.exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩

lemma volume_chamberJ_ne_top : volume (chamberJ (n := n) j0) ≠ ⊤ := by
  rw [volume_chamberJ]; simp [Nat.factorial_ne_zero]

/-- Bounded measurable tests are integrable on the chamber. -/
lemma integrableOn_chamber_of_bound {φ : (Fin n × Fin d → ℝ) → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x ∈ chamberJ j0, |φ x| ≤ M) : IntegrableOn φ (chamberJ j0) :=
  Measure.integrableOn_of_bounded (M := M) (volume_chamberJ_ne_top j0) hφ.aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_chamberJ j0)).2 (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]; exact hM x hx))

/-- `φ · w` is integrable on the chamber for `φ` continuous and `|w| ≤ 1` measurable. -/
lemma integrableOn_chamber_of_continuous {φ : (Fin n × Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    {w : (Fin n × Fin d → ℝ) → ℝ} (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1) :
    IntegrableOn (fun x => φ x * w x) (chamberJ j0) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_cube hφ
  refine integrableOn_chamber_of_bound j0 (hφ.measurable.mul hw) (M := M) fun x hx => ?_
  rw [abs_mul]
  calc |φ x| * |w x| ≤ M * 1 := mul_le_mul (hM x hx.1) (hw1 x) (abs_nonneg _) hM0
    _ = M := mul_one M

/-- **Integrated path estimate** (L1384–L1386, Fubini): for `0 ≤ a ≤ 1` and a weight
`0 ≤ w ≤ 1`, `∫_{ch} |f∘T_a - f|² w ≤ a n ∫_0^a ∫_{ch} |∇f|²(T_v x) w(x) dx dv`. -/
theorem setIntegral_sq_flowT_sub_le (hn : 1 ≤ n) {f : (Fin n × Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {w : (Fin n × Fin d → ℝ) → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x in chamberJ j0, (f (flowT j0 a x) - f x) ^ 2 * w x ≤
      a * n * ∫ v in (0 : ℝ)..a, ∫ x in chamberJ j0, gradSq f (flowT j0 v x) * w x := by
  have hch := measurableSet_chamberJ (n := n) j0
  set μ := volume.restrict (chamberJ (n := n) j0)
  set ν := volume.restrict (Ioc (0 : ℝ) a)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_chamberJ_ne_top j0)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set F : (Fin n × Fin d → ℝ) × ℝ → ℝ := fun q => gradSq f (flowT j0 q.2 q.1) * w q.1
  have hgc : Continuous fun q : (Fin n × Fin d → ℝ) × ℝ => gradSq f (flowT j0 q.2 q.1) :=
    (continuous_gradSq hf).comp (continuous_flowT_uncurry j0)
  obtain ⟨M, hM0, hM⟩ := exists_bound_cube (continuous_gradSq hf)
  have hFm : Measurable F := hgc.measurable.mul (hw.comp measurable_fst)
  have hFi : Integrable F (μ.prod ν) := by
    rw [Measure.prod_restrict]
    refine Measure.integrableOn_of_bounded (M := M) ?_ hFm.aestronglyMeasurable ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (volume_chamberJ_ne_top j0) measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' (hch.prod measurableSet_Ioc)).2 (ae_of_all _ fun q hq => ?_)
      obtain ⟨hq1, hq2⟩ := hq
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _)]
      have h1 := hM _ (flowT_mem_Icc j0 hn hq2.1.le (hq2.2.trans ha1) hq1.1)
      calc |gradSq f (flowT j0 q.2 q.1)| * w q.1 ≤ M * 1 :=
            mul_le_mul h1 (hw1 _) (hw0 _) hM0
        _ = M := mul_one M
  have hint_left := hFi.integral_prod_left
  -- pointwise
  have hpt : ∀ x ∈ chamberJ j0, (f (flowT j0 a x) - f x) ^ 2 * w x ≤
      a * n * ∫ v, F (x, v) ∂ν := by
    intro x hx
    have h := sq_flowT_sub_le j0 hn hf hx.1 ha
    have e : ∫ v, F (x, v) ∂ν = (∫ v in (0 : ℝ)..a, gradSq f (flowT j0 v x)) * w x := by
      simp only [F, ν]
      rw [integral_mul_const, intervalIntegral.integral_of_le ha]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (hw0 x)
  calc ∫ x in chamberJ j0, (f (flowT j0 a x) - f x) ^ 2 * w x
      ≤ ∫ x, a * n * ∫ v, F (x, v) ∂ν ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hw0 x))
          (hint_left.const_mul _) ((ae_restrict_iff' hch).2 (ae_of_all _ hpt))
    _ = a * n * ∫ x, ∫ v, F (x, v) ∂ν ∂μ := integral_const_mul _ _
    _ = a * n * ∫ v, ∫ x, F (x, v) ∂μ ∂ν := by
        rw [integral_integral_swap (f := fun x v => F (x, v)) hFi]
    _ = a * n * ∫ v in (0 : ℝ)..a, ∫ x in chamberJ j0, gradSq f (flowT j0 v x) * w x := by
        rw [intervalIntegral.integral_of_le ha]

end RieszPoincare.Providers.SmoothCase.Micro

namespace RieszPoincare.Providers.SmoothCase.Micro

open MeasureTheory Set
open RieszPoincare.Providers.Chamber

variable {n d : ℕ} (j0 : Fin d)

/-- The integrated path estimate with a uniform bound on the transported energies:
if `∫_{ch} |∇f|²(T_v x) w(x) dx ≤ B` for `0 < v ≤ a`, then `∫_{ch} |f∘T_a - f|² w ≤ a n (a B)`. -/
theorem setIntegral_sq_flowT_sub_le_of_bound (hn : 1 ≤ n) {f : (Fin n × Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {w : (Fin n × Fin d → ℝ) → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {B : ℝ}
    (hB : ∀ v ∈ Ioc (0 : ℝ) a, ∫ x in chamberJ j0, gradSq f (flowT j0 v x) * w x ≤ B) :
    ∫ x in chamberJ j0, (f (flowT j0 a x) - f x) ^ 2 * w x ≤ a * n * (a * B) := by
  have hch := measurableSet_chamberJ (n := n) j0
  set μ := volume.restrict (chamberJ (n := n) j0)
  set ν := volume.restrict (Ioc (0 : ℝ) a)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (volume_chamberJ_ne_top j0)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set F : (Fin n × Fin d → ℝ) × ℝ → ℝ := fun q => gradSq f (flowT j0 q.2 q.1) * w q.1
  have hgc : Continuous fun q : (Fin n × Fin d → ℝ) × ℝ => gradSq f (flowT j0 q.2 q.1) :=
    (continuous_gradSq hf).comp (continuous_flowT_uncurry j0)
  obtain ⟨M, hM0, hM⟩ := exists_bound_cube (continuous_gradSq hf)
  have hFm : Measurable F := hgc.measurable.mul (hw.comp measurable_fst)
  have hFi : Integrable F (μ.prod ν) := by
    rw [Measure.prod_restrict]
    refine Measure.integrableOn_of_bounded (M := M) ?_ hFm.aestronglyMeasurable ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (volume_chamberJ_ne_top j0) measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' (hch.prod measurableSet_Ioc)).2 (ae_of_all _ fun q hq => ?_)
      obtain ⟨hq1, hq2⟩ := hq
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _)]
      have h1 := hM _ (flowT_mem_Icc j0 hn hq2.1.le (hq2.2.trans ha1) hq1.1)
      calc |gradSq f (flowT j0 q.2 q.1)| * w q.1 ≤ M * 1 :=
            mul_le_mul h1 (hw1 _) (hw0 _) hM0
        _ = M := mul_one M
  have hint_left := hFi.integral_prod_left
  have hint_right := hFi.integral_prod_right
  have hpt : ∀ x ∈ chamberJ j0, (f (flowT j0 a x) - f x) ^ 2 * w x ≤
      a * n * ∫ v, F (x, v) ∂ν := by
    intro x hx
    have h := sq_flowT_sub_le j0 hn hf hx.1 ha
    have e : ∫ v, F (x, v) ∂ν = (∫ v in (0 : ℝ)..a, gradSq f (flowT j0 v x)) * w x := by
      simp only [F, ν]
      rw [integral_mul_const, intervalIntegral.integral_of_le ha]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (hw0 x)
  have hνB : ∫ v, ∫ x, F (x, v) ∂μ ∂ν ≤ ∫ _v, B ∂ν :=
    integral_mono_ae hint_right (integrable_const B)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun v hv => hB v hv))
  have hνa : ∫ _v, B ∂ν = a * B := by
    simp only [ν, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      Real.volume_real_Ioc, sub_zero, max_eq_left ha]
  calc ∫ x in chamberJ j0, (f (flowT j0 a x) - f x) ^ 2 * w x
      ≤ ∫ x, a * n * ∫ v, F (x, v) ∂ν ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hw0 x))
          (hint_left.const_mul _) ((ae_restrict_iff' hch).2 (ae_of_all _ hpt))
    _ = a * n * ∫ x, ∫ v, F (x, v) ∂ν ∂μ := integral_const_mul _ _
    _ = a * n * ∫ v, ∫ x, F (x, v) ∂μ ∂ν := by
        rw [integral_integral_swap (f := fun x v => F (x, v)) hFi]
    _ ≤ a * n * (a * B) := by
        rw [← hνa]
        exact mul_le_mul_of_nonneg_left hνB (by positivity)

end RieszPoincare.Providers.SmoothCase.Micro
