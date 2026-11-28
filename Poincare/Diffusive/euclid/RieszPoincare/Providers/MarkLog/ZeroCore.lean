import RieszPoincare.Providers.MarkLog.Harnack
import RieszPoincare.Providers.MarkLog.PosCore

set_option autoImplicit false

/-!
# The marked log-density equation at `β = 0` (sub-lane 4b, second half)

Source: §4.6 L3542–L3557 at `β = 0` (no `L²` input).  The marked equation with `β = 0` says
`∇μ = Gμ` weakly with `G = F_b − ∇V`, bounded on balls; `Harnack.lean` gives `μ ≪ dx` and a
positive lower bound for `ρ = dμ/dx` on every ball.  Then (`weakLog_of_lower`) `log ρ ∈ L¹_loc`
with weak gradient `G`: the audited chain rule `EuclidPosCore.weak_log_add` for `log(ρ + ε)` and
dominated convergence as `ε → 0` (domination by `|log c_R| + 2ρ` on the support ball).  This
replaces the weighted reduction to `logDensityStep` suggested by the brief (route deviation:
the lower bound makes the weight unnecessary).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.MarkLog

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidPosCore
  RieszPoincare.EuclidStationary RieszPoincare.Providers.PLimLog

variable {d : ℕ}

/-- A product `ψ h` is integrable when `ψ` is integrable and vanishes off a ball on which `h`
is bounded. -/
lemma integrable_mul_of_bdd_on_ball {μ : Measure (OneParticle d)} {ψ h : OneParticle d → ℝ}
    (hψi : Integrable ψ μ) (hhm : AEStronglyMeasurable h μ) {R M : ℝ}
    (hR : ∀ x, x ∉ ball (0 : OneParticle d) R → ψ x = 0)
    (hM : ∀ x, x ∈ ball (0 : OneParticle d) R → |h x| ≤ M) :
    Integrable (fun x => ψ x * h x) μ := by
  refine (hψi.norm.mul_const |M|).mono' (hψi.aestronglyMeasurable.mul hhm)
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ ball (0 : OneParticle d) R
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_abs_self _)) (abs_nonneg _)
  · rw [hR x hx]; simp

lemma abs_log_le_of_le {a c : ℝ} (hc : 0 < c) (ha : c ≤ a) : |Real.log a| ≤ |Real.log c| + a := by
  have ha0 : 0 < a := hc.trans_le ha
  rcases le_or_gt 0 (Real.log a) with h | h
  · rw [abs_of_nonneg h]
    have := Real.log_le_sub_one_of_pos ha0
    have := abs_nonneg (Real.log c)
    linarith
  · rw [abs_of_neg h]
    have h1 := Real.log_le_log hc ha
    have h2 := neg_abs_le (Real.log c)
    linarith

/-- **Weak gradient of `log ρ` from a local positive lower bound** (`β = 0`). -/
theorem weakLog_of_lower {ρ : OneParticle d → ℝ} {G : OneParticle d → OneParticle d}
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    (hGm : AEStronglyMeasurable G volume)
    (hGK : ∀ R : ℝ, ∃ K : ℝ, ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K)
    (hlow : ∀ R : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, x ∈ ball (0 : OneParticle d) R → c ≤ ρ x)
    (hweak : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * ρ x = -∫ x, ψ x * (ρ x * ⟪G x, w⟫)) :
    (∀ᵐ x ∂volume, 0 < ρ x) ∧ LocallyIntegrable (fun x => Real.log (ρ x)) volume ∧
      ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
        ∫ x, fderiv ℝ ψ x w * Real.log (ρ x) = -∫ x, ψ x * ⟪G x, w⟫ := by
  choose c hc0 hc using hlow
  -- positivity
  have hpos : ∀ᵐ x ∂volume, 0 < ρ x := by
    have hall : ∀ᵐ x ∂(volume : Measure (OneParticle d)), ∀ k : ℕ,
        x ∈ ball (0 : OneParticle d) ((k : ℝ) + 1) → c ((k : ℝ) + 1) ≤ ρ x :=
      ae_all_iff.2 fun k => hc ((k : ℝ) + 1)
    filter_upwards [hall] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact (hc0 _).trans_le (hx k (by rw [mem_ball_zero_iff]; linarith))
  -- local integrability of `log ρ`
  have hlogm : Measurable fun x => Real.log (ρ x) := hρm.log
  have hball_int : ∀ R : ℝ, IntegrableOn (fun x => |Real.log (c R)| + 2 * ρ x)
      (ball (0 : OneParticle d) R) := fun R =>
    (integrableOn_const measure_ball_lt_top.ne).add (hρi.integrableOn.const_mul 2)
  have hlogI : LocallyIntegrable (fun x => Real.log (ρ x)) volume := by
    refine locallyIntegrable_of_ball fun R => ?_
    refine (hball_int R).mono' hlogm.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hc R] with x hx hxB
    rw [Real.norm_eq_abs]
    have := abs_log_le_of_le (hc0 R) (hx hxB)
    linarith [hρ0 x]
  refine ⟨hpos, hlogI, fun ψ hψ hψs w => ?_⟩
  -- the support ball and the bounds
  obtain ⟨R₁, -, hR₁⟩ := exists_ball_of_hasCompactSupport hψs
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  obtain ⟨R₂, -, hR₂⟩ := exists_ball_of_hasCompactSupport hdψs
  obtain ⟨Md, hMd⟩ := hdψc.bounded_above_of_compact_support hdψs
  obtain ⟨K, hK0, hK⟩ := exists_bound_nonneg hGK R₁
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψs
  have hGw : AEStronglyMeasurable (fun x => ⟪G x, w⟫) volume :=
    hGm.inner aestronglyMeasurable_const
  have hGwb : ∀ x, x ∈ ball (0 : OneParticle d) R₁ → |⟪G x, w⟫| ≤ K * ‖w‖ := fun x hx =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (hK x (by rw [mem_ball_zero_iff] at hx; exact hx.le)) (norm_nonneg _))
  -- the chain rule for `log(ρ + ε)`
  set k : OneParticle d → ℝ := fun x => ρ x * ⟪G x, w⟫ with hk
  have hkm : AEStronglyMeasurable k volume := hρm.aestronglyMeasurable.mul hGw
  have hkI : LocallyIntegrable k volume := by
    refine locallyIntegrable_of_ball fun R => ?_
    obtain ⟨K', -, hK'⟩ := exists_bound_nonneg hGK R
    refine (hρi.integrableOn (s := ball (0 : OneParticle d) R)).mul_bdd hGw.restrict
      (c := K' * ‖w‖) ?_
    rw [ae_restrict_iff' measurableSet_ball]
    refine ae_of_all _ fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (hK' x (by rw [mem_ball_zero_iff] at hx; exact hx.le)) (norm_nonneg _))
  have hweak' : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x w * ρ x = -∫ x, φ x * k x := fun φ hφ hφs => hweak φ hφ hφs w
  set ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hε
  have hε0 : ∀ j, 0 < ε j := fun j => by simp only [ε]; positivity
  have hε1 : ∀ j, ε j ≤ 1 := fun j => by
    simp only [ε]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchain : ∀ j, ∫ x, fderiv ℝ ψ x w * Real.log (ρ x + ε j) =
      -∫ x, ψ x * (k x / (ρ x + ε j)) := fun j =>
    weak_log_add hρm hρ0 hρi hkm hkI w hweak' (hε0 j) (hε1 j) ψ hψ hψs
  have hρt : ∀ x, Tendsto (fun j => ρ x + ε j) atTop (𝓝 (ρ x)) := fun x => by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => ρ x) atTop (𝓝 (ρ x))).add hεt
    rwa [add_zero] at this
  -- left side: dominated convergence
  set R := max R₁ R₂ with hR
  have hRψ : ∀ x, x ∉ ball (0 : OneParticle d) R → fderiv ℝ ψ x w = 0 := fun x hx =>
    hR₂ x fun h => hx (ball_subset_ball (le_max_right _ _) h)
  have hM0 : 0 ≤ Md := (norm_nonneg _).trans (hMd 0)
  have hL : Tendsto (fun j => ∫ x, fderiv ℝ ψ x w * Real.log (ρ x + ε j)) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x w * Real.log (ρ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => Md * (ball (0 : OneParticle d) R).indicator
        (fun x => |Real.log (c R)| + 2 * ρ x) x)
      (fun j => hdψc.aestronglyMeasurable.mul (hρm.add_const _).log.aestronglyMeasurable)
      (((integrable_indicator_iff measurableSet_ball).2 (hball_int R)).const_mul Md)
      (fun j => ?_) ?_
    · filter_upwards [hc R] with x hx
      by_cases hxB : x ∈ ball (0 : OneParticle d) R
      · rw [indicator_of_mem hxB, norm_mul, Real.norm_eq_abs (Real.log _)]
        have hcx := hx hxB
        have hρx : 0 < ρ x := (hc0 R).trans_le hcx
        have h1 := abs_log_add_le' hρx (hε0 j) (hε1 j)
        have h2 := abs_log_le_of_le (hc0 R) hcx
        exact mul_le_mul (hMd x) (by linarith) (abs_nonneg _) hM0
      · rw [hRψ x hxB, zero_mul, norm_zero, indicator_of_notMem hxB, mul_zero]
    · filter_upwards [hpos] with x hx
      exact ((Real.continuousAt_log hx.ne').tendsto.comp (hρt x)).const_mul _
  -- right side: dominated convergence
  have hRt : Tendsto (fun j => ∫ x, ψ x * (k x / (ρ x + ε j))) atTop
      (𝓝 (∫ x, ψ x * ⟪G x, w⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ψ x‖ * (K * ‖w‖))
      (fun j => hψi.aestronglyMeasurable.mul (hkm.aemeasurable.div
        (hρm.add_const _).aemeasurable).aestronglyMeasurable)
      (hψi.norm.mul_const _) (fun j => ae_of_all _ fun x => ?_) ?_
    · by_cases hx : x ∈ ball (0 : OneParticle d) R₁
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hpos' : 0 < ρ x + ε j := by linarith [hρ0 x, hε0 j]
        rw [Real.norm_eq_abs, hk, abs_div, abs_of_pos hpos', div_le_iff₀ hpos', abs_mul,
          abs_of_nonneg (hρ0 x)]
        have := hGwb x hx
        have h0 : 0 ≤ K * ‖w‖ := mul_nonneg hK0 (norm_nonneg _)
        nlinarith [hε0 j, abs_nonneg ⟪G x, w⟫, hρ0 x]
      · rw [hR₁ x hx]; simp
    · filter_upwards [hpos] with x hx
      have h := ((tendsto_const_nhds (x := k x)).div (hρt x) hx.ne').const_mul (ψ x)
      have he : ψ x * (k x / ρ x) = ψ x * ⟪G x, w⟫ := by
        rw [hk]; simp only; rw [mul_div_cancel_left₀ _ hx.ne']
      rwa [he] at h
  exact tendsto_nhds_unique hL (hRt.neg.congr fun j => (hchain j).symm)

/-- **Marked log density at `β = 0`** (finite `μ ≠ 0`): absolute continuity, positivity, and
`log ρ + V ∈ L¹_loc` with weak gradient the mark. -/
theorem markedLogZero {s b L : ℝ} {V : OneParticle d → ℝ} (hW : WeakWell V)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {Fm : OneParticle d → OneParticle d} (hFmm : Measurable Fm) (hFmL : ∀ x, ‖Fm x‖ ≤ L)
    (hFO : ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderEq s b 0 V Fm v μ) :
    μ ≪ volume ∧ (∀ᵐ x ∂volume, 0 < dens μ x) ∧
    LocallyIntegrable (fun x => Real.log (dens μ x) + V x) volume ∧
    ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * (Real.log (dens μ x) + V x) = -∫ x, ψ x * ⟪Fm x, w⟫ := by
  obtain ⟨hVc, hVK, hVW⟩ := hW
  have hgradm : Measurable (gradient V) :=
    (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ V)
  set G : OneParticle d → OneParticle d := fun x => Fm x - gradient V x with hGdef
  have hGm : Measurable G := hFmm.sub hgradm
  have hGinner : ∀ x w, ⟪G x, w⟫ = ⟪Fm x, w⟫ - fderiv ℝ V x w := fun x w => by
    simp only [G, inner_sub_left, fderiv_apply_eq_inner_gradient V x w]
  have hGK : ∀ R : ℝ, ∃ K : ℝ, ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K := by
    intro R
    obtain ⟨K, hK⟩ := hVK R
    refine ⟨L + K, fun y hy => ?_⟩
    calc ‖G y‖ ≤ ‖Fm y‖ + ‖gradient V y‖ := norm_sub_le _ _
      _ ≤ L + K := by
          rw [← norm_fderiv_eq_norm_gradient]
          exact add_le_add (hFmL y) (hK y hy)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hFmL 0)
  -- bounds for `ψ ∂_w V` and `ψ ⟪Fm, w⟫` on a test function's ball
  have hDVb : ∀ (R : ℝ) (w : OneParticle d), ∃ M : ℝ, ∀ x, x ∈ ball (0 : OneParticle d) R →
      |fderiv ℝ V x w| ≤ M := by
    intro R w
    obtain ⟨K, hK⟩ := hVK R
    refine ⟨K * ‖w‖, fun x hx => ?_⟩
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    rw [mem_ball_zero_iff] at hx
    exact hK x hx.le
  have hFmb : ∀ (w x : OneParticle d), |⟪Fm x, w⟫| ≤ L * ‖w‖ := fun w x =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hFmL x) (norm_nonneg _))
  have hDVm : ∀ w : OneParticle d, Measurable fun x => fderiv ℝ V x w :=
    fun w => measurable_fderiv_apply_const ℝ V w
  have hFmw : ∀ w : OneParticle d, Measurable fun x => ⟪Fm x, w⟫ :=
    fun w => hFmm.inner measurable_const
  have hints : ∀ (ν : Measure (OneParticle d)) (ψ : OneParticle d → ℝ), Integrable ψ ν →
      HasCompactSupport ψ → ∀ w : OneParticle d,
      Integrable (fun x => ψ x * fderiv ℝ V x w) ν ∧ Integrable (fun x => ψ x * ⟪Fm x, w⟫) ν := by
    intro ν ψ hψi hψs w
    obtain ⟨R, -, hR⟩ := exists_ball_of_hasCompactSupport hψs
    obtain ⟨M, hM⟩ := hDVb R w
    exact ⟨integrable_mul_of_bdd_on_ball hψi (hDVm w).aestronglyMeasurable hR hM,
      integrable_mul_of_bdd_on_ball hψi (hFmw w).aestronglyMeasurable hR
        fun x _ => hFmb w x⟩
  -- the weak equation for the measure
  have hWμ : WeakEqMeasure μ G := by
    intro ψ hψ hψs w
    obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψs
    have hψiμ : Integrable ψ μ := integrable_of_bdd hψ.continuous.aestronglyMeasurable hMψ
    obtain ⟨i1, i2⟩ := hints μ ψ hψiμ hψs w
    have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨Md, hMd⟩ := hdψc.bounded_above_of_compact_support
      ((hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp))
    have i0 : Integrable (fun x => fderiv ℝ ψ x w) μ :=
      integrable_of_bdd hdψc.aestronglyMeasurable hMd
    have hFOv := hFO _ (contDiff_smul_const hψ w) (hasCompactSupport_smul_const hψs w)
    unfold MarkedFirstOrderEq at hFOv
    rw [zero_div, zero_mul] at hFOv
    simp_rw [marked_integrand_smul hψ V Fm w] at hFOv
    have i01 : Integrable (fun x => fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w) μ := i0.sub i1
    rw [integral_add i01 i2, integral_sub i0 i1] at hFOv
    have e : ∫ x, ψ x * ⟪G x, w⟫ ∂μ = (∫ x, ψ x * ⟪Fm x, w⟫ ∂μ) - ∫ x, ψ x * fderiv ℝ V x w ∂μ := by
      rw [← integral_sub i2 i1]; congr 1; ext x; rw [hGinner]; ring
    rw [e]
    linarith
  have hac : μ ≪ volume := absCont_of_weakEq hWμ hGK
  set ρ : OneParticle d → ℝ := dens μ with hρdef
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hρi : Integrable ρ := Measure.integrable_toReal_rnDeriv
  have hweakρ : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * ρ x = -∫ x, ψ x * (ρ x * ⟪G x, w⟫) := by
    intro ψ hψ hψs w
    have h := hWμ ψ hψ hψs w
    have e1 : ∫ x, fderiv ℝ ψ x w * ρ x = ∫ x, fderiv ℝ ψ x w ∂μ := by
      rw [← integral_toReal_rnDeriv_mul hac]; congr 1; ext x; simp only [ρ, dens]; ring
    have e2 : ∫ x, ψ x * (ρ x * ⟪G x, w⟫) = ∫ x, ψ x * ⟪G x, w⟫ ∂μ := by
      rw [← integral_toReal_rnDeriv_mul hac]; congr 1; ext x; simp only [ρ, dens]; ring
    rw [e1, e2, h]
  obtain ⟨hpos, hlogI, hlogW⟩ := weakLog_of_lower hρm hρ0 hρi hGm.aestronglyMeasurable hGK
    (fun R => dens_lower_of_weakEq hμ hac hWμ hGK R) hweakρ
  refine ⟨hac, hpos, hlogI.add hVc.locallyIntegrable, fun ψ hψ hψs w => ?_⟩
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  have iL : Integrable fun x => fderiv ℝ ψ x w * Real.log (ρ x) :=
    hlogI.integrable_smul_left_of_hasCompactSupport hdψc hdψs
  have iV : Integrable fun x => fderiv ℝ ψ x w * V x :=
    hVc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hdψc hdψs
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψs
  obtain ⟨j1, j2⟩ := hints volume ψ hψi hψs w
  have e1 : ∫ x, fderiv ℝ ψ x w * (Real.log (ρ x) + V x) =
      (∫ x, fderiv ℝ ψ x w * Real.log (ρ x)) + ∫ x, fderiv ℝ ψ x w * V x := by
    rw [← integral_add iL iV]; congr 1; ext x; ring
  have e2 : ∫ x, ψ x * ⟪G x, w⟫ = (∫ x, ψ x * ⟪Fm x, w⟫) - ∫ x, ψ x * fderiv ℝ V x w := by
    rw [← integral_sub j2 j1]; congr 1; ext x; rw [hGinner]; ring
  rw [e1, hlogW ψ hψ hψs w, hVW ψ hψ hψs w, e2]
  ring

end RieszPoincare.Providers.MarkLog
