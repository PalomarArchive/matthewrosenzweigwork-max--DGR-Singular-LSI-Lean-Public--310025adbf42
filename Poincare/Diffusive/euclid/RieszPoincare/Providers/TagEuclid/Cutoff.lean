import Tablet.Preamble

/-!
# Spatial cutoffs: Poincaré on the smooth compactly supported core extends to bounded tests

`pr:tag#euclid-core-admissibility`: a smooth test with bounded value and bounded gradient
(e.g. `h(x_1)`, not compactly supported in `R^{dN}`) satisfies the Poincaré inequality of the
core, via cutoffs `χ_n(x) = φ(x/(n+1))` and dominated convergence.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.TagEuclid

theorem norm_gradient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spatial cutoff `χ_n(x) = φ(x/(n+1))`. -/
noncomputable def cutoff (φ : ContDiffBump (0 : E)) (n : ℕ) (x : E) : ℝ :=
  φ (((n : ℝ) + 1)⁻¹ • x)

theorem cutoff_contDiff (φ : ContDiffBump (0 : E)) (n : ℕ) : ContDiff ℝ ∞ (cutoff φ n) :=
  φ.contDiff.comp (contDiff_id.const_smul _)

theorem cutoff_hasCompactSupport (φ : ContDiffBump (0 : E)) (n : ℕ) :
    HasCompactSupport (cutoff φ n) :=
  φ.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

theorem cutoff_eventually_one (φ : ContDiffBump (0 : E)) (x : E) :
    ∀ᶠ n in atTop, cutoff φ n =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨n0, hn0⟩ := exists_nat_gt (‖x‖ / φ.rIn)
  refine eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩
  have hr := φ.rIn_pos
  have hlt : ‖x‖ < ((n : ℝ) + 1) * φ.rIn := by
    have h1 : ‖x‖ < n0 * φ.rIn := (div_lt_iff₀ hr).mp hn0
    have h2 : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hmem : Metric.ball (0 : E) (((n : ℝ) + 1) * φ.rIn) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa using hlt)
  filter_upwards [hmem] with y hy
  unfold cutoff
  apply φ.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  rw [Metric.mem_ball, dist_zero_right] at hy
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hy.le

theorem fderiv_cutoff_le (φ : ContDiffBump (0 : E)) :
    ∃ D, 0 ≤ D ∧ ∀ n x, ‖fderiv ℝ (cutoff φ n) x‖ ≤ D := by
  obtain ⟨D, hD⟩ := (φ.contDiff (n := ⊤).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨D, hD0, fun n x => ?_⟩
  set c : ℝ := ((n : ℝ) + 1)⁻¹
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hfd : fderiv ℝ (cutoff φ n) x =
      (fderiv ℝ φ (c • x)).comp (c • ContinuousLinearMap.id ℝ E) := by
    have h1 : HasFDerivAt (fun x : E => c • x) (c • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul c
    exact ((φ.contDiff (n := ⊤).differentiable (by simp) _).hasFDerivAt.comp x h1).fderiv
  rw [hfd]
  calc ‖(fderiv ℝ φ (c • x)).comp (c • ContinuousLinearMap.id ℝ E)‖
      ≤ ‖fderiv ℝ φ (c • x)‖ * ‖c • ContinuousLinearMap.id ℝ E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ D * 1 := by
        refine mul_le_mul (hD _) ?_ (norm_nonneg _) hD0
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        calc c * ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 * 1 :=
              mul_le_mul hc1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = D := mul_one D

variable [MeasurableSpace E] [BorelSpace E]

/-- Poincaré on the smooth compactly supported core extends to smooth tests with bounded value
and bounded derivative (`pr:tag#euclid-core-admissibility`). -/
theorem poincare_of_bounded (P : Measure E) [IsProbabilityMeasure P] (C : ℝ)
    (hP : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      variance f P ≤ C * ∫ x, ‖gradient f x‖ ^ 2 ∂P)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) (M' : ℝ)
    (hM' : ∀ x, ‖fderiv ℝ f x‖ ≤ M') :
    variance f P ≤ C * ∫ x, ‖gradient f x‖ ^ 2 ∂P := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD0, hD⟩ := fderiv_cutoff_le φ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set F : ℕ → E → ℝ := fun n => f * cutoff φ n with hFdef
  have hFs : ∀ n, ContDiff ℝ ∞ (F n) := fun n => hf.mul (cutoff_contDiff φ n)
  have hFc : ∀ n, HasCompactSupport (F n) := fun n => (cutoff_hasCompactSupport φ n).mul_left
  have hχ0 : ∀ n x, 0 ≤ cutoff φ n x := fun n x => φ.nonneg
  have hχ1 : ∀ n x, cutoff φ n x ≤ 1 := fun n x => φ.le_one
  have hFb : ∀ n x, |F n x| ≤ M := by
    intro n x
    simp only [hFdef, Pi.mul_apply, abs_mul, abs_of_nonneg (hχ0 n x)]
    calc |f x| * cutoff φ n x ≤ M * 1 :=
          mul_le_mul (hM x) (hχ1 n x) (hχ0 n x) hM0
      _ = M := mul_one M
  have hev : ∀ x, ∀ᶠ n in atTop, F n =ᶠ[𝓝 x] f := by
    intro x
    filter_upwards [cutoff_eventually_one φ x] with n hn
    filter_upwards [hn] with y hy
    simp [hFdef, hy]
  have hFd : ∀ n x, ‖fderiv ℝ (F n) x‖ ≤ M * D + M' := by
    intro n x
    have hdf : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
    have hdχ : DifferentiableAt ℝ (cutoff φ n) x :=
      (cutoff_contDiff φ n).differentiable (by simp) x
    rw [hFdef, fderiv_mul hdf hdχ]
    calc ‖f x • fderiv ℝ (cutoff φ n) x + cutoff φ n x • fderiv ℝ f x‖
        ≤ ‖f x • fderiv ℝ (cutoff φ n) x‖ + ‖cutoff φ n x • fderiv ℝ f x‖ := norm_add_le _ _
      _ = |f x| * ‖fderiv ℝ (cutoff φ n) x‖ + |cutoff φ n x| * ‖fderiv ℝ f x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ M * D + 1 * M' := by
          rw [abs_of_nonneg (hχ0 n x)]
          gcongr
          · exact hM x
          · exact hD n x
          · exact hχ1 n x
          · exact hM' x
      _ = M * D + M' := by ring
  have hmem : ∀ n, MemLp (F n) 2 P := fun n =>
    MemLp.of_bound (hFs n).continuous.aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb n x)
  have hmemf : MemLp f 2 P :=
    MemLp.of_bound hf.continuous.aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hlim1 : Tendsto (fun n => ∫ x, F n x ∂P) atTop (𝓝 (∫ x, f x ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hFs n).continuous.aestronglyMeasurable) (integrable_const M)
      (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb n x)
      (ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((hev x).mono fun n hn => hn.eq_of_nhds.symm))
  have hlim2 : Tendsto (fun n => ∫ x, (F n ^ 2) x ∂P) atTop (𝓝 (∫ x, (f ^ 2) x ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M ^ 2)
      (fun n => ((hFs n).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Pi.pow_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hFb n x) 2)
      (ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((hev x).mono fun n hn => by simp [hn.eq_of_nhds]))
  have hVar : Tendsto (fun n => variance (F n) P) atTop (𝓝 (variance f P)) := by
    simp_rw [variance_eq_sub (hmem _), variance_eq_sub hmemf]
    exact hlim2.sub (hlim1.pow 2)
  have hE : Tendsto (fun n => ∫ x, ‖gradient (F n) x‖ ^ 2 ∂P) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2 ∂P)) := by
    simp_rw [norm_gradient_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (M * D + M') ^ 2)
      (fun n => (((hFs n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((hev x).mono fun n hn => by simp [hn.fderiv_eq]))
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hFd n x) 2
  exact le_of_tendsto_of_tendsto' hVar (hE.const_mul C) fun n => hP (F n) (hFs n) (hFc n)

end RieszPoincare.Providers.TagEuclid
