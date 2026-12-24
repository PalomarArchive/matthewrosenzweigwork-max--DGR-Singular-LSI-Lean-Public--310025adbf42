module

public import RieszPoincare.Providers.TorusCrs.LocalExpansion

@[expose] public section

/-!
# Internal replacement for `ext:crs#periodic-riesz-local-expansion` (manuscript L66–L71)

Public results, all for the frozen kernel `RieszKernel d s a 0` composed with the frozen
projection `RieszPoincareDraft.torusProj d`, under `2 ≤ d`, `0 < s < d`, `0 < a`:

* `periodicRiesz_localExpansion` (C² remainder, as requested) and
  `periodicRiesz_localExpansion_smooth` (C^∞ remainder);
* `periodicRiesz_localExpansion_explicit` (`c` pinned to `a Γ(s/2)/(2^{d-s} π^{d/2} Γ((d-s)/2))`);
* `periodicRiesz_smooth_offLattice` (K0);
* `periodicRiesz_localBounds` (K1, K2, K3 with one common `c > 0`).
-/

open MeasureTheory Set Function Filter
open scoped ContDiff Topology

namespace RieszPoincare.Providers.TorusCrs

/-- Explicit-constant form of the local expansion, with a `C^∞` remainder on `ball 0 (1/2)`. -/
theorem periodicRiesz_localExpansion_explicit (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ R : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ R (Metric.ball 0 (1 / 2)) ∧
      ∀ y : EuclideanSpace ℝ (Fin d), 0 < ‖y‖ → ‖y‖ < 1 / 2 →
        RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y) =
          a * Real.Gamma (s / 2) /
              (2 ^ ((d : ℝ) - s) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2)) *
            ‖y‖ ^ (-s) + R y := by
  refine ⟨localRemainder d s a,
    (localRemainder_smooth d s a hs hsd).mono (Metric.ball_subset_ball (by norm_num)), ?_⟩
  intro y hy0 hy
  rw [← localCoeff_eq, torusProj_eq_torusLift]
  exact kernel_local_decomposition d s a hs hsd y hy0 (by linarith)

/-- Local expansion with a `C^∞` remainder. -/
theorem periodicRiesz_localExpansion_smooth (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ c > 0, ∃ R : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ R (Metric.ball 0 (1 / 2)) ∧
      ∀ y : EuclideanSpace ℝ (Fin d), 0 < ‖y‖ → ‖y‖ < 1 / 2 →
        RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y) = c * ‖y‖ ^ (-s) + R y := by
  obtain ⟨R, hR, hEq⟩ := periodicRiesz_localExpansion_explicit d hd s a hs hsd ha
  refine ⟨_, ?_, R, hR, hEq⟩
  rw [← localCoeff_eq]
  exact localCoeff_pos d s a hs hsd ha

/-- **Deliverable (A).** Local expansion of the periodic Riesz kernel at the origin. -/
theorem periodicRiesz_localExpansion (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ c > 0, ∃ R : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 2 R (Metric.ball 0 (1 / 2)) ∧
      ∀ y : EuclideanSpace ℝ (Fin d), 0 < ‖y‖ → ‖y‖ < 1 / 2 →
        RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y) = c * ‖y‖ ^ (-s) + R y := by
  obtain ⟨c, hc, R, hR, hEq⟩ := periodicRiesz_localExpansion_smooth d hd s a hs hsd ha
  exact ⟨c, hc, R, hR.of_le (nat_le_inf 2), hEq⟩

/-- **Deliverable (B), K0.** Smoothness off the lattice. -/
theorem periodicRiesz_smooth_offLattice (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) =>
        RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y))
      {y | ∀ n : Fin d → ℤ, y ≠ WithLp.toLp 2 (fun j => (n j : ℝ))} := by
  apply (RieszZeroCutoffSmooth d s a hsd).mono
  intro y hy h
  change TorusLift d y = 0 at h
  apply hy (fun j => Classical.choose ((AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp
    (congrFun h j)))
  ext j
  have hj := Classical.choose_spec ((AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (congrFun h j))
  simpa using hj.symm

theorem hasFDerivAt_norm_rpow_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (y : E) (hy : y ≠ 0) :
    HasFDerivAt (fun z : E => ‖z‖ ^ (-s)) ((-s * ‖y‖ ^ (-s - 2)) • innerSL ℝ y) y := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq : ‖y‖ ^ 2 ≠ 0 := by positivity
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).rpow_const (p := -s / 2) (Or.inl hsq)
  have hfun : (fun z : E => ‖z‖ ^ (-s)) = fun z => (‖z‖ ^ 2) ^ (-s / 2) := by
    funext z
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hval : (‖y‖ ^ 2) ^ (-s / 2 - 1) = ‖y‖ ^ (-s - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [hfun]
  convert h using 1
  rw [hval]
  ext v
  simp [smul_eq_mul]
  ring

theorem localRemainder_bounds (d : ℕ) (s a : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ‖localRemainder d s a y‖ ≤ C ∧ ‖fderiv ℝ (localRemainder d s a) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (localRemainder d s a) y‖ ≤ C := by
  have hR := localRemainder_smooth d s a hs hsd
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    isCompact_closedBall _ _
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆
      Metric.ball 0 (3 / 4) := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hR.continuousOn.mono hsub)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn
    ((hR.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hsub)
  have h2 : ContinuousOn (iteratedFDeriv ℝ 2 (localRemainder d s a)) (Metric.ball 0 (3 / 4)) :=
    (hR.continuousOn_iteratedFDerivWithin (m := 2) (nat_le_inf 2)
      Metric.isOpen_ball.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen 2 Metric.isOpen_ball).symm
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (h2.mono hsub)
  refine ⟨max (max C0 C1) (max C2 0), by positivity, fun y hy => ⟨?_, ?_, ?_⟩⟩
  · exact (hC0 y hy).trans (by simp)
  · exact (hC1 y hy).trans (by simp)
  · exact (hC2 y hy).trans (by simp)

theorem kernel_eventuallyEq (d : ℕ) (s a : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ))
    (y : EuclideanSpace ℝ (Fin d)) (hy0 : 0 < ‖y‖) (hy : ‖y‖ < 3 / 4) :
    (fun z => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d z)) =ᶠ[𝓝 y]
      (fun z => localCoeff d s a * ‖z‖ ^ (-s) + localRemainder d s a z) := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | 0 < ‖z‖ ∧ ‖z‖ < 3 / 4} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hy0, hy⟩] with z hz
  exact kernel_local_decomposition d s a hs hsd z hz.1 hz.2

/-- **Deliverable (C).** K1, K2, K3 with one common constant `c > 0`
(in fact `c = a Γ(s/2)/(2^{d-s} π^{d/2} Γ((d-s)/2))`, see `periodicRiesz_localBounds_explicit`). -/
theorem periodicRiesz_localBounds_explicit (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin d), 0 < ‖y‖ → ‖y‖ < 1 / 2 →
      |RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y) -
          localCoeff d s a * ‖y‖ ^ (-s)| ≤ C ∧
      ‖fderiv ℝ (fun z => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d z)) y +
          (localCoeff d s a * s * ‖y‖ ^ (-s - 2)) • innerSL ℝ y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (fun z => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d z) -
          localCoeff d s a * ‖z‖ ^ (-s)) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := localRemainder_bounds d s a hs hsd
  refine ⟨C, hC, fun y hy0 hy => ?_⟩
  have hyc : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    simpa using hy.le
  obtain ⟨b0, b1, b2⟩ := hb y hyc
  have hy34 : ‖y‖ < 3 / 4 := by linarith
  have hev := kernel_eventuallyEq d s a hs hsd y hy0 hy34
  have hRd : DifferentiableAt ℝ (localRemainder d s a) y :=
    ((localRemainder_smooth d s a hs hsd).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa using hy34))).differentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [torusProj_eq_torusLift, kernel_local_decomposition d s a hs hsd y hy0 hy34]
    simpa [Real.norm_eq_abs] using b0
  · have hF : HasFDerivAt (fun z => localCoeff d s a * ‖z‖ ^ (-s) + localRemainder d s a z)
        (localCoeff d s a • ((-s * ‖y‖ ^ (-s - 2)) • innerSL ℝ y) +
          fderiv ℝ (localRemainder d s a) y) y :=
      ((hasFDerivAt_norm_rpow_neg s y (norm_pos_iff.mp hy0)).const_mul _).add hRd.hasFDerivAt
    rw [hev.fderiv_eq, hF.fderiv]
    have : localCoeff d s a • ((-s * ‖y‖ ^ (-s - 2)) • innerSL ℝ y) +
        fderiv ℝ (localRemainder d s a) y + (localCoeff d s a * s * ‖y‖ ^ (-s - 2)) • innerSL ℝ y =
        fderiv ℝ (localRemainder d s a) y := by
      rw [smul_smul]
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
      ring
    rw [this]
    exact b1
  · have hev2 : (fun z => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d z) -
        localCoeff d s a * ‖z‖ ^ (-s)) =ᶠ[𝓝 y] localRemainder d s a := by
      filter_upwards [hev] with z hz
      rw [hz]; ring
    rw [(hev2.iteratedFDeriv ℝ 2).eq_of_nhds]
    exact b2

/-- **Deliverable (C)**, existential-constant form. -/
theorem periodicRiesz_localBounds (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin d), 0 < ‖y‖ → ‖y‖ < 1 / 2 →
      |RieszKernel d s a 0 (RieszPoincareDraft.torusProj d y) - c * ‖y‖ ^ (-s)| ≤ C ∧
      ‖fderiv ℝ (fun z => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d z)) y +
          (c * s * ‖y‖ ^ (-s - 2)) • innerSL ℝ y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (fun z => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d z) -
          c * ‖z‖ ^ (-s)) y‖ ≤ C :=
  ⟨localCoeff d s a, localCoeff_pos d s a hs hsd ha,
    periodicRiesz_localBounds_explicit d hd s a hs hsd ha⟩

end RieszPoincare.Providers.TorusCrs
