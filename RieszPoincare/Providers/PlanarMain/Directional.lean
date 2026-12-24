module

public import RieszPoincare.Providers.PlanarMain.Main
public import RieszPoincare.Providers.PlanarMain.Smoothing.Construct
public import RieszPoincare.Providers.PlanarMain.Smoothing.Limit

@[expose] public section

/-!
# Alternative (1) of `th:planar` from the smoothed counting estimate

Graph nodes `th:planar#condition-1` and `th:planar#directional-smoothing` (L5183–L5270):
given the smoothed-case counting estimate `CountDirectionalSmoothStmt` (App. B.3), the
dyadic summation and absorption (`pi_of_countingEstimate`) give the Poincaré inequality for the
smoothed backgrounds `q_ε = e^{b_ε}/∫e^{b_ε}`, `b_ε = log q ⋆_t ρ_ε`, which satisfy
`o ∂_t log q_ε ≥ -σ_ε` with `σ_ε = σ ⋆ ρ_ε` of the same mass and have the common bounds
`q₋/q₊ ≤ q_ε ≤ q₊/q₋`; `q_ε → q` a.e. and dominated convergence at fixed `N, β` concludes.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.PlanarMain

open RieszPoincare.Providers.PeriodicBulk

/-- **`th:planar#condition-1`**, conditional on the smoothed counting estimate (App. B.3). -/
theorem directionalPI_of_smooth (hC1 : CountDirectionalSmoothStmt) : DirectionalPIStmt := by
  intro d hd s a B qlo qhi hs hs1 ha hqlo S
  by_cases hlh : qlo ≤ qhi
  swap
  · -- the two-sided bound is impossible: the statement is vacuous
    refine ⟨0, le_rfl, fun N _ β _ _ q _ _ hqb => ?_⟩
    have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
    obtain ⟨x, hx⟩ := hqb.exists
    exact absurd (hx.1.trans hx.2) hlh
  have hqhi : 0 < qhi := hqlo.trans_le hlh
  set ql' := qlo / qhi with hql'
  set qh' := qhi / qlo with hqh'
  have hql'0 : 0 < ql' := div_pos hqlo hqhi
  set L := max S 0 with hL
  obtain ⟨Cc, hCc, hcount⟩ := hC1 d hd s a B ql' qh' hs hs1 ha hql'0 L (le_max_right _ _)
    ((1 - s) / 4) (by linarith) (by linarith)
  obtain ⟨C, hC, hPI⟩ := pi_of_countingEstimate (B := B) (qh := qh') hd hs hs1 ha hql'0 Cc hCc
  refine ⟨C, hC, ?_⟩
  intro N hN β hβ0 hβB q hqm hq1 hqb j o ho σ hσfin hσS hdist P f hf
  have hsd : s < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- clamp `q` on a null set
  set qb := Assembly.clampQ qlo qhi q with hqbdef
  have hqbq : qb =ᵐ[volume] q := Assembly.clampQ_ae_eq hqb
  have hPeq : P = CanonicalLaw (N := N) (RieszKernel d s a 0) qb β :=
    Assembly.canonicalLaw_congr_ae _ hqbq.symm β
  have hqbm : Measurable qb := Assembly.measurable_clampQ qlo qhi hqm
  have hqbb : ∀ x, qlo ≤ qb x ∧ qb x ≤ qhi :=
    fun x => ⟨Assembly.clampQ_ge qlo qhi q x, Assembly.clampQ_le hlh q x⟩
  have hqb0 : ∀ x, 0 < qb x := fun x => hqlo.trans_le (hqbb x).1
  have hqb1 : ∫ x, qb x = 1 := by rw [integral_congr_ae hqbq, hq1]
  -- `b = log q`
  set b : UnitAddTorus (Fin d) → ℝ := fun x => Real.log (qb x) with hbdef
  have hbm : Measurable b := hqbm.log
  have hbb : ∀ x, Real.log qlo ≤ b x ∧ b x ≤ Real.log qhi := fun x =>
    ⟨Real.log_le_log hqlo (hqbb x).1, Real.log_le_log (hqb0 x) (hqbb x).2⟩
  have hexpb : ∀ x, Real.exp (b x) = qb x := fun x => Real.exp_log (hqb0 x)
  have hlo : Real.exp (Real.log qlo) / Real.exp (Real.log qhi) = ql' := by
    rw [Real.exp_log hqlo, Real.exp_log hqhi]
  have hhi : Real.exp (Real.log qhi) / Real.exp (Real.log qlo) = qh' := by
    rw [Real.exp_log hqlo, Real.exp_log hqhi]
  set qs : ℕ → UnitAddTorus (Fin d) → ℝ := fun n => qconv j n b with hqsdef
  have hqsb : ∀ n x, ql' ≤ qs n x ∧ qs n x ≤ qh' := fun n x => by
    have := qconv_mem_Icc j hbm hbb n x
    rw [hlo, hhi] at this
    exact this
  -- a.e. line: the frozen hypothesis and `log q = b`
  have hline : ∀ᵐ y : UnitAddTorus (Fin d), ∀ᵐ v : ℝ,
      Real.log (q (Function.update y j (v : UnitAddCircle))) =
        b (Function.update y j (v : UnitAddCircle)) := by
    filter_upwards [ae_line_of_ae j hqbq] with y hy
    filter_upwards [ae_real_of_ae_circle hy] with v hv
    simp only [hbdef, hv]
  -- the smoothed inequalities
  have hsmooth : ∀ n, variance f (CanonicalLaw (N := N) (RieszKernel d s a 0) (qs n) β) ≤
      C * ∫ X, ‖CoordinateGradient f X‖ ^ 2
        ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) (qs n) β) := by
    intro n
    have hc := hcount N hN β hβ0 hβB (qs n) (measurable_qconv j hbm n)
      (integral_qconv j hbm hbb n) (hqsb n) j o ho (sigmaConv σ n) (continuous_sigmaConv σ n)
      (sigmaConv_periodic σ n) (sigmaConv_nonneg σ n)
      (by rw [integral_sigmaConv σ n]; exact hσS.trans (le_max_left _ _))
      (contDiff_qconv_line j hbm hbb n) (by
        filter_upwards [hdist, hline] with y hy hy'
        exact fun t => neg_sigmaConv_le_deriv j n hbm hbb y o σ hy hy' t)
    exact hPI N hN β hβ0 hβB (qs n) (measurable_qconv j hbm n) (integral_qconv j hbm hbb n)
      (ae_of_all _ (hqsb n)) j hc f hf
  -- limit `ε → 0`
  have hconv : ∀ᵐ x, Tendsto (fun n => qs n x) atTop (𝓝 (qb x)) := by
    filter_upwards [ae_tendsto_qconv j hbm hbb] with x hx
    simp only [hexpb, hqb1, div_one] at hx
    exact hx
  rw [hPeq]
  exact variance_le_of_tendsto hd hs.le hsd ha hβ0 (fun n => measurable_qconv j hbm n) hqbm
    (Q := qh') (fun n x => ⟨hql'0.le.trans (hqsb n x).1, (hqsb n x).2⟩)
    (fun x => (hqb0 x).le) (fun n => by rw [integral_qconv j hbm hbb n]; exact one_pos)
    (by rw [hqb1]; exact one_pos) hconv C hf hsmooth

end RieszPoincare.Providers.PlanarMain
