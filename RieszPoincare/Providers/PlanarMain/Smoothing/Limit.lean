module

public import RieszPoincare.Providers.Mollify.Torus
public import RieszPoincare.Providers.Misc.CanonicalLawProb

@[expose] public section

/-!
# Limit passage at fixed `N, β` (`th:planar#directional-smoothing`, L5268–L5270)

"Dominated convergence at fixed `N, β`": if backgrounds `q_n → q` a.e. with common bounds
`0 ≤ q_n, q ≤ Q`, the integrals of every bounded measurable function against the canonical
laws converge (`tendsto_integral_canonicalLaw`); hence a Poincaré inequality with a common
constant for the `q_n` passes to `q` on the smooth core (`variance_le_of_tendsto`). For smooth
tests no form closure is needed.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RieszPoincare.Providers.PlanarMain

open RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

theorem tendsto_integral_canonicalLaw (g : UnitAddTorus (Fin d) → ℝ) (hg : Measurable g)
    (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (β : ℝ) (hβ : 0 ≤ β)
    {qs : ℕ → UnitAddTorus (Fin d) → ℝ} {q : UnitAddTorus (Fin d) → ℝ}
    (hqsm : ∀ n, Measurable (qs n)) (hqm : Measurable q) {Q : ℝ}
    (hqs : ∀ n x, 0 ≤ qs n x ∧ qs n x ≤ Q) (hq0 : ∀ x, 0 ≤ q x)
    (hconv : ∀ᵐ x, Tendsto (fun n => qs n x) atTop (𝓝 (q x)))
    (hZ : 0 < ∫ X, GibbsWeight (N := N) g q β X)
    {F : Configuration d N → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ X, |F X| ≤ M) :
    Tendsto (fun n => ∫ X, F X ∂(CanonicalLaw (N := N) g (qs n) β)) atTop
      (𝓝 (∫ X, F X ∂(CanonicalLaw (N := N) g q β))) := by
  have hQ : 0 ≤ Q := (hqs 0 (0 : UnitAddTorus (Fin d))).1.trans (hqs 0 0).2
  have hWn : ∀ n, Measurable (GibbsWeight (N := N) g (qs n) β) := fun n =>
    gibbsWeight_measurable g (qs n) hg (hqsm n) β
  have hW : Measurable (GibbsWeight (N := N) g q β) := gibbsWeight_measurable g q hg hqm β
  have hWn0 : ∀ n X, 0 ≤ GibbsWeight (N := N) g (qs n) β X := fun n X =>
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => (hqs n _).1)
  have hconvX : ∀ᵐ X : Configuration d N, ∀ i : Fin N,
      Tendsto (fun n => qs n (X i)) atTop (𝓝 (q (X i))) := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d)))) (i := i)).eventually hconv
  have hWconv : ∀ᵐ X : Configuration d N, Tendsto (fun n => GibbsWeight (N := N) g (qs n) β X)
      atTop (𝓝 (GibbsWeight (N := N) g q β X)) := by
    filter_upwards [hconvX] with X hX
    unfold GibbsWeight ProductDensity
    exact tendsto_const_nhds.mul (tendsto_finset_prod _ fun i _ => hX i)
  have hWb : ∀ n X, GibbsWeight (N := N) g (qs n) β X ≤ Real.exp (β * c * N) * Q ^ N := by
    intro n X
    unfold GibbsWeight ProductDensity
    have hA := pairEnergy_lower g c hc hgl X
    have hex : Real.exp (-β * PairEnergy g X) ≤ Real.exp (β * c * N) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hA hβ]
    have hp : ∏ i : Fin N, qs n (X i) ≤ Q ^ N := by
      calc ∏ i : Fin N, qs n (X i) ≤ ∏ _i : Fin N, Q :=
            Finset.prod_le_prod₀ (fun i _ => (hqs n _).1) fun i _ => (hqs n _).2
        _ = Q ^ N := by simp
    exact mul_le_mul hex hp (Finset.prod_nonneg fun i _ => (hqs n _).1) (Real.exp_nonneg _)
  -- dominated convergence for `∫ W_n G`
  have key : ∀ {G : Configuration d N → ℝ}, Measurable G → ∀ {M' : ℝ}, (∀ X, |G X| ≤ M') →
      Tendsto (fun n => ∫ X, GibbsWeight (N := N) g (qs n) β X * G X) atTop
        (𝓝 (∫ X, GibbsWeight (N := N) g q β X * G X)) := by
    intro G hG M' hM'
    refine tendsto_integral_of_dominated_convergence
      (fun _ => Real.exp (β * c * N) * Q ^ N * M')
      (fun n => ((hWn n).mul hG).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun X => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWn0 n X)]
      exact mul_le_mul (hWb n X) (hM' X) (abs_nonneg _) (by positivity)
    · filter_upwards [hWconv] with X hX
      exact hX.mul tendsto_const_nhds
  have e : ∀ q' : UnitAddTorus (Fin d) → ℝ, Measurable q' → (∀ x, 0 ≤ q' x) →
      ∫ X, F X ∂(CanonicalLaw (N := N) g q' β) =
        (∫ X, GibbsWeight (N := N) g q' β X * F X) / ∫ X, GibbsWeight (N := N) g q' β X := by
    intro q' hq'm hq'0
    exact Mollify.integral_normalizedTilt _ (gibbsWeight_measurable g q' hg hq'm β)
      (fun X => mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => hq'0 _)) F
  rw [funext fun n => e (qs n) (hqsm n) fun x => (hqs n x).1, e q hqm hq0]
  have h1 := key (G := fun _ => (1 : ℝ)) measurable_const (M' := 1) (fun _ => by simp)
  simp only [mul_one] at h1
  exact (key hF hM).div h1 hZ.ne'

/-- **Passing a Poincaré inequality to the limit** at fixed `N, β` (smooth tests). -/
theorem variance_le_of_tendsto (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 ≤ s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) {qs : ℕ → UnitAddTorus (Fin d) → ℝ} {q : UnitAddTorus (Fin d) → ℝ}
    (hqsm : ∀ n, Measurable (qs n)) (hqm : Measurable q) {Q : ℝ}
    (hqs : ∀ n x, 0 ≤ qs n x ∧ qs n x ≤ Q) (hq0 : ∀ x, 0 ≤ q x)
    (hqs1 : ∀ n, 0 < ∫ x, qs n x) (hq1 : 0 < ∫ x, q x)
    (hconv : ∀ᵐ x, Tendsto (fun n => qs n x) atTop (𝓝 (q x))) (C : ℝ)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (h : ∀ n, variance f (CanonicalLaw (N := N) (RieszKernel d s a 0) (qs n) β) ≤
      C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) (qs n) β)) :
    variance f (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) ≤
      C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  obtain ⟨c, hc, hL⟩ := RieszL1Foundation d hd s a hs hsd ha
  obtain ⟨hgm, -, -, -, hgl, -⟩ := hL 0 le_rfl
  have hZ := (Misc.gibbsWeight_normalizer_of_pos (N := N) _ q hgm c hc hgl hq0 hq1 β hβ).2.1
  have hP : IsProbabilityMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) :=
    Misc.canonicalLaw_isProbability hd hs hsd ha hβ q hq0 hq1
  have hPn : ∀ n, IsProbabilityMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0) (qs n) β) :=
    fun n => Misc.canonicalLaw_isProbability hd hs hsd ha hβ (qs n) (fun x => (hqs n x).1)
      (hqs1 n)
  obtain ⟨hfm, Mf, hMf⟩ := Mollify.smoothCore_bounded hf
  obtain ⟨hEm, ME, hME⟩ := Mollify.coordinateGradient_sq_bounded hf
  have T : ∀ {F : Configuration d N → ℝ}, Measurable F → ∀ {M : ℝ}, (∀ X, |F X| ≤ M) →
      Tendsto (fun n => ∫ X, F X ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) (qs n) β)) atTop
        (𝓝 (∫ X, F X ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β))) :=
    fun hF _ hM => tendsto_integral_canonicalLaw _ hgm c hc hgl β hβ hqsm hqm hqs hq0 hconv hZ
      hF hM
  have T1 := T (F := fun X => f X ^ 2) (hfm.pow_const 2) (M := Mf ^ 2) fun X => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf X) 2
  have T2 := T hfm hMf
  have T3 := T hEm hME
  have hv : ∀ μ : Measure (Configuration d N), IsProbabilityMeasure μ →
      variance f μ = ∫ X, f X ^ 2 ∂μ - (∫ X, f X ∂μ) ^ 2 := by
    intro μ hμ
    have hm : MemLp f 2 μ := MemLp.of_bound hfm.aestronglyMeasurable Mf
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hMf X)
    rw [variance_eq_sub hm]
    rfl
  rw [hv _ hP]
  refine le_of_tendsto_of_tendsto' (T1.sub (T2.pow 2)) (T3.const_mul C) fun n => ?_
  rw [← hv _ (hPn n)]
  exact h n

end RieszPoincare.Providers.PlanarMain
