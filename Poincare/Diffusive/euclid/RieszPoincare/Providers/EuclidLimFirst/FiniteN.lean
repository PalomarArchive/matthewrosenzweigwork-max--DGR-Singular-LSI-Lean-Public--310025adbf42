import RieszPoincare.Providers.EuclidLimFirst.Basic
import RieszPoincare.Providers.EuclidLimFirst.Localize
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import RieszPoincare.Providers.EuclidMacroCore.Tightness

/-!
# `pr:macroeu#finite-n-first-order-identity` (source L2724–L2768)

For `ν = f² P_N`, a Lévy–Prokhorov-Lipschitz test `Φ` on `P(ℝ^d)` and a compactly supported
smooth `v`,
`|E_ν[Φ(μ_N) T(μ_N)]| ≤ ‖v‖_∞ N^{-1/2} (L_Φ + 1 + 𝓔_P(f))`, where
`T(μ) = ∫ div v dμ − ∫ v·∇V dμ − (β/2)∬ q_v dμdμ` (`finiteN_bound`).

Route deviation: the source tests with smooth cylinder functions `Φ`; here `Φ` is only
Lipschitz in the Lévy–Prokhorov metric, `X ↦ Φ(μ_X)` is then Lipschitz on configuration space
(`lpDist_empiricalProb_le`), and it is mollified before the Gibbs integration by parts
(`gibbs_ibp_general_field`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal Convolution

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail
  RieszPoincare.EuclidIBP

variable {d : ℕ}

/-! ### Mollification of Lipschitz functions -/

lemma exists_smooth_lip_approx {N : ℕ} {g : ParticleConfig d N → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ParticleConfig d N → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, |G x - g x| ≤ δ) ∧
      ∀ x, ‖fderiv ℝ G x‖ ≤ L := by
  have hgc : Continuous g := by
    have : LipschitzWith L.toNNReal g := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.coe_toNNReal _ hL, dist_eq_norm]; exact hg x y
    exact this.continuous
  set ε : ℝ := δ / (L + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  set φ : ContDiffBump (0 : ParticleConfig d N) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set G := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  refine ⟨G, φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    (hgc.locallyIntegrable), fun x => ?_, fun x => ?_⟩
  · have := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := δ)
      hgc.aestronglyMeasurable fun y hy => by
        rw [Real.dist_eq]
        refine (hg y x).trans ?_
        have hy' : ‖y - x‖ < ε := by rw [← dist_eq_norm]; exact hy
        calc L * ‖y - x‖ ≤ L * ε := mul_le_mul_of_nonneg_left hy'.le hL
          _ ≤ δ := by
            unfold ε; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    rwa [Real.dist_eq] at this
  · have hint : ∀ x, Integrable (fun t => φ.normed volume t * g (x - t)) volume := fun x =>
      (φ.continuous_normed.mul (hgc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_right)
    have hGx : ∀ x, G x = ∫ t, φ.normed volume t * g (x - t) := fun x => by
      simp only [G, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hlip : LipschitzWith L.toNNReal G := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.coe_toNNReal _ hL, dist_eq_norm, hGx, hGx,
        ← integral_sub (hint x) (hint y)]
      calc |∫ t, (φ.normed volume t * g (x - t) - φ.normed volume t * g (y - t))|
          ≤ ∫ t, φ.normed volume t * (L * ‖x - y‖) := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le
              (φ.integrable_normed.mul_const _) (Eventually.of_forall fun t => ?_)
            rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ((hg _ _).trans (le_of_eq ?_)) (φ.nonneg_normed t)
            congr 2; abel
        _ = L * ‖x - y‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
    rwa [Real.coe_toNNReal _ hL] at this

/-! ### Empirical measures are Lévy–Prokhorov Lipschitz in the configuration -/

lemma norm_particlePosition_le {N : ℕ} (X : ParticleConfig d N) (i : Fin N) :
    ‖ParticlePosition X i‖ ≤ ‖X‖ := by
  have h := norm_sq_config X
  have : ‖ParticlePosition X i‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [h]
    exact Finset.single_le_sum (f := fun j => ‖ParticlePosition X j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma lpDist_empiricalProb_le {N : ℕ} (hN : 0 < N) (X Y : ParticleConfig d N) :
    lpDist (empiricalProb X) (empiricalProb Y) ≤ ‖X - Y‖ := by
  show levyProkhorovDist (empiricalProb X : Measure (OneParticle d)) (empiricalProb Y) ≤ _
  refine levyProkhorovDist_le_of_forall_le _ _ (norm_nonneg _) fun ε B hε hB => ?_
  refine le_trans ?_ le_self_add
  rw [empiricalProb_coe hN, empiricalProb_coe hN, Measure.coe_finset_sum, Measure.coe_finset_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul' le_rfl ?_
  rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ isOpen_thickening.measurableSet]
  by_cases hx : ParticlePosition X i ∈ B
  · have hy : ParticlePosition Y i ∈ thickening ε B := by
      rw [mem_thickening_iff]
      refine ⟨_, hx, ?_⟩
      rw [dist_eq_norm, ← posCLM_apply, ← posCLM_apply, ← map_sub, posCLM_apply]
      calc ‖ParticlePosition (Y - X) i‖ ≤ ‖Y - X‖ := norm_particlePosition_le _ _
        _ = ‖X - Y‖ := norm_sub_rev _ _
        _ < ε := hε
    simp [indicator_of_mem hx, indicator_of_mem hy]
  · simp [indicator_of_notMem hx]

/-! ### The pair gradient -/

lemma inner_gradient_pair_eq {N : ℕ} {s c : ℝ} (hs : 0 < s) {X : ParticleConfig d N}
    (hX : X ∉ CollisionSet d N) (W : ParticleConfig d N) :
    ⟪gradient (PairInteraction (N := N) s c 0) X, W⟫ =
      c / N * ∑ i : Fin N, ∑ j : Fin N, if i < j then
        -(‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
          ⟪ParticlePosition X i - ParticlePosition X j,
            ParticlePosition W i - ParticlePosition W j⟫) else 0 := by
  have hz : ∀ i j : Fin N, i < j → ParticlePosition X i - ParticlePosition X j ≠ 0 :=
    fun i j hij h => hX ⟨i, j, hij, sub_eq_zero.mp h⟩
  classical
  set D : Fin N → Fin N → (ParticleConfig d N →L[ℝ] ℝ) := fun i j =>
    if i < j then (s⁻¹ * ((-s) * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2))) •
        (innerSL ℝ (ParticlePosition X i - ParticlePosition X j)).comp
          (posCLM d N i - posCLM d N j) else 0 with hD
  have hterm : ∀ i j : Fin N, HasFDerivAt (fun X : ParticleConfig d N =>
      if i < j then RieszKernel s 0 (ParticlePosition X i - ParticlePosition X j) else 0)
      (D i j) X := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, if_true, hD, RieszKernel]
      exact hasFDerivAt_pairTerm hs i j (hz i j hij)
    · simp only [hij, if_false, hD]
      exact hasFDerivAt_const _ _
  have hP : HasFDerivAt (PairInteraction (N := N) s c 0)
      ((c / N) • ∑ i : Fin N, ∑ j : Fin N, D i j) X := by
    have hsum : HasFDerivAt (fun X : ParticleConfig d N => ∑ i : Fin N, ∑ j : Fin N,
        if i < j then RieszKernel s 0 (ParticlePosition X i - ParticlePosition X j) else 0)
        (∑ i : Fin N, ∑ j : Fin N, D i j) X :=
      HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hterm i j
    have := hsum.const_mul (c / N)
    unfold PairInteraction
    convert this using 1
  rw [inner_gradient_eq_fderiv, hP.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hD, hij, if_true, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.sub_apply, posCLM_apply, smul_eq_mul]
    field_simp
  · simp [hD, hij]

/-! ### The finite-`N` functional `T` -/

/-- `T(μ) = ∫ div v dμ − ∫ v·∇V dμ − (β/2) ∬ q_v d(μ⊗μ)`. -/
noncomputable def Tfun (s b β : ℝ) (V : OneParticle d → ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : ℝ :=
  ∫ x, divergence v x ∂μ - ∫ x, ⟪v x, gradient V x⟫ ∂μ -
    β / 2 * ∫ p, pairForce s b v p ∂(μ.prod μ)

lemma particlePosition_commonField' {N : ℕ} (v : OneParticle d → OneParticle d)
    (X : ParticleConfig d N) (i : Fin N) :
    ParticlePosition (commonField v X) i = v (ParticlePosition X i) := by
  ext j; rfl

lemma divergence_eq (v : OneParticle d → OneParticle d) (x : OneParticle d) :
    divergence v x = ∑ k, (fderiv ℝ v x (EuclideanSpace.single k 1)) k := by
  unfold divergence
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.inner_single_right]; simp

/-- `N · T(μ_X) = div Y − ⟨∇U, Y⟩` off collisions (or at `β = 0`). -/
lemma natCast_mul_Tfun {N : ℕ} (hN : 0 < N) {s b β : ℝ} (hs : 0 < s)
    {V : OneParticle d → ℝ} (hV : Differentiable ℝ V) {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ 1 v) {X : ParticleConfig d N} (hX : β = 0 ∨ X ∉ CollisionSet d N) :
    (N : ℝ) * Tfun s b β V v (empiricalProb X) =
      ∑ k, (fderiv ℝ (commonField (N := N) v) X (EuclideanSpace.single k 1)) k -
        ⟪gradient (fun X : ParticleConfig d N =>
          ∑ i, V (ParticlePosition X i) + PairInteraction s (β * b * s) 0 X) X,
          commonField v X⟫ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hX' : β * b * s = 0 ∨ X ∉ CollisionSet d N := by
    rcases hX with h | h
    · left; simp [h]
    · right; exact h
  rw [inner_gradient_energy_split hV hX', div_commonField hv]
  simp only [particlePosition_commonField']
  unfold Tfun
  rw [integral_empirical hN, integral_empirical hN, integral_prod_empirical hN]
  simp only [← divergence_eq]
  -- the pair term
  have hpair : ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X, commonField v X⟫ =
      β / (2 * N) * ∑ i : Fin N, ∑ j : Fin N,
        pairForce s b v (ParticlePosition X i, ParticlePosition X j) := by
    rcases hX with h | h
    · subst h
      have : PairInteraction (d := d) (N := N) s (0 * b * s) 0 = fun _ => 0 := by
        funext Y; simp [PairInteraction]
      rw [this]; simp
    · rw [inner_gradient_pair_eq hs h]
      simp only [particlePosition_commonField']
      have hsym : ∀ i j : Fin N, pairForce s b v (ParticlePosition X i, ParticlePosition X j) =
          pairForce s b v (ParticlePosition X j, ParticlePosition X i) :=
        fun i j => (pairForce_symm s b v _ _).symm
      have hdiag : ∑ i : Fin N, ∑ j : Fin N,
          pairForce s b v (ParticlePosition X i, ParticlePosition X j) =
          ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then
            pairForce s b v (ParticlePosition X i, ParticlePosition X j) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hS : ∑ i : Fin N, ∑ j : Fin N, (if i < j then
            pairForce s b v (ParticlePosition X i, ParticlePosition X j) else 0) =
          b * s * ∑ i : Fin N, ∑ j : Fin N, if i < j then
            -(‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
              ⟪ParticlePosition X i - ParticlePosition X j,
                v (ParticlePosition X i) - v (ParticlePosition X j)⟫) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · have hne : ParticlePosition X i ≠ ParticlePosition X j := fun he => h ⟨i, j, hij, he⟩
          simp only [hij, if_true]
          rw [pairForce_of_ne s b v hne,
            real_inner_comm (ParticlePosition X i - ParticlePosition X j)]
          ring
        · simp [hij]
      rw [hdiag, sum_ne_eq_two_mul_sum_lt _ hsym, hS]
      field_simp
  rw [hpair]
  field_simp
  ring

/-! ### The finite-`N` bound -/

lemma norm_commonField_le {N : ℕ} {v : OneParticle d → OneParticle d} {M : ℝ}
    (hM : ∀ x, ‖v x‖ ≤ M) (X : ParticleConfig d N) :
    ‖commonField v X‖ ≤ Real.sqrt N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h2 : ‖commonField v X‖ ^ 2 ≤ (Real.sqrt N * M) ^ 2 := by
    rw [norm_sq_config, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i, ‖ParticlePosition (commonField v X) i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [particlePosition_commonField']
            exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
      _ = N * M ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- **Finite-`N` first-order identity** (`pr:macroeu#finite-n-first-order-identity`,
L2724–L2768), tested against a Lévy–Prokhorov-Lipschitz `Φ` with values in `[0,1]`. -/
theorem finiteN_bound {N : ℕ} (hN : 0 < N) {s b β : ℝ} (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β)
    {V : OneParticle d → ℝ} (hV : ContDiff ℝ ∞ V)
    (hP : IsFiniteMeasure (macroLaw d N s b β V))
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hf1 : ∫ X, f X ^ 2 ∂(macroLaw d N s b β V) = 1)
    {Φ : ProbabilityMeasure (OneParticle d) → ℝ} (hΦ0 : ∀ μ, 0 ≤ Φ μ) (hΦ1 : ∀ μ, Φ μ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hΦL : ∀ μ ν, |Φ μ - Φ ν| ≤ L * lpDist μ ν)
    (hΦc : Continuous Φ)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) :
    Integrable (fun X => Tfun s b β V v (empiricalProb X)) (testLaw d N s b β V f) ∧
    |∫ X, Φ (empiricalProb X) * Tfun s b β V v (empiricalProb X) ∂(testLaw d N s b β V f)|
      ≤ M / Real.sqrt N * (L + 1 + PhysicalEnergy (macroLaw d N s b β V) f) := by
  set P := macroLaw d N s b β V with hPdef
  have hPg : P = GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0 := rfl
  haveI : IsFiniteMeasure P := hP
  have hc : 0 ≤ β * b * s := by positivity
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by exact_mod_cast le_top)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast le_top)
  have hf1' : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set Y := commonField (N := N) v with hYdef
  have hY : ContDiff ℝ 1 Y := contDiff_commonField hv1
  set U : ParticleConfig d N → ℝ := fun X =>
    ∑ i, V (ParticlePosition X i) + PairInteraction s (β * b * s) 0 X with hUdef
  set divY : ParticleConfig d N → ℝ := fun X =>
    ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k with hdivY
  set T : ParticleConfig d N → ℝ := fun X => Tfun s b β V v (empiricalProb X) with hTdef
  -- `N T = div Y − ⟨∇U, Y⟩` almost surely
  have hAT : ∀ᵐ X ∂P, divY X - ⟪gradient U X, Y X⟫ = N * T X := by
    by_cases hβ0 : β = 0
    · exact Eventually.of_forall fun X =>
        (natCast_mul_Tfun hN hs (hV1.differentiable one_ne_zero) hv1 (Or.inl hβ0)).symm
    · have hcpos : 0 < β * b * s := by positivity
      have hcol : P (CollisionSet d N) = 0 := by
        rw [hPg]; exact gibbsLaw_collisionSet_eq_zero hN hs hcpos V hV.continuous
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcol] with X hX
      exact (natCast_mul_Tfun hN hs (hV1.differentiable one_ne_zero) hv1 (Or.inr hX)).symm
  -- integrability of `f² T`
  set f2 : ParticleConfig d N → ℝ := fun X => f X ^ 2 with hf2def
  have hf2 : ContDiff ℝ 1 f2 := hf1'.pow 2
  have hf2c : HasCompactSupport f2 := hfc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  obtain ⟨-, i2, i3, -⟩ := gibbs_ibp_general_field hN hs hc V hV1 f2 hf2 hf2c Y hY
  rw [← hPg] at i2 i3
  have hfA : Integrable (fun X => f2 X * (divY X - ⟪gradient U X, Y X⟫)) P := by
    have : (fun X => f2 X * (divY X - ⟪gradient U X, Y X⟫)) =
        fun X => f2 X * divY X - f2 X * ⟪gradient U X, Y X⟫ := by funext X; ring
    rw [this]; exact i2.sub i3
  have hfT : Integrable (fun X => f2 X * T X) P := by
    refine (hfA.const_mul (N : ℝ)⁻¹).congr ?_
    filter_upwards [hAT] with X hX
    rw [hX]; field_simp
  have hf2m : Measurable f2 := hf2.continuous.measurable
  have hf20 : ∀ X, 0 ≤ f2 X := fun X => sq_nonneg _
  have hν : testLaw d N s b β V f = P.withDensity fun X => ENNReal.ofReal (f2 X) := rfl
  refine ⟨?_, ?_⟩
  · rw [hν, integrable_withDensity_ofReal hf2m hf20]; exact hfT
  -- the bound
  set g : ParticleConfig d N → ℝ := fun X => Φ (empiricalProb X) with hgdef
  have hgc : Continuous g := hΦc.comp continuous_empiricalProb
  have hg0 : ∀ X, 0 ≤ g X := fun X => hΦ0 _
  have hg1 : ∀ X, g X ≤ 1 := fun X => hΦ1 _
  have hgL : ∀ X X', |g X - g X'| ≤ L * ‖X - X'‖ := fun X X' =>
    (hΦL _ _).trans (mul_le_mul_of_nonneg_left (lpDist_empiricalProb_le hN X X') hL)
  rw [hν, integral_withDensity_ofReal hf2m hf20]
  set I := ∫ X, f2 X * (Φ (empiricalProb X) * T X) ∂P
  set J := ∫ X, |f2 X * T X| ∂P
  set En := PhysicalEnergy P f
  have hgrad_int : Integrable (fun X => ‖gradient f X‖ ^ 2) P := by
    have hgc' : Continuous fun X => gradient f X :=
      (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm.continuous.comp
        (hf.continuous_fderiv (by simp))
    have hsupp : HasCompactSupport fun X => gradient f X :=
      (hfc.fderiv (𝕜 := ℝ)).comp_left (g := fun L => (InnerProductSpace.toDual ℝ _).symm L)
        (map_zero _)
    have hcs : HasCompactSupport fun X => ‖gradient f X‖ ^ 2 :=
      hsupp.norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
    exact Continuous.integrable_of_hasCompactSupport (μ := P) (hgc'.norm.pow 2) hcs
  have hf2int : Integrable f2 P :=
    Integrable.of_integral_ne_zero (by rw [hf1]; exact one_ne_zero)
  have hEn : En = ∫ X, ‖gradient f X‖ ^ 2 ∂P := rfl
  -- key estimate for every `δ ∈ (0,1]`
  have hkey : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |I| ≤ M / Real.sqrt N * (L + (1 + δ) * (1 + En)) + δ * J := by
    intro δ hδ hδ1
    obtain ⟨G, hG, hGg, hGd⟩ := exists_smooth_lip_approx hL hgL hδ
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
    have hGb : ∀ X, |G X| ≤ 1 + δ := fun X => by
      have := hGg X
      rw [abs_le] at this ⊢
      constructor <;> nlinarith [hg0 X, hg1 X]
    set h : ParticleConfig d N → ℝ := fun X => G X * f2 X with hhdef
    have hh : ContDiff ℝ 1 h := hG1.mul hf2
    have hhc : HasCompactSupport h := hf2c.mul_left
    obtain ⟨j1, -, -, j4⟩ := gibbs_ibp_general_field hN hs hc V hV1 h hh hhc Y hY
    rw [← hPg] at j1 j4
    -- `∫ f² G T = −N⁻¹ ∫ ⟨∇h, Y⟩`
    have hGT : ∫ X, f2 X * (G X * T X) ∂P = -(N : ℝ)⁻¹ * ∫ X, ⟪gradient h X, Y X⟫ ∂P := by
      rw [j4]
      have : ∫ X, h X * (divY X - ⟪gradient U X, Y X⟫) ∂P =
          ∫ X, (N : ℝ) * (f2 X * (G X * T X)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hAT] with X hX
        simp only [hhdef]; rw [hX]; ring
      rw [this, integral_const_mul]
      field_simp
    -- pointwise derivative bound
    have hYn : ∀ X, ‖Y X‖ ≤ Real.sqrt N * M := fun X => norm_commonField_le hM X
    have hpt : ∀ X, |⟪gradient h X, Y X⟫| ≤
        Real.sqrt N * M * (L * f2 X + (1 + δ) * (f2 X + ‖gradient f X‖ ^ 2)) := by
      intro X
      have hdG := ((hG1.differentiable one_ne_zero) X).hasFDerivAt
      have hdf := (((hf1'.differentiable one_ne_zero) X).hasFDerivAt).pow 2
      have hprod := hdG.fun_mul hdf
      rw [inner_gradient_eq_fderiv, show h = fun y => G y * f y ^ 2 from rfl, hprod.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have e1 : |fderiv ℝ G X (Y X)| ≤ L * (Real.sqrt N * M) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hGd X) (hYn X) (norm_nonneg _) hL)
      have e2 : |fderiv ℝ f X (Y X)| ≤ ‖gradient f X‖ * (Real.sqrt N * M) := by
        rw [← inner_gradient_eq_fderiv]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hYn X) (norm_nonneg _))
      have hsq : 0 ≤ Real.sqrt N * M := by positivity
      have e3 : 2 * |f X| * ‖gradient f X‖ ≤ f X ^ 2 + ‖gradient f X‖ ^ 2 := by
        nlinarith [sq_nonneg (|f X| - ‖gradient f X‖), sq_abs (f X)]
      simp only [hf2def, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      calc |G X * (2 * f X * fderiv ℝ f X (Y X)) + f X ^ 2 * fderiv ℝ G X (Y X)|
          ≤ |G X| * (2 * |f X| * |fderiv ℝ f X (Y X)|) + f X ^ 2 * |fderiv ℝ G X (Y X)| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            simp only [abs_mul, abs_two, abs_pow, sq_abs]
        _ ≤ (1 + δ) * (2 * |f X| * (‖gradient f X‖ * (Real.sqrt N * M))) +
              f X ^ 2 * (L * (Real.sqrt N * M)) := by
            gcongr
            · exact hGb X
        _ = Real.sqrt N * M * (L * f X ^ 2 + (1 + δ) * (2 * |f X| * ‖gradient f X‖)) := by ring
        _ ≤ Real.sqrt N * M * (L * f X ^ 2 + (1 + δ) * (f X ^ 2 + ‖gradient f X‖ ^ 2)) := by
            gcongr
    have iA : Integrable (fun X => L * f2 X) P := hf2int.const_mul L
    have iB : Integrable (fun X => f2 X + ‖gradient f X‖ ^ 2) P := hf2int.add hgrad_int
    have iC : Integrable (fun X => (1 + δ) * (f2 X + ‖gradient f X‖ ^ 2)) P := iB.const_mul _
    have hint_rhs : Integrable (fun X =>
        Real.sqrt N * M * (L * f2 X + (1 + δ) * (f2 X + ‖gradient f X‖ ^ 2))) P :=
      (iA.add iC).const_mul _
    have hbound : |∫ X, ⟪gradient h X, Y X⟫ ∂P| ≤
        Real.sqrt N * M * (L + (1 + δ) * (1 + En)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hint_rhs (Eventually.of_forall fun X => ?_)).trans
        (le_of_eq ?_)
      · rw [Real.norm_eq_abs]; exact hpt X
      · rw [integral_const_mul, integral_add iA iC, integral_const_mul, integral_const_mul,
          integral_add hf2int hgrad_int, hf1, ← hEn]
        ring
    -- comparison `g` vs `G`
    have hgT : Integrable (fun X => f2 X * (g X * T X)) P := by
      have := hfT.bdd_mul (c := 1) hgc.aestronglyMeasurable
        (Eventually.of_forall fun X => by rw [Real.norm_of_nonneg (hg0 X)]; exact hg1 X)
      exact this.congr (Eventually.of_forall fun X => mul_left_comm (g X) (f2 X) (T X))
    have hGT' : Integrable (fun X => f2 X * (G X * T X)) P := by
      have := hfT.bdd_mul (c := 1 + δ) hG.continuous.aestronglyMeasurable
        (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hGb X)
      exact this.congr (Eventually.of_forall fun X => mul_left_comm (G X) (f2 X) (T X))
    have hcomp : |I - ∫ X, f2 X * (G X * T X) ∂P| ≤ δ * J := by
      rw [← integral_sub hgT hGT', ← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hfT.abs.const_mul δ) (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, show f2 X * (g X * T X) - f2 X * (G X * T X) =
        (g X - G X) * (f2 X * T X) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_sub_comm]; exact hGg X
    have hsqrt : (N : ℝ)⁻¹ * Real.sqrt N = 1 / Real.sqrt N := by
      have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
      field_simp
      rw [Real.sq_sqrt hNr.le]
    calc |I| ≤ |∫ X, f2 X * (G X * T X) ∂P| + δ * J := by
          have := abs_sub_abs_le_abs_sub I (∫ X, f2 X * (G X * T X) ∂P)
          linarith
      _ ≤ (N : ℝ)⁻¹ * (Real.sqrt N * M * (L + (1 + δ) * (1 + En))) + δ * J := by
          rw [hGT, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hNr)]
          gcongr
      _ = M / Real.sqrt N * (L + (1 + δ) * (1 + En)) + δ * J := by
          rw [← mul_assoc, ← mul_assoc, hsqrt]; ring
  -- let `δ → 0`
  have hlim : Tendsto (fun m : ℕ => M / Real.sqrt N * (L + (1 + 1 / ((m : ℝ) + 1)) * (1 + En)) +
      1 / ((m : ℝ) + 1) * J) atTop (𝓝 (M / Real.sqrt N * (L + 1 + En))) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := ((h0.const_add 1).mul_const (1 + En)).const_add L |>.const_mul (M / Real.sqrt N)
      |>.add (h0.mul_const J)
    convert this using 2 <;> ring
  exact ge_of_tendsto' hlim fun (m : ℕ) => hkey (1 / ((m : ℝ) + 1)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

end RieszPoincare.EuclidLimFirst
