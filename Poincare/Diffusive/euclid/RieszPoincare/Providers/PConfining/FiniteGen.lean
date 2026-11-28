import RieszPoincare.Providers.PConfining.Background

set_option autoImplicit false

/-!
# The finite-cutoff second-order inequality with the well term kept

Copy-adapted from the same-root audited `WholeTail/Kraichnan/FiniteBound.lean`
(`pointwise_bound`, `finiteCutoff_bound`; file sha256
b147878459a40ba557377e45c37e2fdc70f29e0241774e46ce85780b5265f3db).  Substitutions: the
hypothesis `SmoothWell` is replaced by `ContDiff ℝ ∞ V` (only `C²` is used), and the well term
`F² ∑ᵢ c_M wellPt V (xᵢ)` is kept on the right side (no `D²V ≤ Λ` bound is applied; the
original applied `weighted_well_le` here).  Everything else is unchanged.  For `V = V₀ − b` the
well term is then split (`wellPt_sub`): the `V₀`-part is bounded by `weighted_well_le` and the
`b`-part by `eq:eu-background-ibp` (`Weighted.lean`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.PConfining

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma continuous_gradient_one {V : (E n) → ℝ} (hV : ContDiff ℝ 1 V) : Continuous (gradient V) := by
  have : gradient V = fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ V x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hV.continuous_fderiv one_ne_zero)

lemma continuous_wellPt (a : ℝ) {V : (E n) → ℝ} (hV : ContDiff ℝ 2 V) :
    Continuous (wellPt n a V) := by
  have hh : ContDiff ℝ 2 (envH n a) := (contDiff_envH a).of_le (by norm_cast)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ V)) :=
    (hV.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hDh : Continuous (fderiv ℝ (envH n a)) := hh.continuous_fderiv two_ne_zero
  unfold wellPt
  refine ((hh.continuous.pow 2).mul (continuous_finsetSum _ fun j _ =>
    (hD2.clm_apply continuous_const).clm_apply continuous_const)).add
    (hh.continuous.mul (hDh.clm_apply (continuous_gradient_one (hV.of_le (by norm_cast)))))

/-- **Pointwise bound off collisions**, well term kept. -/
lemma pointwise_bound_gen (hn : 1 ≤ n) (hN : 0 < N) {s t ξ b β a c c₁ C M : ℝ}
    (hs0 : 0 < s) (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hb : 0 < b) (hβ : 0 < β) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hC : 0 ≤ C)
    (hpair : ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 1 → ∀ x y : E n, x ≠ y →
      (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y)) ≤
        -pairWM n ξ s M a x y)
    (hM : 1 ≤ M) {V : OneParticle (n + 1) → ℝ} (hV2 : ContDiff ℝ 2 V)
    (f : ParticleConfig (n + 1) N → ℝ) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) :
    β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X) ≤
      wSum n M (fun k m c' => gLP (gibbsEnergy (n + 1) N V s (β * b * s)) (testF n N a f)
        (commonField (envField n ξ (envH n a) k m c')) X) +
      testF n N a f X ^ 2 * ∑ i, cM n ξ M * wellPt n a V (ParticlePosition X i) +
      2 * β * b * C * f X ^ 2 + β * b / N * (s * (n + s + 2)) * errM n N ξ s M a f X := by
  obtain ⟨hdW, hdiv0⟩ := wSum_div_nonneg (N := N) hξ0 M ha0 X
  obtain ⟨hUW, hUeq0⟩ := wSum_dDdD_energy hn hξ0 hξ2 M a hV2 hs0.ne' (β * b * s) hX
  set H2 := testF n N a f X ^ 2
  have hH2 : 0 ≤ H2 := sq_nonneg _
  set divS := wSum n M (fun k m c' => dD (cdiv (commonField (N := N)
    (envField n ξ (envH n a) k m c'))) (commonField (envField n ξ (envH n a) k m c')) X)
  set wellS := ∑ i, cM n ξ M * wellPt n a V (ParticlePosition X i)
  set PS := ∑ i : Fin N, ∑ j : Fin N,
    (if i < j then pairWM n ξ s M a (ParticlePosition X i) (ParticlePosition X j) else 0)
  have hUeq : wSum n M (fun k m c => dD (dD (gibbsEnergy (n + 1) N V s (β * b * s))
      (commonField (envField n ξ (envH n a) k m c)))
      (commonField (envField n ξ (envH n a) k m c)) X) = wellS + β * b * s / N / s * PS :=
    hUeq0
  have hκ : β * b * s / N / s = β * b / N := by field_simp
  rw [hκ] at hUeq
  have hsplit : wSum n M (fun k m c' => gLP (gibbsEnergy (n + 1) N V s (β * b * s))
      (testF n N a f) (commonField (envField n ξ (envH n a) k m c')) X) =
      H2 * (divS - (wellS + β * b / N * PS)) := by
    unfold gLP
    rw [← hUeq, ← wSum_sub hdW hUW, wSum_const_mul]
  -- pair sum
  set S := ∑ i : Fin N, ∑ j : Fin N, if i < j then
    softmaxWeight a (radii X) i + softmaxWeight a (radii X) j else 0
  have hPS : H2 * PS ≤ -(c * (f X ^ 2 * closePairSum a t c₁ X) - C * f X ^ 2 * S -
      s * (n + s + 2) * errM n N ξ s M a f X) := by
    rw [← sum_pair_terms, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, if_true]
      have hxy : ParticlePosition X i ≠ ParticlePosition X j := fun h => hX ⟨i, j, hij, h⟩
      have := pair_term_ge hN hn hpair hξ0 hξ2 hs0 hM ha0 ha1 f hxy
      linarith
    · simp [hij]
  have hS := sum_pairs_weight_le (n := n) hN a X
  have hκ0 : 0 ≤ β * b / N := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hκN : β * b / N * (C * f X ^ 2 * (2 * N)) = 2 * β * b * C * f X ^ 2 := by
    field_simp
  have h1 : β * b / N * (H2 * PS) ≤ β * b / N * -(c * (f X ^ 2 * closePairSum a t c₁ X) -
      C * f X ^ 2 * S - s * (n + s + 2) * errM n N ξ s M a f X) :=
    mul_le_mul_of_nonneg_left hPS hκ0
  have h2 : β * b / N * (C * f X ^ 2 * S) ≤ β * b / N * (C * f X ^ 2 * (2 * N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity)) hκ0
  have h3 : 0 ≤ H2 * divS := mul_nonneg hH2 hdiv0
  rw [hsplit]
  set ER := errM n N ξ s M a f X
  set CP := f X ^ 2 * closePairSum a t c₁ X
  have e : H2 * (divS - (wellS + β * b / N * PS)) =
      H2 * divS - H2 * wellS - β * b / N * (H2 * PS) := by ring
  rw [e]
  nlinarith [h1, h2, h3, hκN]

/-- **Integrated finite-cutoff bound, well term kept.** -/
theorem finiteCutoff_gen (hn : 1 ≤ n) (hN : 0 < N) {s t ξ b β a c c₁ C M : ℝ}
    (hs0 : 0 < s) (hξ : ξ = 2 + s - t) (hξ0 : 0 < ξ) (hξ2 : ξ < 2)
    (htd : t < ((n + 1 : ℕ) : ℝ)) (hb : 0 < b) (hβ : 0 < β) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hpair : ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 1 → ∀ x y : E n, x ≠ y →
      (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y)) ≤
        -pairWM n ξ s M a x y)
    (hM : 1 ≤ M) {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ ∞ V)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    Integrable (fun X => testF n N a f X ^ 2 *
        ∑ i, cM n ξ M * wellPt n a V (ParticlePosition X i)) P ∧
    ∫⁻ X, ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X)) ∂P ≤
      ENNReal.ofReal ((n + 1) * cInf n ξ * (2 * PhysicalEnergy P f + a ^ 2 / 2 * ∫ X, f X ^ 2 ∂P) +
        ∫ X, testF n N a f X ^ 2 * ∑ i, cM n ξ M * wellPt n a V (ParticlePosition X i) ∂P +
        2 * β * b * C * ∫ X, f X ^ 2 ∂P +
        β * b / N * (s * (n + s + 2)) * ∫ X, errM n N ξ s M a f X ∂P) := by
  intro P
  have hcpl : 0 < β * b * s := by positivity
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_cast)
  have hV2 : ContDiff ℝ 2 V := hV.of_le (by norm_cast)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hh : ContDiff ℝ 2 (envH n a) := (contDiff_envH a).of_le (by norm_cast)
  have hH := contDiff_testF hN a hf1
  have hHc := hasCompactSupport_testF a hfc
  have hann := annulus_gibbs_second_order hN hs0 hcpl.le V hV2 ξ hh M hH hHc
  simp only at hann
  obtain ⟨iL, iR1, _, _, hle⟩ := hann
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hI0 : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs0 hcpl.le hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  have hgf := continuous_gradient_of_contDiff hf1
  have hIg : Integrable (fun X => ‖gradient f X‖ ^ 2) P :=
    integrable_gibbs_of_vanish hN hs0 hcpl.le hV1 hfc (hgf.norm.pow 2)
      fun X hX => by simp [gradient_eq_zero_of_notMem_tsupport hX]
  have hIe : Integrable (errM n N ξ s M a f) P :=
    (integrable_errDom hN hs0 hcpl.le hV1 hf.continuous hfc ξ htd).mono'
      (measurable_errM hN hf.continuous ξ s M a).aestronglyMeasurable
      (Eventually.of_forall fun X => abs_errM_le hN hn hξ hξ0 hξ2 hs0 M a f X)
  set Wl := fun X => testF n N a f X ^ 2 * ∑ i, cM n ξ M * wellPt n a V (ParticlePosition X i)
    with hWl
  have hIwell : Integrable Wl P := by
    refine integrable_gibbs_of_vanish hN hs0 hcpl.le hV1 hfc
      ((hH.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_wellPt a hV2).comp
          (posCLM (n + 1) N i).continuous))) fun X hX => ?_
    simp [Wl, testF, hfz X hX]
  refine ⟨hIwell, ?_⟩
  set G := fun X => wSum n M (fun k m c' => gLP (gibbsEnergy (n + 1) N V s (β * b * s))
    (testF n N a f) (commonField (envField n ξ (envH n a) k m c')) X)
  set R := fun X => G X + Wl X +
      2 * β * b * C * f X ^ 2 + β * b / N * (s * (n + s + 2)) * errM n N ξ s M a f X
  have hIR : Integrable R P :=
    ((iL.add hIwell).add (hI0.const_mul _)).add (hIe.const_mul _)
  have hcol := gibbsLaw_collisionSet_eq_zero (d := n + 1) hN hs0 hcpl V hV.continuous
  have hae : ∀ᵐ X ∂P, X ∉ CollisionSet (n + 1) N := measure_eq_zero_iff_ae_notMem.mp hcol
  have hpt : ∀ᵐ X ∂P, β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X) ≤ R X := by
    filter_upwards [hae] with X hX
    exact pointwise_bound_gen hn hN hs0 hξ0 hξ2 hb hβ ha0 ha1 hC hpair hM hV2 f hX
  have hR0 : 0 ≤ᵐ[P] R := hpt.mono fun X hX => le_trans (mul_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (closePairSum_nonneg hN a t c₁ X))) hX
  have step1 : ∫⁻ X, ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X)) ∂P ≤
      ∫⁻ X, ENNReal.ofReal (R X) ∂P :=
    lintegral_mono_ae (hpt.mono fun X hX => ENNReal.ofReal_le_ofReal hX)
  refine step1.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hIR hR0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb2 : Integrable (fun X => (n + 1) * cInf n ξ * (2 * ‖gradient f X‖ ^ 2 +
      a ^ 2 / 2 * f X ^ 2)) P := ((hIg.const_mul 2).add (hI0.const_mul _)).const_mul _
  have hG : ∫ X, G X ∂P ≤ (n + 1) * cInf n ξ * (2 * PhysicalEnergy P f +
      a ^ 2 / 2 * ∫ X, f X ^ 2 ∂P) := by
    refine hle.trans ((integral_mono iR1 hb2 fun X => ?_).trans (le_of_eq ?_))
    · have := wSum_sq_dD_testF_le hN ha0 hξ0 M (hf1.differentiable one_ne_zero) X
      refine this.trans ?_
      have h0 : 0 ≤ 2 * ‖gradient f X‖ ^ 2 + a ^ 2 / 2 * f X ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cM_le_cInf hξ0 M)
        (by positivity)) h0
    · rw [integral_const_mul, integral_add (hIg.const_mul 2) (hI0.const_mul _),
        integral_const_mul, integral_const_mul]
      rfl
  have hRint : ∫ X, R X ∂P = ∫ X, G X ∂P + ∫ X, Wl X ∂P +
      2 * β * b * C * ∫ X, f X ^ 2 ∂P +
      β * b / N * (s * (n + s + 2)) * ∫ X, errM n N ξ s M a f X ∂P := by
    have hIGW : Integrable (fun X => G X + Wl X) P := iL.add hIwell
    have hIGWK : Integrable (fun X => G X + Wl X + 2 * β * b * C * f X ^ 2) P :=
      hIGW.add (hI0.const_mul _)
    have e1 := integral_add (μ := P) hIGWK (hIe.const_mul (β * b / N * (s * (n + s + 2))))
    have e2 := integral_add (μ := P) hIGW (hI0.const_mul (2 * β * b * C))
    have e3 := integral_add (μ := P) iL hIwell
    simp only [R]
    rw [e1, e2, e3, integral_const_mul, integral_const_mul]
  rw [hRint]
  linarith

end RieszPoincare.Providers.PConfining
