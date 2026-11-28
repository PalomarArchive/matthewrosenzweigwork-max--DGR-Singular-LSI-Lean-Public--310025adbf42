import RieszPoincare.Providers.WholeTail.Kraichnan.CutoffRemoval

/-!
# The integrated finite-cutoff inequality and its `M → ∞` limit

`finiteCutoff_bound` (cutoff `M ≥ 1`, `β > 0`):
`∫⁻ (βbc/N) f² closePairSum ≤ Bnd + (βb/N)s(n+s+2) E[Err_M]`, where
`Bnd = (n+1)c_∞(2E(f) + (a²/2)E[f²]) + c_∞Λ((n+1)E[f²] + (a/2)E[f²A_N]) + 2βbC E[f²]`.
`limit_bound`: `∫⁻ (βbc/N) f² closePairSum ≤ Bnd`.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The pair-sum identity behind `∑_{i<j}` of the per-pair lower bounds. -/
lemma sum_pair_terms (a t c₁ c C s ξ M : ℝ) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) :
    ∑ i : Fin N, ∑ j : Fin N, (if i < j then
      f X ^ 2 * (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) *
        (c * (if ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
            ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * (‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
            mM n ξ M (ParticlePosition X i - ParticlePosition X j))) else 0) =
      c * (f X ^ 2 * closePairSum a t c₁ X) -
        C * f X ^ 2 * (∑ i : Fin N, ∑ j : Fin N, if i < j then
          softmaxWeight a (radii X) i + softmaxWeight a (radii X) j else 0) -
        s * (n + s + 2) * errM n N ξ s M a f X := by
  unfold closePairSum errM
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;>
    by_cases hz : ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ <;>
    simp [hij, hz] <;> ring

/-- **Pointwise bound off collisions.** -/
lemma pointwise_bound (hn : 1 ≤ n) (hN : 0 < N) {s t ξ b β a lam C₀ Λ c c₁ C M : ℝ}
    (hs0 : 0 < s) (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hb : 0 < b) (hβ : 0 < β) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hC : 0 ≤ C)
    (hpair : ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 1 → ∀ x y : E n, x ≠ y →
      (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y)) ≤
        -pairWM n ξ s M a x y)
    (hM : 1 ≤ M) {V : OneParticle (n + 1) → ℝ} (hV : SmoothWell (n + 1) lam C₀ Λ V)
    (f : ParticleConfig (n + 1) N → ℝ) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) :
    β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X) ≤
      wSum n M (fun k m c' => gLP (gibbsEnergy (n + 1) N V s (β * b * s)) (testF n N a f)
        (commonField (envField n ξ (envH n a) k m c')) X) +
      cInf n ξ * Λ * (f X ^ 2 * ((n + 1) + a / 2 * softmaxMean a (radii X))) +
      2 * β * b * C * f X ^ 2 + β * b / N * (s * (n + s + 2)) * errM n N ξ s M a f X := by
  have hV2 : ContDiff ℝ 2 V := hV.1.of_le (by norm_cast)
  obtain ⟨hdW, hdiv0⟩ := wSum_div_nonneg (N := N) hξ0 M ha0 X
  obtain ⟨hUW, hUeq⟩ := wSum_dDdD_energy hn hξ0 hξ2 M a hV2 hs0.ne' (β * b * s) hX
  set H2 := testF n N a f X ^ 2
  have hH2 : 0 ≤ H2 := sq_nonneg _
  set divS := wSum n M (fun k m c' => dD (cdiv (commonField (N := N)
    (envField n ξ (envH n a) k m c'))) (commonField (envField n ξ (envH n a) k m c')) X)
  set wellS := ∑ i, cM n ξ M * (envH n a (ParticlePosition X i) ^ 2 *
      ∑ j, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) +
    envH n a (ParticlePosition X i) * fderiv ℝ (envH n a) (ParticlePosition X i)
      (gradient V (ParticlePosition X i)))
  set PS := ∑ i : Fin N, ∑ j : Fin N,
    (if i < j then pairWM n ξ s M a (ParticlePosition X i) (ParticlePosition X j) else 0)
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
  have hwell := weighted_well_le hN hV ha0 hξ0 M f X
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
  set WB := cInf n ξ * Λ * (f X ^ 2 * ((n + 1) + a / 2 * softmaxMean a (radii X)))
  have e : H2 * (divS - (wellS + β * b / N * PS)) =
      H2 * divS - H2 * wellS - β * b / N * (H2 * PS) := by ring
  rw [e]
  nlinarith [h1, h2, h3, hwell, hκN]

/-- **Integrated finite-cutoff bound.** -/
theorem finiteCutoff_bound (hn : 1 ≤ n) (hN : 0 < N) {s t ξ b β a lam C₀ Λ c c₁ C M : ℝ}
    (hs0 : 0 < s) (hξ : ξ = 2 + s - t) (hξ0 : 0 < ξ) (hξ2 : ξ < 2)
    (htd : t < ((n + 1 : ℕ) : ℝ)) (hb : 0 < b) (hβ : 0 < β) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hC : 0 ≤ C)
    (hc : 0 ≤ c)
    (hpair : ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 1 → ∀ x y : E n, x ≠ y →
      (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y)) ≤
        -pairWM n ξ s M a x y)
    (hM : 1 ≤ M) {V : OneParticle (n + 1) → ℝ} (hV : SmoothWell (n + 1) lam C₀ Λ V)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    ∫⁻ X, ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X)) ∂P ≤
      ENNReal.ofReal ((n + 1) * cInf n ξ * (2 * PhysicalEnergy P f + a ^ 2 / 2 * ∫ X, f X ^ 2 ∂P) +
        cInf n ξ * Λ * ((n + 1) * ∫ X, f X ^ 2 ∂P +
          a / 2 * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P) +
        2 * β * b * C * ∫ X, f X ^ 2 ∂P +
        β * b / N * (s * (n + s + 2)) * ∫ X, errM n N ξ s M a f X ∂P) := by
  intro P
  have hcpl : 0 < β * b * s := by positivity
  have hV1 : ContDiff ℝ 1 V := hV.1.of_le (by norm_cast)
  have hV2 : ContDiff ℝ 2 V := hV.1.of_le (by norm_cast)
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
  have hIA : Integrable (fun X => f X ^ 2 * softmaxMean a (radii X)) P :=
    integrable_gibbs_of_vanish hN hs0 hcpl.le hV1 hfc
      ((hf.continuous.pow 2).mul (continuous_softmaxMean hN a)) fun X hX => by simp [hfz X hX]
  have hgf := continuous_gradient_of_contDiff hf1
  have hIg : Integrable (fun X => ‖gradient f X‖ ^ 2) P :=
    integrable_gibbs_of_vanish hN hs0 hcpl.le hV1 hfc (hgf.norm.pow 2)
      fun X hX => by simp [gradient_eq_zero_of_notMem_tsupport hX]
  have hIe : Integrable (errM n N ξ s M a f) P :=
    (integrable_errDom hN hs0 hcpl.le hV1 hf.continuous hfc ξ htd).mono'
      (measurable_errM hN hf.continuous ξ s M a).aestronglyMeasurable
      (Eventually.of_forall fun X => abs_errM_le hN hn hξ hξ0 hξ2 hs0 M a f X)
  set G := fun X => wSum n M (fun k m c' => gLP (gibbsEnergy (n + 1) N V s (β * b * s))
    (testF n N a f) (commonField (envField n ξ (envH n a) k m c')) X)
  set R := fun X => G X +
      cInf n ξ * Λ * (f X ^ 2 * ((n + 1) + a / 2 * softmaxMean a (radii X))) +
      2 * β * b * C * f X ^ 2 + β * b / N * (s * (n + s + 2)) * errM n N ξ s M a f X
  have hIwell : Integrable (fun X => cInf n ξ * Λ *
      (f X ^ 2 * ((n + 1) + a / 2 * softmaxMean a (radii X)))) P := by
    have h := ((hI0.const_mul ((n : ℝ) + 1)).add (hIA.const_mul (a / 2))).const_mul
      (cInf n ξ * Λ)
    refine h.congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply]; ring
  have hIR : Integrable R P :=
    ((iL.add hIwell).add (hI0.const_mul _)).add (hIe.const_mul _)
  have hcol := gibbsLaw_collisionSet_eq_zero (d := n + 1) hN hs0 hcpl V hV.1.continuous
  have hae : ∀ᵐ X ∂P, X ∉ CollisionSet (n + 1) N := measure_eq_zero_iff_ae_notMem.mp hcol
  have hpt : ∀ᵐ X ∂P, β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X) ≤ R X := by
    filter_upwards [hae] with X hX
    exact pointwise_bound hn hN hs0 hξ0 hξ2 hb hβ ha0 ha1 hC hpair hM hV f hX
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
  have hcI : 0 ≤ cInf n ξ := (cM_nonneg (n := n) ξ M).trans (cM_le_cInf hξ0 M)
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
  have hRint : ∫ X, R X ∂P = ∫ X, G X ∂P +
      cInf n ξ * Λ * ((n + 1) * ∫ X, f X ^ 2 ∂P +
        a / 2 * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P) +
      2 * β * b * C * ∫ X, f X ^ 2 ∂P +
      β * b / N * (s * (n + s + 2)) * ∫ X, errM n N ξ s M a f X ∂P := by
    set W := fun X => cInf n ξ * Λ * (f X ^ 2 * ((n + 1) + a / 2 * softmaxMean a (radii X)))
    have hIGW : Integrable (fun X => G X + W X) P := iL.add hIwell
    have hIGWK : Integrable (fun X => G X + W X + 2 * β * b * C * f X ^ 2) P :=
      hIGW.add (hI0.const_mul _)
    have e1 := integral_add (μ := P) hIGWK (hIe.const_mul (β * b / N * (s * (n + s + 2))))
    have e2 := integral_add (μ := P) hIGW (hI0.const_mul (2 * β * b * C))
    have e3 := integral_add (μ := P) iL hIwell
    have e4 : ∫ X, W X ∂P = cInf n ξ * Λ * ((n + 1) * ∫ X, f X ^ 2 ∂P +
        a / 2 * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P) := by
      have hW' : W = fun X => (cInf n ξ * Λ * ((n : ℝ) + 1)) * f X ^ 2 +
          (cInf n ξ * Λ * (a / 2)) * (f X ^ 2 * softmaxMean a (radii X)) := by
        funext X; simp only [W]; ring
      rw [hW', integral_add (hI0.const_mul _) (hIA.const_mul _), integral_const_mul,
        integral_const_mul]
      ring
    simp only [R]
    rw [e1, e2, e3, e4, integral_const_mul, integral_const_mul]
  rw [hRint]
  linarith

end RieszPoincare.WholeTail.Kraichnan
