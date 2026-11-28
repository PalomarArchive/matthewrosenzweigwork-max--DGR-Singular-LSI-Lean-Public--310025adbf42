import RieszPoincare.Providers.PConfining.Pointwise
import RieszPoincare.Providers.PConfining.Steps

set_option autoImplicit false

/-!
# The perturbed weighted force (`#confining-pair-bound`, source L3432–L3473)

`bg_ibp_bound`: **`eq:eu-background-ibp`** (L3414–L3424) for `Z = φ∇b`, `F = f W^{-1/2}`,
integrated against the Gibbs law of `V = V₀ − b`, through the audited general-field
integration by parts `outwardDrift_ibp_general` (configuration field `Y = (Z(xᵢ))ᵢ`, `C¹`
since `b` is smooth; no bound on `D²b` enters), with every term bounded:
`|E[F² ∑ᵢ wellPt b (xᵢ)]| ≤ LΛ X_f + (L² + 3L + 6Lbsβ(ρ^{α−s−1}+1)) E f² + L ℰ(f) + 3Lbsρ^θ Y_f`.

`pWeightedForce : PWeightedForce`: `t = (s + 1 − α + d)/2` (so `max(s, s+1−α) < t < d`), the
finite-cutoff second-order inequality with the well term kept (`finiteCutoff_gen`), the split
`wellPt (V₀ − b) = wellPt V₀ − wellPt b`, the audited `weighted_well_le` for `V₀`,
`bg_ibp_bound` for `b`, the `M → ∞` limit (`tendsto_integral_errM`), and absorption of
`3c_∞Lbsρ^θ Y_f ≤ (bc/2) Y_f` by the choice of `ρ` (finite `Y_f`: `closePair_lintegral_ne_top`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.PConfining

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.Rperturb

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `Y_f < ∞` at fixed `N` (local integrability of `|z|^{-t}`, `t < d`). -/
lemma closePair_lintegral_ne_top (hN : 0 < N) {s coupling β a t c₁ : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (hβ : 0 ≤ β) {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 1 V)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (ht : t < ((n + 1 : ℕ) : ℝ)) :
    ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X))
      ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) ≠ ⊤ := by
  set P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
  set g := fun X : ParticleConfig (n + 1) N => β / N * ∑ i, ∑ j, if i < j then
    2 * (f X ^ 2 * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t)) else 0
  have hg : Integrable g P := by
    refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).const_mul _
    by_cases hij : i < j
    · simp only [hij, if_true]
      have hcs : HasCompactSupport (fun X => f X ^ 2) :=
        hfc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
      exact (integrable_gibbs_mul_rpow hN hs hc hV (hf.pow 2) hcs (ne_of_lt hij) ht).const_mul 2
    · simp only [hij, if_false]; exact integrable_zero _ _ _
  have hle : ∀ X, β / N * (f X ^ 2 * closePairSum a t c₁ X) ≤ g X := by
    intro X
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold closePairSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpi := softmaxWeight_le_one hN a (radii X) i
    have hpj := softmaxWeight_le_one hN a (radii X) j
    have h0i := softmaxWeight_pos hN a (radii X) i
    have h0j := softmaxWeight_pos hN a (radii X) j
    have hr := Real.rpow_nonneg (norm_nonneg (ParticlePosition X i - ParticlePosition X j)) (-t)
    have hfr := mul_nonneg (sq_nonneg (f X)) hr
    split_ifs with h1 h2 h2
    · have := mul_le_mul_of_nonneg_right (show softmaxWeight a (radii X) i +
        softmaxWeight a (radii X) j ≤ 2 by linarith) hfr
      linarith
    · exact absurd h1.1 h2
    · rw [mul_zero]; positivity
    · simp
  have hnn : ∀ X, 0 ≤ β / N * (f X ^ 2 * closePairSum a t c₁ X) := fun X =>
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (closePairSum_nonneg hN a t c₁ X))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hle X))
  rw [← ofReal_integral_eq_lintegral_ofReal hg
    (Eventually.of_forall fun X => (hnn X).trans (hle X))]
  exact ENNReal.ofReal_ne_top

lemma continuous_accel (a : ℝ) {w : (E n) → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous fun x : E n => envH n a x * fderiv ℝ (envH n a) x (gradient w x) := by
  have hh : ContDiff ℝ 2 (envH n a) := (contDiff_envH a).of_le (by norm_cast)
  exact hh.continuous.mul ((hh.continuous_fderiv two_ne_zero).clm_apply
    (continuous_gradient_one (hw.of_le (by norm_cast))))

lemma abs_integral_le_of {α : Type*} [MeasurableSpace α] {μ : Measure α} {g h : α → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hle : ∀ x, |g x| ≤ h x) :
    |∫ x, g x ∂μ| ≤ ∫ x, h x ∂μ :=
  (abs_integral_le_integral_abs).trans (integral_mono hg.abs hh hle)

lemma integral_lin2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (c₁ c₂ : ℝ) :
    ∫ x, (c₁ * u x + c₂ * v x) ∂μ = c₁ * ∫ x, u x ∂μ + c₂ * ∫ x, v x ∂μ := by
  rw [integral_add (hu.const_mul c₁) (hv.const_mul c₂), integral_const_mul, integral_const_mul]

/-- The identity part of `eq:eu-background-ibp` (via `outwardDrift_ibp_general`). -/
theorem bg_identity (hN : 0 < N) {s coupling a L α : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {V₀ w : (E n) → ℝ} (hV₀ : ContDiff ℝ ∞ V₀) (hw : SmoothBackground (n + 1) L α w)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0
    let F := testF n N a f
    let Y := commonField (N := N) (bgField n a w)
    Integrable (fun X => F X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i)) P ∧
    Integrable (fun X => F X ^ 2 * ∑ i, ⟪ParticlePosition (Y X) i,
      gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫) P ∧
    Integrable (fun X => F X * ⟪gradient F X, Y X⟫) P ∧
    Integrable (fun X => F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X, Y X⟫) P ∧
    Integrable (fun X => F X ^ 2 * ∑ i, envH n a (ParticlePosition X i) *
      fderiv ℝ (envH n a) (ParticlePosition X i) (gradient w (ParticlePosition X i))) P ∧
    ∫ X, F X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i) ∂P =
      ∫ X, F X ^ 2 * ∑ i, ⟪ParticlePosition (Y X) i,
        gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫ ∂P
      - 2 * ∫ X, F X * ⟪gradient F X, Y X⟫ ∂P
      + ∫ X, F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X, Y X⟫ ∂P
      - ∫ X, F X ^ 2 * ∑ i, envH n a (ParticlePosition X i) *
          fderiv ℝ (envH n a) (ParticlePosition X i) (gradient w (ParticlePosition X i)) ∂P := by
  intro P F Y
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := (hV₀.sub hw.1).of_le (by norm_cast)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hZ : ContDiff ℝ 1 (bgField n a w) := contDiff_bgField a hw2
  have hY : ContDiff ℝ 1 Y := contDiff_commonField hZ
  have hF : ContDiff ℝ 1 F := contDiff_testF hN a hf1
  have hFc : HasCompactSupport F := hasCompactSupport_testF a hfc
  have hFz : ∀ X, X ∉ tsupport f → F X = 0 := fun X hX => by
    simp [F, testF, image_eq_zero_of_notMem_tsupport hX]
  obtain ⟨hWi, hPi, hid⟩ := outwardDrift_ibp_general hN hs hc _ hV1 F hF hFc Y hY
  simp only at hWi hPi hid
  have hIAw : Integrable (fun X => F X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i)) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hfc
      ((hF.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (continuous_wellPt a hw2).comp (posCLM (n + 1) N i).continuous))
      fun X hX => by simp [hFz X hX]
  have hIT4 : Integrable (fun X => F X ^ 2 * ∑ i, envH n a (ParticlePosition X i) *
      fderiv ℝ (envH n a) (ParticlePosition X i) (gradient w (ParticlePosition X i))) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hfc
      ((hF.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (continuous_accel a hw2).comp (posCLM (n + 1) N i).continuous))
      fun X hX => by simp [hFz X hX]
  have hgF := continuous_gradient_of_contDiff hF
  have hIJ : Integrable (fun X => F X * ⟪gradient F X, Y X⟫) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hfc
      (hF.continuous.mul (hgF.inner hY.continuous)) fun X hX => by simp [hFz X hX]
  have hdivpt : ∀ X, F X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i) =
      F X ^ 2 * ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k -
        F X ^ 2 * ∑ i, envH n a (ParticlePosition X i) *
          fderiv ℝ (envH n a) (ParticlePosition X i) (gradient w (ParticlePosition X i)) := by
    intro X
    rw [div_commonField hZ X, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wellPt_eq_odiv a hw2]; rfl
  have hIdiv : Integrable (fun X => F X ^ 2 *
      ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k) P :=
    (hIAw.add hIT4).congr (Eventually.of_forall fun X => by
      simp only [Pi.add_apply]; rw [hdivpt]; ring)
  refine ⟨hIAw, hWi, hIJ, hPi, hIT4, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hdivpt), integral_sub hIdiv hIT4]
  linarith [hid]

/-- Pair term of `eq:eu-background-ibp`, integrated (`#confining-pair-bound`). -/
theorem bg_pair_int (hN : 0 < N) {s b β L α a t θ ρ c₁ : ℝ} (hs : 0 < s)
    (hb : 0 < b) (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hθ : 0 < θ) (ht : t = s + 1 - α + θ) (htd : t < ((n + 1 : ℕ) : ℝ)) (hρ : 0 < ρ)
    (hρc : ρ ≤ c₁) (hρ1 : ρ < 1) {V : (E n) → ℝ} (hV1 : ContDiff ℝ 1 V) {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hPi : Integrable (fun X => testF n N a f X ^ 2 *
      ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
        commonField (N := N) (bgField n a w) X⟫)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0)) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    |∫ X, testF n N a f X ^ 2 * ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
        commonField (N := N) (bgField n a w) X⟫ ∂P| ≤
      3 * L * b * s * ρ ^ θ *
          (∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) ∂P).toReal +
        6 * L * b * s * β * (ρ ^ (α - s - 1) + 1) * ∫ X, f X ^ 2 ∂P := by
  intro P
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hcpl : 0 ≤ β * b * s := by positivity
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hI0 : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  have hI0n : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  set Yl := ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) ∂P with hYldef
  have hYfin : Yl ≠ ⊤ :=
    closePair_lintegral_ne_top hN hs hcpl hβ hV1 hf.continuous hfc htd
  set K1 := 3 * L * b * s * ρ ^ θ with hK1
  set K2 := 6 * L * b * s * β * (ρ ^ (α - s - 1) + 1) with hK2
  have hK1n : 0 ≤ K1 := by have := Real.rpow_pos_of_pos hρ θ; positivity
  have hK2n : 0 ≤ K2 := by have := Real.rpow_pos_of_pos hρ (α - s - 1); positivity
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_le_toReal_lintegral hPi.abs).trans ?_
  have hae : ∀ᵐ X ∂P, ENNReal.ofReal |testF n N a f X ^ 2 *
      ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
        commonField (N := N) (bgField n a w) X⟫|
      ≤ ENNReal.ofReal (K1 * (β / N * (f X ^ 2 * closePairSum a t c₁ X)))
        + ENNReal.ofReal (K2 * f X ^ 2) := by
    have hpt : ∀ X, (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
        ENNReal.ofReal |testF n N a f X ^ 2 *
          ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
            commonField (N := N) (bgField n a w) X⟫|
        ≤ ENNReal.ofReal (K1 * (β / N * (f X ^ 2 * closePairSum a t c₁ X)))
          + ENNReal.ofReal (K2 * f X ^ 2) := by
      intro X hX
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      exact bg_pair_le hN hs hb hβ ha0 ha1 hα0 hα1 hθ ht hρ hρc hρ1 hw f X hX
    rcases hβ.eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun X => hpt X (Or.inl h0.symm)
    · have hnull : P (CollisionSet (n + 1) N) = 0 :=
        gibbsLaw_collisionSet_eq_zero hN hs (by positivity) V hV1.continuous
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with X hX
      exact hpt X (Or.inr hX)
  have hmeas : Measurable fun X => ENNReal.ofReal (K2 * f X ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hf.continuous.pow 2).const_smul K2 |>.measurable)
  have hL1 : ∫⁻ X, ENNReal.ofReal (K1 * (β / N * (f X ^ 2 * closePairSum a t c₁ X))) ∂P
      = ENNReal.ofReal K1 * Yl := by
    simp_rw [ENNReal.ofReal_mul hK1n]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hL2 : ∫⁻ X, ENNReal.ofReal (K2 * f X ^ 2) ∂P = ENNReal.ofReal (K2 * I0) := by
    rw [hI0def, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hI0.const_mul K2)
      (Eventually.of_forall fun X => mul_nonneg hK2n (sq_nonneg _))]
  have htot : ∫⁻ X, ENNReal.ofReal |testF n N a f X ^ 2 *
      ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
        commonField (N := N) (bgField n a w) X⟫| ∂P
      ≤ ENNReal.ofReal K1 * Yl + ENNReal.ofReal (K2 * I0) := by
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_add_right _ hmeas, hL1, hL2]
  have hfin : ENNReal.ofReal K1 * Yl + ENNReal.ofReal (K2 * I0) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin,
      ENNReal.ofReal_ne_top⟩
  refine (ENNReal.toReal_mono hfin htot).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYfin) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hK1n,
    ENNReal.toReal_ofReal (mul_nonneg hK2n hI0n)]

/-- **`eq:eu-background-ibp`** with all terms bounded (source L3414–L3466). -/
theorem bg_ibp_bound (hN : 0 < N) {s b β lam C₀ Λ L α a t θ ρ c₁ : ℝ} (hs : 0 < s)
    (hb : 0 < b) (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hθ : 0 < θ) (ht : t = s + 1 - α + θ) (htd : t < ((n + 1 : ℕ) : ℝ)) (hρ : 0 < ρ)
    (hρc : ρ ≤ c₁) (hρ1 : ρ < 1) {V₀ w : (E n) → ℝ}
    (hV₀ : SmoothWell (n + 1) lam C₀ Λ V₀) (hw : SmoothBackground (n + 1) L α w)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s (β * b * s) 0
    Integrable (fun X => testF n N a f X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i)) P ∧
    |∫ X, testF n N a f X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i) ∂P| ≤
      L * Λ * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P +
        (L ^ 2 + 3 * L + 6 * L * b * s * β * (ρ ^ (α - s - 1) + 1)) * ∫ X, f X ^ 2 ∂P +
        L * PhysicalEnergy P f +
        3 * L * b * s * ρ ^ θ *
          (∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) ∂P).toReal := by
  intro P
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hcpl : 0 ≤ β * b * s := by positivity
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := (hV₀.1.sub hw.1).of_le (by norm_cast)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  obtain ⟨hIAw, hWi, hIJ, hPi, hIT4, hid⟩ :=
    bg_identity (a := a) hN hs hcpl hV₀.1 hw hf hfc
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hI0 : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  have hIA : Integrable (fun X => f X ^ 2 * softmaxMean a (radii X)) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc
      ((hf.continuous.pow 2).mul (continuous_softmaxMean hN a)) fun X hX => by simp [hfz X hX]
  have hgf := continuous_gradient_of_contDiff hf1
  have hIg : Integrable (fun X => ‖gradient f X‖ ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc (hgf.norm.pow 2)
      fun X hX => by simp [gradient_eq_zero_of_notMem_tsupport hX]
  refine ⟨hIAw, ?_⟩
  rw [hid]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set IA := ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P with hIAdef
  have hE : PhysicalEnergy P f = ∫ X, ‖gradient f X‖ ^ 2 ∂P := rfl
  have hI0n : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  set A1 := ∫ X, testF n N a f X ^ 2 * ∑ i, ⟪ParticlePosition (commonField (N := N)
      (bgField n a w) X) i, gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫ ∂P
  set A2 := ∫ X, testF n N a f X * ⟪gradient (testF n N a f) X,
      commonField (N := N) (bgField n a w) X⟫ ∂P
  set A3 := ∫ X, testF n N a f X ^ 2 * ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
      commonField (N := N) (bgField n a w) X⟫ ∂P
  set A4 := ∫ X, testF n N a f X ^ 2 * ∑ i, envH n a (ParticlePosition X i) *
      fderiv ℝ (envH n a) (ParticlePosition X i) (gradient w (ParticlePosition X i)) ∂P
  have b1 : |A1| ≤ L * Λ * IA + L ^ 2 * I0 := by
    have hbd : Integrable (fun X => L * Λ * (f X ^ 2 * softmaxMean a (radii X)) +
        L ^ 2 * f X ^ 2) P := (hIA.const_mul _).add (hI0.const_mul _)
    have := abs_integral_le_of hWi hbd fun X => bg_well_le hN hV₀ hw f X
    rwa [integral_lin2 hIA hI0] at this
  have b2 : |A2| ≤ (L / 2 + a / 2 * L) * I0 + L / 2 * PhysicalEnergy P f := by
    have hbd : Integrable (fun X => (L / 2 + a / 2 * L) * f X ^ 2 +
        L / 2 * ‖gradient f X‖ ^ 2) P := (hI0.const_mul _).add (hIg.const_mul _)
    have := abs_integral_le_of hIJ hbd fun X => by
        have h := bg_test_le hN ha0 hw (hf1.differentiable one_ne_zero) X
        have hsq : |f X| * ‖gradient f X‖ ≤ (f X ^ 2 + ‖gradient f X‖ ^ 2) / 2 := by
          have := sq_nonneg (|f X| - ‖gradient f X‖)
          have e : |f X| ^ 2 = f X ^ 2 := sq_abs _
          nlinarith
        have := mul_le_mul_of_nonneg_left hsq hL
        linarith
    rwa [integral_lin2 hI0 hIg, ← hE] at this
  have b3 := bg_pair_int hN hs hb hβ ha0 ha1 hα0 hα1 hθ ht htd hρ hρc hρ1 hV1 hw hf hfc hPi
  simp only at b3
  have b4 : |A4| ≤ a / 2 * L * I0 := by
    have := abs_integral_le_of hIT4 (hI0.const_mul (a / 2 * L)) fun X => bg_accel_le hN ha0 hw f X
    rwa [integral_const_mul] at this
  have habs : |A1 - 2 * A2 + A3 - A4| ≤ |A1| + 2 * |A2| + |A3| + |A4| := by
    have h1 := abs_sub (A1 - 2 * A2 + A3) A4
    have h2 := abs_add_le (A1 - 2 * A2) A3
    have h3 := abs_sub A1 (2 * A2)
    have h4 : |2 * A2| = 2 * |A2| := by rw [abs_mul, abs_two]
    linarith
  have ha' : a * L * I0 + a / 2 * L * I0 ≤ 2 * L * I0 := by
    have : 0 ≤ L * I0 := mul_nonneg hL hI0n
    nlinarith
  have hYr : 0 ≤ (∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) ∂P).toReal :=
    ENNReal.toReal_nonneg
  nlinarith [habs, b1, b2, b3, b4, ha']

/-- Arithmetic of the absorption in the weighted force. -/
lemma pwf_arith {nn cI Λ L b s B C K β a En I0 IA y bc ρθ : ℝ} (hnn : 0 ≤ nn) (hcI : 0 ≤ cI)
    (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hb : 0 < b) (hs : 0 < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hE : 0 ≤ En)
    (hI0 : 0 ≤ I0) (hIA : 0 ≤ IA) (hy : 0 ≤ y) (hbc : 0 < bc)
    (hab : cI * (3 * L * b * s) * ρθ ≤ bc / 2)
    (h : bc * y ≤ max (nn * cI * (2 * En + a ^ 2 / 2 * I0) + cI * Λ * (nn * I0 + a / 2 * IA) +
      cI * (L * Λ * IA + (L ^ 2 + 3 * L + 6 * L * b * s * β * K) * I0 + L * En +
        3 * L * b * s * ρθ * y) + 2 * β * b * C * I0) 0) :
    y ≤ 2 / bc * (3 * nn * cI + cI * Λ * nn + cI * Λ + 2 * B * b * C +
      cI * (L * Λ + L ^ 2 + 4 * L + 6 * L * b * s * B * K)) * (En + I0 + IA) := by
  set Kc := 3 * nn * cI + cI * Λ * nn + cI * Λ + 2 * B * b * C +
      cI * (L * Λ + L ^ 2 + 4 * L + 6 * L * b * s * B * K) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hS0 : 0 ≤ En + I0 + IA := by positivity
  -- the non-`y` part
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have t1 : nn * cI * (2 * En + a ^ 2 / 2 * I0) ≤ 2 * (nn * cI) * En + nn * cI * I0 := by
    have : nn * cI * (a ^ 2 / 2 * I0) ≤ nn * cI * I0 := by
      have h0 : 0 ≤ nn * cI := mul_nonneg hnn hcI
      have : a ^ 2 / 2 * I0 ≤ I0 := by nlinarith
      exact mul_le_mul_of_nonneg_left this h0
    nlinarith
  have t2 : cI * Λ * (nn * I0 + a / 2 * IA) ≤ cI * Λ * nn * I0 + cI * Λ * IA := by
    have h0 : 0 ≤ cI * Λ := mul_nonneg hcI hΛ
    have : a / 2 * IA ≤ IA := by nlinarith
    have := mul_le_mul_of_nonneg_left this h0
    nlinarith
  have t3 : cI * ((L ^ 2 + 3 * L + 6 * L * b * s * β * K) * I0) ≤
      cI * ((L ^ 2 + 3 * L + 6 * L * b * s * B * K) * I0) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hI0) hcI
    have : 6 * L * b * s * β * K ≤ 6 * L * b * s * B * K := by
      have h0 : 0 ≤ 6 * L * b * s := by positivity
      have := mul_le_mul_of_nonneg_left hβB h0
      exact mul_le_mul_of_nonneg_right this hK
    linarith
  have t4 : 2 * β * b * C * I0 ≤ 2 * B * b * C * I0 := by
    have h0 : 0 ≤ 2 * b * C * I0 := by positivity
    nlinarith
  have t5 : cI * (3 * L * b * s * ρθ * y) ≤ bc / 2 * y := by
    have := mul_le_mul_of_nonneg_right hab hy
    linarith
  have hQ : nn * cI * (2 * En + a ^ 2 / 2 * I0) + cI * Λ * (nn * I0 + a / 2 * IA) +
      cI * (L * Λ * IA + (L ^ 2 + 3 * L + 6 * L * b * s * β * K) * I0 + L * En +
        3 * L * b * s * ρθ * y) + 2 * β * b * C * I0 ≤ Kc * (En + I0 + IA) + bc / 2 * y := by
    have e1 : cI * (L * Λ * IA + (L ^ 2 + 3 * L + 6 * L * b * s * β * K) * I0 + L * En +
        3 * L * b * s * ρθ * y) = cI * L * Λ * IA +
          cI * ((L ^ 2 + 3 * L + 6 * L * b * s * β * K) * I0) + cI * L * En +
          cI * (3 * L * b * s * ρθ * y) := by ring
    have hcE : 0 ≤ (nn * cI + cI * Λ * nn + cI * Λ + 2 * B * b * C +
        cI * (L * Λ + L ^ 2 + 3 * L + 6 * L * b * s * B * K)) * En := by positivity
    have hcI0 : 0 ≤ (2 * nn * cI + cI * Λ + cI * (L * Λ + L)) * I0 := by positivity
    have hcIA : 0 ≤ (3 * nn * cI + cI * Λ * nn + 2 * B * b * C +
        cI * (L ^ 2 + 4 * L + 6 * L * b * s * B * K)) * IA := by positivity
    have e2 : Kc * (En + I0 + IA) =
        (2 * (nn * cI) * En + nn * cI * I0) + (cI * Λ * nn * I0 + cI * Λ * IA) +
        cI * L * Λ * IA + cI * ((L ^ 2 + 3 * L + 6 * L * b * s * B * K) * I0) + cI * L * En +
        2 * B * b * C * I0 +
        ((nn * cI + cI * Λ * nn + cI * Λ + 2 * B * b * C +
          cI * (L * Λ + L ^ 2 + 3 * L + 6 * L * b * s * B * K)) * En +
         (2 * nn * cI + cI * Λ + cI * (L * Λ + L)) * I0 +
         (3 * nn * cI + cI * Λ * nn + 2 * B * b * C +
          cI * (L ^ 2 + 4 * L + 6 * L * b * s * B * K)) * IA) := by
      rw [hKc]; ring
    rw [e1, e2]
    linarith
  have hmax : bc * y ≤ Kc * (En + I0 + IA) + bc / 2 * y :=
    h.trans (max_le hQ (by positivity))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hbc]
  linarith

end RieszPoincare.Providers.PConfining
