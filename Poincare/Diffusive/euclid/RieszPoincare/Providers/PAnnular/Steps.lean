import RieszPoincare.Providers.PFixedScale.Interfaces
import RieszPoincare.Providers.EuclidFourier.HighFreq

set_option autoImplicit false

/-!
# Lane (b) of `cor:Rperturb`'s fixed-scale exclusion: step Props and assembly

Target: the integrated, frozen `PFixedScale.PAnnularRegularityStmt`
(`cor:Rperturb#annular-macro-regularity`, source L3522–L3530, with
`pr:macroeu#fourier-regularity` L2658–L2707).

INTERNAL PROVIDER PROPS (no frozen counterpart, distinct names):
* `PAnnularShearStep` — the finite-`N` annular straight-shear bound for the perturbed well
  `V₀ − w` (L3522–L3528, "applying the same integration-by-parts formula to the annular
  shears"): the `V₀`-part as in `pr:macroeu#annular-shear-bound` (`D²V₀ ≤ Λ`), the `w`-part
  (`∑_{m,c} ∫_{A_R} D_w² w`, no Hessian bound on `w`) through `eq:eu-background-ibp`, whose
  pair term is left as the explicit global-shear moment `β E[f² ∑_{i≠j}|xᵢ−xⱼ|^{-t₀}]`.
* `PAnnularLimitStep` — the diagonal cutoff and Fourier argument of `sec:macroeu`
  (L2658–L2707) "with these two explicit bounds" (L3528–L3530): eventual bounds
  `E[f² ∑ negT] ≤ N² B₀` (uniform in `R ≥ 1`) and `E[f² ∑_{i≠j}|z|^{-t₀}] ≤ N² B₁` give the
  regularity of every subsequential law limit.

`pAnnularRegularity_of_steps : PAnnularShearStep → PAnnularLimitStep →
PAnnularRegularityStmt` derives both explicit bounds from the `SeqShearMoment` premise.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PAnnular

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier
open RieszPoincare.Providers.Rperturb RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.PFixedScale RieszPoincare.EuclidLimReg

/-- **Finite-`N` perturbed annular shear bound** (L3522–L3528).  For
`max(s, s+1−α) < t₀ < d` there is `C` such that for `N ≥ 2`, `β ∈ [0,B]`, normalised smooth
wells `V₀` and backgrounds `w`, smooth compactly supported `f` and `R ≥ 1`, under
`P = macroLaw … (V₀ − w)`:
`β b E[f² ∑_{i≠j} negT_R] ≤ C (N² (E f² + ℰ f) + β E[f² ∑_{i≠j}|xᵢ−xⱼ|^{-t₀}])`. -/
def PAnnularShearStep : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ), RperturbParams d s b lam Lam C₀ L α → 0 ≤ B →
  ∀ t₀ : ℝ, max s (s + 1 - α) < t₀ → t₀ < d →
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V₀ w : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V₀ → V₀ 0 = 0 →
    SmoothBackground d L α w → w 0 = 0 →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ R : ℝ, 1 ≤ R →
    Integrable (fun X => f X ^ 2 * pairNegT s R X) (macroLaw d N s b β (pertWell V₀ w)) ∧
    β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂(macroLaw d N s b β (pertWell V₀ w)) ≤
      C * ((N : ℝ) ^ 2 * (∫ X, f X ^ 2 ∂(macroLaw d N s b β (pertWell V₀ w)) +
          PhysicalEnergy (macroLaw d N s b β (pertWell V₀ w)) f) +
        β * ∫ X, f X ^ 2 * distinctPairSum t₀ X ∂(macroLaw d N s b β (pertWell V₀ w)))

/-- **Limit step** (L2658–L2707 run with the two explicit bounds of L3528–L3530): eventual
annular bounds `E[f_k² ∑ negT_R] ≤ N_k² B₀` (all `R ≥ 1`) and moment bounds
`E[f_k² ∑_{i≠j}|z|^{-t₀}] ≤ N_k² B₁` (`s < t₀ < d`) imply, at `β > 0`, that every
subsequential law limit is carried by absolutely continuous `μ` with finite mean `t₁`-energy
for some `s < t₁ < d` and finite high-frequency energy. -/
def PAnnularLimitStep : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (V₀ : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    PMacroSetting d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f → 0 < β →
  ∀ t₀ : ℝ, s < t₀ → t₀ < d → ∀ B₀ B₁ : ℝ,
    (∀ᶠ k in atTop, ∀ R : ℝ, 1 ≤ R →
      Integrable (fun X => f k X ^ 2 * pairNegT s R X)
        (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) ∧
      ∫ X, f k X ^ 2 * pairNegT s R X ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)))
        ≤ (N k : ℝ) ^ 2 * B₀) →
    (∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X)
        ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) ≤
      ENNReal.ofReal ((N k : ℝ) ^ 2 * B₁)) →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => pTestLaw d s b N βs V₀s ws f (σ k)) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume ∧
    (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ (μ : Measure (OneParticle d)) < ⊤) ∧
    highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤

/-- Arithmetic: `βₖ b X ≤ M`, `M ≥ 0`, `β/2 < βₖ` give `X ≤ 2M/(βb)`. -/
lemma le_of_mul_le_half {β βk b X M : ℝ} (hβ : 0 < β) (hb : 0 < b) (hk : β / 2 < βk)
    (hM : 0 ≤ M) (h : βk * b * X ≤ M) : X ≤ 2 * M / (β * b) := by
  have hβk : 0 < βk := by linarith
  rw [le_div_iff₀ (by positivity)]
  by_cases hX : X ≤ 0
  · have : 0 ≤ 2 * M := by positivity
    nlinarith [mul_pos hβ hb]
  · push Not at hX
    have h1 : β / 2 * b * X ≤ βk * b * X := by
      have := mul_lt_mul_of_pos_right hk (mul_pos hb hX); nlinarith
    nlinarith

/-- **Assembly of lane (b).** -/
theorem pAnnularRegularity_of_steps (hA : PAnnularShearStep) (hB : PAnnularLimitStep) :
    PAnnularRegularityStmt := by
  intro d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hβ hmom σ hσ Θ hΘ hlaw
  obtain ⟨t₀, Cm, ht1, ht2, hm⟩ := hmom
  have hset' := hset
  obtain ⟨hP, hN, hβB, hβlim, hW, hfs, hfc, hf1, hE⟩ := hset'
  obtain ⟨hV₀s, hws, -⟩ := hW
  have hb : 0 < b := hP.1.2.2.2.1
  have hB0 : 0 ≤ B := (hβB 0).1.trans (hβB 0).2
  have hst : s < t₀ := lt_of_le_of_lt (le_max_left _ _) ht1
  obtain ⟨CA, hCA⟩ := hA d s b B lam Lam C₀ L α hP hB0 t₀ ht1 ht2
  -- eventual properties
  have hev : ∀ᶠ k in atTop, 2 ≤ N k ∧ β / 2 < βs k ∧
      PhysicalEnergy (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) (f k) ≤ 1 := by
    have e1 : ∀ᶠ k in atTop, 2 ≤ N k := eventually_atTop.2 ⟨2, fun k hk => le_trans hk (hN.id_le k)⟩
    have e2 : ∀ᶠ k in atTop, β / 2 < βs k := hβlim.eventually (lt_mem_nhds (by linarith))
    have e3 : ∀ᶠ k in atTop,
        PhysicalEnergy (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) (f k) ≤ 1 :=
      hE.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [e1, e2, e3] with k h1 h2 h3 using ⟨h1, h2, h3⟩
  set C' : ℝ := 2 * max Cm 0 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set B₁ : ℝ := 2 * C' / β with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  -- the moment bound in `N²B₁` form
  have hdps : ∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X)
      ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) ≤
      ENNReal.ofReal ((N k : ℝ) ^ 2 * B₁) := by
    filter_upwards [hev] with k ⟨hk2, hkβ, hkE⟩
    have hEn : 0 ≤ PhysicalEnergy (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) (f k) :=
      integral_nonneg fun X => sq_nonneg _
    have h := hm k
    rw [hf1 k] at h
    have h' := h.trans (ENNReal.ofReal_le_ofReal (show Cm * (1 + PhysicalEnergy
        (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) (f k)) ≤ C' by
      calc Cm * _ ≤ max Cm 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ max Cm 0 * 2 := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        _ = C' := by rw [hC']; ring))
    exact dps_aux hβ hkβ hC'0 (by omega) h'
  -- the annular bound in `N²B₀` form
  set M : ℝ := max CA 0 * (2 + B * B₁) with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (le_max_right _ _) (by positivity)
  set B₀ : ℝ := 2 * M / (β * b) with hB₀
  have hneg : ∀ᶠ k in atTop, ∀ R : ℝ, 1 ≤ R →
      Integrable (fun X => f k X ^ 2 * pairNegT s R X)
        (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) ∧
      ∫ X, f k X ^ 2 * pairNegT s R X ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)))
        ≤ (N k : ℝ) ^ 2 * B₀ := by
    filter_upwards [hev, hdps] with k ⟨hk2, hkβ, hkE⟩ hkd R hR
    set P := macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)) with hPdef
    have hEn : 0 ≤ PhysicalEnergy P (f k) := integral_nonneg fun X => sq_nonneg _
    obtain ⟨hI, hbd⟩ := hCA (N k) hk2 (βs k) (hβB k).1 (hβB k).2 (V₀s k) (ws k) (hV₀s k).1
      (hV₀s k).2 (hws k).1 (hws k).2 (f k) (hfs k) (hfc k) R hR
    refine ⟨hI, ?_⟩
    rw [hf1 k] at hbd
    -- real moment bound
    have hdm : AEStronglyMeasurable (fun X => f k X ^ 2 * distinctPairSum (d := d) t₀ X) P :=
      (((hfs k).continuous.measurable.pow_const 2).mul
        (measurable_distinctPairSum t₀)).aestronglyMeasurable
    have hdnn : ∀ X, 0 ≤ f k X ^ 2 * distinctPairSum (d := d) t₀ X := fun X =>
      mul_nonneg (sq_nonneg _) (distinctPairSum_nonneg t₀ X)
    have hdR : ∫ X, f k X ^ 2 * distinctPairSum t₀ X ∂P ≤ (N k : ℝ) ^ 2 * B₁ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdnn) hdm]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hkd
    have hdR0 : 0 ≤ ∫ X, f k X ^ 2 * distinctPairSum t₀ X ∂P := integral_nonneg hdnn
    have hN0 : (0 : ℝ) ≤ (N k : ℝ) ^ 2 := by positivity
    have hβk0 : 0 ≤ βs k := (hβB k).1
    have hY : (N k : ℝ) ^ 2 * (1 + PhysicalEnergy P (f k)) +
        βs k * ∫ X, f k X ^ 2 * distinctPairSum t₀ X ∂P ≤ (N k : ℝ) ^ 2 * (2 + B * B₁) := by
      have h1 : βs k * ∫ X, f k X ^ 2 * distinctPairSum t₀ X ∂P ≤ B * ((N k : ℝ) ^ 2 * B₁) :=
        mul_le_mul (hβB k).2 hdR hdR0 hB0
      nlinarith
    have hY0 : 0 ≤ (N k : ℝ) ^ 2 * (1 + PhysicalEnergy P (f k)) +
        βs k * ∫ X, f k X ^ 2 * distinctPairSum t₀ X ∂P := by positivity
    have hbd' : βs k * b * ∫ X, f k X ^ 2 * pairNegT s R X ∂P ≤ (N k : ℝ) ^ 2 * M := by
      refine hbd.trans ?_
      calc CA * _ ≤ max CA 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hY0
        _ ≤ max CA 0 * ((N k : ℝ) ^ 2 * (2 + B * B₁)) :=
          mul_le_mul_of_nonneg_left hY (le_max_right _ _)
        _ = (N k : ℝ) ^ 2 * M := by rw [hMdef]; ring
    have := le_of_mul_le_half hβ hb hkβ (by positivity) hbd'
    calc ∫ X, f k X ^ 2 * pairNegT s R X ∂P ≤ 2 * ((N k : ℝ) ^ 2 * M) / (β * b) := this
      _ = (N k : ℝ) ^ 2 * B₀ := by rw [hB₀]; ring
  exact hB d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hβ t₀ hst ht2 B₀ B₁ hneg hdps
    σ hσ Θ hΘ hlaw

end RieszPoincare.Providers.PAnnular
