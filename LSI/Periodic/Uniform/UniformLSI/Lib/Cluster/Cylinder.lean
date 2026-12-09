module

public import Mathlib
public import UniformLSI.Lib.Cluster.CylBound
public import UniformLSI.Lib.CoreFact.Bridge
public import UniformLSI.Lib.GlobalPI.Basic

/-!
# Cylinder density bounds for Gibbs laws (`sec:large-cluster-moments#cylinder-bounds`)

By induction on the label set `I`: if `G` depends only on the labels in `I`, then
`∫ G w dm^N ≤ L₀^{|I|} Z ∫ G dm^N`. The step resamples one label `k ∉ I`: the one-site weight
is at most `q₊` and its normalizer at least `e^{-B q₊ M}` (`siteSigma_ge`), so the one-site
conditional density is at most `L₀ = q₊ e^{B q₊ M}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Cluster

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

/-- `G` depends only on the coordinates in `I`. -/
def DepOn (I : Finset (Fin N)) (G : Config d N → ℝ≥0∞) : Prop :=
  ∀ X X' : Config d N, (∀ i ∈ I, X i = X' i) → G X = G X'

theorem lintegral_update_gen (k : Fin N) {F : Config d N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F X ∂configHaar d N =
      ∫⁻ X, ∫⁻ z, F (Function.update X k z) ∂torusHaar d ∂configHaar d N := by
  have hmp := measurePreserving_update (d := d) k
  refine (hmp.lintegral_comp hF).symm.trans ?_
  exact lintegral_prod _ (hF.comp hmp.measurable).aemeasurable

instance instProbConfigHaar : IsProbabilityMeasure (configHaar d N) := by
  unfold configHaar; infer_instance

/-- The Gibbs weight as an extended nonnegative real. -/
def wgt (S : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (X : Config d N) : ℝ≥0∞ :=
  ENNReal.ofReal (gibbsWeight S β q X)

section Claim

variable {S : Torus d → ℝ} {β B M qp : ℝ} {q : Fin N → Torus d → ℝ}

theorem cyl_claim (hSm : Measurable S) (hS0 : ∀ x, 0 ≤ S x) (hSi : Integrable S (torusHaar d))
    (hSM : ∫ x, S x ∂torusHaar d ≤ M) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) (hqp : ∀ i z, q i z ≤ qp)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (I : Finset (Fin N)) :
    ∀ G : Config d N → ℝ≥0∞, Measurable G → DepOn I G →
      ∫⁻ X, G X * wgt S β q X ∂configHaar d N ≤
        ENNReal.ofReal (qp * Real.exp (B * qp * M)) ^ I.card *
          (∫⁻ X, wgt S β q X ∂configHaar d N) *
          ∫⁻ X, G X ∂configHaar d N := by
  set W : Config d N → ℝ≥0∞ := wgt S β q with hW
  have hWm : Measurable W :=
    (Gibbs.measurable_gibbsWeight hSm β hqm).ennreal_ofReal
  have hqp0 : ∀ i : Fin N, 0 ≤ qp := fun i => (hq0 i 0).trans (hqp i 0)
  induction I using Finset.induction_on with
  | empty =>
    intro G hGm hGd
    have hc : ∀ X, G X = G (fun _ => 0) := fun X => hGd X _ (fun i hi => absurd hi (by simp))
    simp only [Finset.card_empty, pow_zero, one_mul]
    have h1 : ∫⁻ X, G X * W X ∂configHaar d N = G (fun _ => 0) * ∫⁻ X, W X ∂configHaar d N := by
      simp_rw [hc]
      rw [lintegral_const_mul _ hWm]
    have h2 : ∫⁻ X, G X ∂configHaar d N = G (fun _ => 0) := by
      simp_rw [hc]
      simp
    rw [h1, h2, mul_comm]
  | insert k I hk ih =>
    intro G hGm hGd
    set H : Config d N → ℝ≥0∞ := fun X => ∫⁻ z, G (Function.update X k z) ∂torusHaar d with hH
    have hGu : Measurable fun p : Config d N × Torus d => G (Function.update p.1 k p.2) :=
      hGm.comp (measurable_update_pair k)
    have hHm : Measurable H := hGu.lintegral_prod_right'
    have hHd : DepOn I H := by
      intro X X' hXX'
      refine lintegral_congr fun z => hGd _ _ (fun i hi => ?_)
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp
      · have hik : i ≠ k := fun h => hk (h ▸ hi)
        rw [Function.update_of_ne hik, Function.update_of_ne hik]
        exact hXX' i hi
    have hHinv : ∀ X z', H (Function.update X k z') = H X := fun X z' =>
      hHd _ _ (fun i hi => Function.update_of_ne (by intro h; exact hk (h ▸ hi)) _ _)
    -- the one-site bound at fixed `X`
    set ω : Config d N → ℝ≥0∞ := fun X => ∫⁻ z, W (Function.update X k z) ∂torusHaar d with hω
    have hstep : ∀ X, ∫⁻ z, G (Function.update X k z) * W (Function.update X k z) ∂torusHaar d ≤
        ENNReal.ofReal (qp * Real.exp (B * qp * M)) * (H X * ω X) := by
      intro X
      have hfac : ∀ z, W (Function.update X k z) =
          ENNReal.ofReal (restW S β q k X) * ENNReal.ofReal (siteWtO S β q X k z) := by
        intro z
        simp only [hW, wgt]
        rw [gibbsWeight_update_ord, ENNReal.ofReal_mul]
        exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => hq0 j _)
      have hsm : Measurable fun z => ENNReal.ofReal (siteWtO S β q X k z) :=
        (measurable_siteWtO hSm hqm X k).ennreal_ofReal
      set R := ENNReal.ofReal (restW S β q k X) with hR
      set σ := ∫⁻ z, ENNReal.ofReal (siteWtO S β q X k z) ∂torusHaar d with hσ
      have hσge := siteSigma_ge hSm hS0 hSi hSM hβ hβB hqm hq0 hqp hq1 X k
      have hsle : ∀ z, ENNReal.ofReal (siteWtO S β q X k z) ≤
          ENNReal.ofReal (qp * Real.exp (B * qp * M)) * σ := by
        intro z
        refine (ENNReal.ofReal_le_ofReal (siteWtO_le hS0 hβ hq0 hqp X k z)).trans ?_
        have : qp = qp * Real.exp (B * qp * M) * Real.exp (-(B * qp * M)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        calc ENNReal.ofReal qp
            = ENNReal.ofReal (qp * Real.exp (B * qp * M)) *
                ENNReal.ofReal (Real.exp (-(B * qp * M))) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (hqp0 k) (Real.exp_pos _).le), ← this]
          _ ≤ _ := mul_le_mul_right hσge _
      have hωe : ω X = R * σ := by
        simp only [hω, hfac]
        rw [lintegral_const_mul _ hsm]
      have hHe : H X = ∫⁻ z, G (Function.update X k z) ∂torusHaar d := rfl
      calc ∫⁻ z, G (Function.update X k z) * W (Function.update X k z) ∂torusHaar d
          ≤ ∫⁻ z, G (Function.update X k z) *
              (R * (ENNReal.ofReal (qp * Real.exp (B * qp * M)) * σ)) ∂torusHaar d := by
            refine lintegral_mono fun z => ?_
            rw [hfac z]
            exact mul_le_mul_right (mul_le_mul_right (hsle z) _) _
        _ = ENNReal.ofReal (qp * Real.exp (B * qp * M)) * (H X * ω X) := by
            have hGz : Measurable fun z => G (Function.update X k z) :=
              hGu.comp measurable_prodMk_left
            rw [lintegral_mul_const _ hGz]
            rw [hHe, hωe]
            ring
    -- assemble
    have h1 : ∫⁻ X, G X * W X ∂configHaar d N ≤
        ENNReal.ofReal (qp * Real.exp (B * qp * M)) * ∫⁻ X, H X * ω X ∂configHaar d N := by
      rw [lintegral_update_gen k (F := fun X => G X * W X) (hGm.mul hWm), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun X => hstep X
    have h2 : ∫⁻ X, H X * ω X ∂configHaar d N = ∫⁻ X, H X * W X ∂configHaar d N := by
      rw [lintegral_update_gen k (F := fun X => H X * W X) (hHm.mul hWm)]
      refine lintegral_congr fun X => ?_
      simp only [hHinv]
      have hWz : Measurable fun z => W (Function.update X k z) :=
        hWm.comp (measurable_update X (a := k))
      rw [lintegral_const_mul _ hWz]
    have h3 : ∫⁻ X, H X ∂configHaar d N = ∫⁻ X, G X ∂configHaar d N :=
      (lintegral_update_gen k hGm).symm
    have h4 : ∫⁻ X, H X * W X ∂configHaar d N ≤
        ENNReal.ofReal (qp * Real.exp (B * qp * M)) ^ I.card *
          (∫⁻ X, W X ∂configHaar d N) * ∫⁻ X, H X ∂configHaar d N := ih H hHm hHd
    rw [h3] at h4
    calc ∫⁻ X, G X * W X ∂configHaar d N
        ≤ ENNReal.ofReal (qp * Real.exp (B * qp * M)) * ∫⁻ X, H X * ω X ∂configHaar d N := h1
      _ = ENNReal.ofReal (qp * Real.exp (B * qp * M)) * ∫⁻ X, H X * W X ∂configHaar d N := by
          rw [h2]
      _ ≤ ENNReal.ofReal (qp * Real.exp (B * qp * M)) *
            (ENNReal.ofReal (qp * Real.exp (B * qp * M)) ^ I.card *
              (∫⁻ X, W X ∂configHaar d N) * ∫⁻ X, G X ∂configHaar d N) :=
          mul_le_mul_right h4 _
      _ = _ := by
          rw [Finset.card_insert_of_notMem hk, pow_succ]
          ring

end Claim

section Final

variable {S : Torus d → ℝ} {β B M qp : ℝ} {q : Fin N → Torus d → ℝ}

/-- Cylinder bounds for pointwise-bounded references. -/
theorem cylinder_pt (hSm : Measurable S) (hS0 : ∀ x, 0 ≤ S x) (hSi : Integrable S (torusHaar d))
    (hSM : ∫ x, S x ∂torusHaar d ≤ M) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) (hqp0 : 0 ≤ qp)
    (hqp : ∀ i z, q i z ≤ qp) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    MarginalBound (qp * Real.exp (B * qp * M)) (repLaw S β q) := by
  intro I
  refine Measure.le_iff.2 fun A hA => ?_
  set r : Config d N → (I → Torus d) := fun X i => X i with hr
  have hrm : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
  have mp : MeasurePreserving r (configHaar d N) (Measure.pi fun _ : I => torusHaar d) := by
    have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => torusHaar d) (· ∈ I)
    have h2 := MeasurePreserving.comp measurePreserving_fst h
    have e1 : r = Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Torus d)
        (· ∈ I)) := by
      funext X i; rfl
    rw [e1]
    convert h2 using 1 <;> first | rfl | (congr 1; exact Subsingleton.elim _ _)
  have hAm : MeasurableSet (r ⁻¹' A) := hrm hA
  have hZ := Zp_pos (N := N) hSm hS0 hβ hqm hq0 hqp hq1
  have hb := bm_gibbsWeight (N := N) hSm hS0 hβ hqm hq0 hqp
  have hWm : Measurable (wgt S β q) := (Gibbs.measurable_gibbsWeight hSm β hqm).ennreal_ofReal
  have hZe : ∫⁻ X, wgt S β q X ∂configHaar d N = ENNReal.ofReal (Zp S β q) := by
    rw [Zp, ofReal_integral_eq_lintegral_ofReal hb.integrable
      (Eventually.of_forall fun X => gibbsWeight_nonneg hq0 X)]
    rfl
  set G : Config d N → ℝ≥0∞ := (r ⁻¹' A).indicator (fun _ => 1) with hG
  have hGm : Measurable G := measurable_const.indicator hAm
  have hGd : DepOn I G := by
    intro X X' hXX'
    have hr' : r X = r X' := funext fun i => hXX' i i.2
    have e : X ∈ r ⁻¹' A ↔ X' ∈ r ⁻¹' A := by simp only [Set.mem_preimage, hr']
    by_cases hX : X ∈ r ⁻¹' A
    · rw [hG, Set.indicator_of_mem hX, Set.indicator_of_mem (e.1 hX)]
    · rw [hG, Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h => hX (e.2 h))]
  have hclaim := cyl_claim hSm hS0 hSi hSM hβ hβB hqm hq0 hqp hq1 I G hGm hGd
  rw [Measure.map_apply hrm hA, repLaw, withDensity_apply _ hAm]
  have hrw : ∫⁻ X in r ⁻¹' A, ENNReal.ofReal (gibbsWeight S β q X / Zp S β q) ∂configHaar d N =
      (ENNReal.ofReal (Zp S β q))⁻¹ * ∫⁻ X, G X * wgt S β q X ∂configHaar d N := by
    have hZ0' : ENNReal.ofReal (Zp S β q) ≠ 0 := (ENNReal.ofReal_pos.2 hZ).ne'
    rw [← lintegral_indicator hAm, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0')]
    refine lintegral_congr fun X => ?_
    by_cases hX : X ∈ r ⁻¹' A
    · simp only [Set.indicator_of_mem hX, hG, wgt, one_mul]
      rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]
    · simp [Set.indicator_of_notMem hX, hG]
  rw [Zp] at hrw
  show _ ≤ (ENNReal.ofReal ((qp * Real.exp (B * qp * M)) ^ I.card) •
    Measure.pi fun _ : I => torusHaar d) A
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_pow (mul_nonneg hqp0 (Real.exp_pos _).le)]
  have hG1 : ∫⁻ X, G X ∂configHaar d N = Measure.pi (fun _ : I => torusHaar d) A := by
    rw [hG, lintegral_indicator_const hAm, one_mul]
    exact mp.measure_preimage hA.nullMeasurableSet
  rw [hrw, ← hG1]
  rw [hZe] at hclaim
  have hZ0 : ENNReal.ofReal (Zp S β q) ≠ 0 := (ENNReal.ofReal_pos.2 hZ).ne'
  calc (ENNReal.ofReal (Zp S β q))⁻¹ * ∫⁻ X, G X * wgt S β q X ∂configHaar d N
      ≤ (ENNReal.ofReal (Zp S β q))⁻¹ *
          (ENNReal.ofReal (qp * Real.exp (B * qp * M)) ^ I.card * ENNReal.ofReal (Zp S β q) *
            ∫⁻ X, G X ∂configHaar d N) := mul_le_mul_right hclaim _
    _ = ENNReal.ofReal (qp * Real.exp (B * qp * M)) ^ I.card * ∫⁻ X, G X ∂configHaar d N := by
        rw [mul_right_comm, mul_comm, mul_assoc, ENNReal.mul_inv_cancel hZ0 ENNReal.ofReal_ne_top,
          mul_one]

end Final

/-- Cylinder bounds (`sec:large-cluster-moments#cylinder-bounds`): the `I`-marginal of the
replica law is dominated by `L^{|I|}` times the product Haar measure on `I`, with
`L = q₊ e^{B q₊ M}`. -/
theorem cylinder_bounds {d N : ℕ} (S : Torus d → ℝ) (hSm : Measurable S) (hS0 : ∀ x, 0 ≤ S x)
    (hSi : Integrable S (torusHaar d)) (M : ℝ) (hSM : ∫ x, S x ∂torusHaar d ≤ M)
    (β B : ℝ) (hβ : 0 ≤ β) (hβB : β ≤ B) (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (qp : ℝ) (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ qp)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    MarginalBound (qp * Real.exp (B * qp * M)) (repLaw S β q) := by
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  obtain ⟨q', hq'm, hq'0, hq'p, hae, hq'1⟩ := UniformLSI.Lib.CoreFact.clamp_facts q hqm qp hqb hq1
  rw [UniformLSI.Lib.GlobalPI.repLaw_congr_ae S β hae]
  have h := cylinder_pt hSm hS0 hSi hSM hβ hβB hq'm hq'0 (le_max_right qp 0) hq'p hq'1
  by_cases hqp0 : 0 ≤ qp
  · rwa [max_eq_left hqp0] at h
  · have hN : IsEmpty (Fin N) := by
      refine ⟨fun i => ?_⟩
      obtain ⟨x, hx⟩ := (hqb i).exists
      exact hqp0 (hx.1.trans hx.2)
    intro I
    have hI : I.card = 0 := by
      rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty I
    have := h I
    simpa [hI] using this

end

end UniformLSI.Lib.Cluster

end
