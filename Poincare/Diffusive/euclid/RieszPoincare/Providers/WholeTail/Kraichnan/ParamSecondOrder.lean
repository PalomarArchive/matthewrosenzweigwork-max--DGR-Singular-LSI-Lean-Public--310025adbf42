import RieszPoincare.Providers.WholeTail.Kraichnan.ParamPartial
import RieszPoincare.Providers.EuclidIBP.SecondOrderGeneric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The parameter-integrated second-order identity (item (2) of the Kraichnan route)

For a jointly `C²` family `Y_k(X) = F(k,X)` (`k ∈ K`), a compact parameter set `S`, a `C²` weight
`σ` and a `C¹` compactly supported `h`, the σ-form identity of
`RieszPoincare.EuclidIBP.weighted_second_order` holds for each `k`, all three integrands are
jointly integrable on `(vol|_S) ⊗ μ` (jointly continuous, vanishing off `S × tsupport h`), and
`∫_X ∫_{k∈S} L = ∫_X ∫_{k∈S} R₁ − ∫_X ∫_{k∈S} R₂`.
-/

open MeasureTheory Set Filter Topology Function
open RieszPoincare.EuclidIBP

namespace RieszPoincare.WholeTail.Kraichnan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "E" => EuclideanSpace ℝ ι
local notation "Kp" => EuclideanSpace ℝ κ

/-- Joint integrability of a continuous function vanishing off `K × T`, on `(μK|_S) ⊗ μ`. -/
lemma integrable_prod_of_continuous {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {S : Set Kp} (hS : IsCompact S) {T : Set E} (hT : IsCompact T) {Φ : Kp × E → ℝ}
    (hΦ : Continuous Φ) (hvan : ∀ p : Kp × E, p.2 ∉ T → Φ p = 0) :
    Integrable Φ ((volume.restrict S).prod μ) := by
  have hrestr : (volume.restrict S).prod μ = ((volume : Measure Kp).prod μ).restrict (S ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hrestr]
  have hon : IntegrableOn Φ (S ×ˢ T) ((volume : Measure Kp).prod μ) :=
    hΦ.continuousOn.integrableOn_compact (hS.prod hT)
  refine hon.of_forall_diff_eq_zero (hS.isClosed.measurableSet.prod MeasurableSet.univ) ?_
  rintro ⟨k, X⟩ ⟨⟨_, _⟩, hn⟩
  refine hvan _ fun hX => hn ⟨?_, hX⟩
  assumption

/-- The jointly `C¹` map `(k,X) ↦ D_{Y_k} σ (X)`. -/
lemma contDiff_dDσ {σ : E → ℝ} (hσ : ContDiff ℝ 2 σ) {F : Kp × E → E} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : Kp × E => fderiv ℝ σ p.2 (F p)) :=
  ((hσ.fderiv_right (m := 1) le_rfl).comp contDiff_snd).clm_apply (hF.of_le one_le_two)

/-- The jointly `C¹` map `(k,X) ↦ div Y_k (X)`. -/
lemma contDiff_cdivP {F : Kp × E → E} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : Kp × E => ∑ j, (partialX F p (EuclideanSpace.single j 1)) j) := by
  have h1 : ContDiff ℝ 1 (partialX F) := contDiff_partialX (m := 1) (hF.of_le (by norm_num))
  exact ContDiff.sum fun j _ => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    (h1.clm_apply contDiff_const)

/-- **Parameter-integrated second-order identity.** -/
theorem param_second_order {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set Kp} (hS : IsCompact S)
    {σ h : E → ℝ} (hσ : ContDiff ℝ 2 σ) (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    {F : Kp × E → E} (hF : ContDiff ℝ 2 F) :
    let Y : Kp → E → E := fun k X => F (k, X)
    let L : Kp → E → ℝ := fun k X => σ X ^ 2 * h X ^ 2 * dD (cdiv (Y k)) (Y k) X -
      h X ^ 2 * (2 * dD σ (Y k) X ^ 2 - 2 * σ X * dD (dD σ (Y k)) (Y k) X)
    let R₁ : Kp → E → ℝ := fun k X => σ X ^ 2 * dD h (Y k) X ^ 2
    let R₂ : Kp → E → ℝ := fun k X =>
      (σ X * dD h (Y k) X + h X * (σ X * cdiv (Y k) X + 2 * dD σ (Y k) X)) ^ 2
    Integrable (uncurry L) ((volume.restrict S).prod μ) ∧
    Integrable (uncurry R₁) ((volume.restrict S).prod μ) ∧
    Integrable (uncurry R₂) ((volume.restrict S).prod μ) ∧
    ∫ X, (∫ k in S, L k X) ∂μ = ∫ X, (∫ k in S, R₁ k X) ∂μ - ∫ X, (∫ k in S, R₂ k X) ∂μ := by
  intro Y L R₁ R₂
  have hfz : ∀ X, X ∉ tsupport h → h X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  -- joint continuity of the building blocks
  have hFc : Continuous F := hF.continuous
  set g1 : Kp × E → ℝ := fun p => fderiv ℝ σ p.2 (F p)
  have hg1 : ContDiff ℝ 1 g1 := contDiff_dDσ hσ hF
  set g2 : Kp × E → ℝ := fun p => ∑ j, (partialX F p (EuclideanSpace.single j 1)) j
  have hg2 : ContDiff ℝ 1 g2 := contDiff_cdivP hF
  have hYdiff : ∀ k, Differentiable ℝ (Y k) := fun k =>
    (hF.differentiable (by norm_num)).comp ((differentiable_const k).prodMk differentiable_id)
  have hcdiv : ∀ k X, cdiv (Y k) X = g2 (k, X) := fun k X => rfl
  have hdσ : ∀ k X, dD σ (Y k) X = g1 (k, X) := fun k X => rfl
  have hddσ : ∀ k X, dD (dD σ (Y k)) (Y k) X = partialX g1 (k, X) (F (k, X)) := fun k X => rfl
  have hdcdiv : ∀ k X, dD (cdiv (Y k)) (Y k) X = partialX g2 (k, X) (F (k, X)) := fun k X => rfl
  have hdh : ∀ k X, dD h (Y k) X = fderiv ℝ h X (F (k, X)) := fun k X => rfl
  have cP1 : Continuous fun p : Kp × E => partialX g1 p (F p) :=
    (continuous_partialX hg1).clm_apply hFc
  have cP2 : Continuous fun p : Kp × E => partialX g2 p (F p) :=
    (continuous_partialX hg2).clm_apply hFc
  have cDh : Continuous fun p : Kp × E => fderiv ℝ h p.2 (F p) :=
    ((hh.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply hFc
  have cσ : Continuous fun p : Kp × E => σ p.2 := hσ.continuous.comp continuous_snd
  have ch : Continuous fun p : Kp × E => h p.2 := hh.continuous.comp continuous_snd
  have hT := hhc.isCompact
  have hdh0 : ∀ X, X ∉ tsupport h → ∀ v, fderiv ℝ h X v = 0 := fun X hX v => by
    rw [fderiv_eq_zero_of_notMem_tsupport hX]; rfl
  have iL : Integrable (uncurry L) ((volume.restrict S).prod μ) := by
    refine integrable_prod_of_continuous hS hT ?_ ?_
    · have : uncurry L = fun p : Kp × E => σ p.2 ^ 2 * h p.2 ^ 2 * partialX g2 p (F p) -
          h p.2 ^ 2 * (2 * g1 p ^ 2 - 2 * σ p.2 * partialX g1 p (F p)) := by
        funext p; simp only [uncurry, L, hdcdiv, hdσ, hddσ]
      rw [this]
      exact ((cσ.pow 2).mul (ch.pow 2) |>.mul cP2).sub ((ch.pow 2).mul
        ((continuous_const.mul (hg1.continuous.pow 2)).sub
          ((continuous_const.mul cσ).mul cP1)))
    · intro p hp; simp [uncurry, L, hfz p.2 hp]
  have iR₁ : Integrable (uncurry R₁) ((volume.restrict S).prod μ) := by
    refine integrable_prod_of_continuous hS hT ?_ ?_
    · have : uncurry R₁ = fun p : Kp × E => σ p.2 ^ 2 * fderiv ℝ h p.2 (F p) ^ 2 := by
        funext p; simp only [uncurry, R₁, hdh]
      rw [this]; exact (cσ.pow 2).mul (cDh.pow 2)
    · intro p hp; simp [uncurry, R₁, dD, hdh0 p.2 hp]
  have iR₂ : Integrable (uncurry R₂) ((volume.restrict S).prod μ) := by
    refine integrable_prod_of_continuous hS hT ?_ ?_
    · have : uncurry R₂ = fun p : Kp × E => (σ p.2 * fderiv ℝ h p.2 (F p) +
          h p.2 * (σ p.2 * g2 p + 2 * g1 p)) ^ 2 := by
        funext p; simp only [uncurry, R₂, hdh, hcdiv, hdσ]
      rw [this]
      exact ((cσ.mul cDh).add (ch.mul ((cσ.mul hg2.continuous).add
        (continuous_const.mul hg1.continuous)))).pow 2
    · intro p hp; simp [uncurry, R₂, dD, hdh0 p.2 hp, hfz p.2 hp]
  refine ⟨iL, iR₁, iR₂, ?_⟩
  -- per-k identity, integrated over k ∈ S, then swapped
  have hk : ∀ k, ∫ X, L k X ∂μ = ∫ X, R₁ k X ∂μ - ∫ X, R₂ k X ∂μ := by
    intro k
    have hYk : ContDiff ℝ 2 (Y k) := hF.comp (contDiff_const.prodMk contDiff_id)
    exact (weighted_second_order (μ := μ) hσ hh hhc hYk).2.2.2
  rw [← integral_integral_swap iL, ← integral_integral_swap iR₁, ← integral_integral_swap iR₂]
  simp_rw [hk]
  exact integral_sub iR₁.integral_prod_left iR₂.integral_prod_left

end RieszPoincare.WholeTail.Kraichnan
