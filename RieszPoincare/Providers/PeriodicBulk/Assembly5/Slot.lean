module

/-
One-tag integration tools for `prop:periodic-bulk#local-block-gradient` (App. A, L4835–L4847).

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `ofReal_integral_le`: `ofReal (∫ f) ≤ ∫⁻ ofReal f` for `f ≥ 0` (no integrability needed);
* `lintegral_tagLaw_eq`, `measurable_lintegral_tagLaw`: `X ↦ ∫⁻ G(X, z) dν_{X_{-i}}(z)` is
  measurable for measurable `G` (item (ii): measurability of the integrated cell doubles);
* `slot_symm` (L4843–L4846, "the second endpoint integral over `Q` uses `ν_Y(Q) μ_i`"): for `R`
  measurable and not depending on `x_i`, and `B` measurable,
  `∫ R 1_B(x_i) ∫_B G(X^{i→z}) dν_Y(z) dP = ∫ R 1_B(x_i) ν_Y(B) G(X) dP`; both sides equal
  `∫ R ν_Y(B) ∫_B G(X^{i→z}) dν_Y(z) dP` by `lintegral_canonicalLaw_slot`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.Geometry

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for `f ≥ 0`. -/
lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf x)]

variable {d N : ℕ}

section Tag

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (hqm : Measurable q) (β : ℝ)

include hgm hqm in
lemma lintegral_tagLaw_eq (i : Fin N) (X : Configuration d N)
    (F : UnitAddTorus (Fin d) → ℝ≥0∞) :
    ∫⁻ x, F x ∂(tagLaw g q β i X) =
      ∫⁻ x, ENNReal.ofReal (tagWeight g q β i X x / ∫ y, tagWeight g q β i X y) * F x := by
  have hTm := measurable_tagWeight g q hgm hqm β i
  simp only [tagLaw, NormalizedTilt]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (ENNReal.measurable_ofReal.comp ((hTm.comp (measurable_const.prodMk measurable_id)).div_const _))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _

include hgm hqm in
/-- `X ↦ ∫⁻ G(X, z) dν_{X_{-i}}(z)` is measurable. -/
lemma measurable_lintegral_tagLaw (i : Fin N)
    {G : Configuration d N × UnitAddTorus (Fin d) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun X : Configuration d N => ∫⁻ z, G (X, z) ∂(tagLaw g q β i X) := by
  have hTm := measurable_tagWeight g q hgm hqm β i
  have hZtm := measurable_tagZ g q hgm hqm β i
  have : (fun X : Configuration d N => ∫⁻ z, G (X, z) ∂(tagLaw g q β i X)) = fun X =>
      ∫⁻ z, ENNReal.ofReal (tagWeight g q β i X z / ∫ y, tagWeight g q β i X y) * G (X, z) :=
    funext fun X => lintegral_tagLaw_eq g q hgm hqm β i X _
  rw [this]
  exact Measurable.lintegral_prod_right' (f := fun p : Configuration d N × UnitAddTorus (Fin d) =>
    ENNReal.ofReal (tagWeight g q β i p.1 p.2 / ∫ y, tagWeight g q β i p.1 y) * G p)
    ((ENNReal.measurable_ofReal.comp (hTm.div (hZtm.comp measurable_fst))).mul hG)

end Tag

section Symm

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (hg : ∀ x, g (-x) = g x)
  (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
  (hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d)))) (hq1 : 0 < ∫ x, q x)
  (β : ℝ) (hβ : 0 ≤ β)

include hgm hg hc hgl hqm hq0 hqi hq1 hβ in
/-- **Slot symmetry** (L4843–L4846). -/
theorem slot_symm (i : Fin N) {R : Configuration d N → ℝ≥0∞} (hR : Measurable R)
    (hRi : ∀ X y, R (Function.update X i y) = R X) {B : Set (UnitAddTorus (Fin d))}
    (hB : MeasurableSet B) {G : Configuration d N → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, {X : Configuration d N | X i ∈ B}.indicator
        (fun X => R X * ∫⁻ z in B, G (Function.update X i z) ∂(tagLaw g q β i X)) X
        ∂(CanonicalLaw g q β) =
      ∫⁻ X, {X : Configuration d N | X i ∈ B}.indicator
        (fun X => R X * tagLaw g q β i X B * G X) X ∂(CanonicalLaw g q β) := by
  have hEm : MeasurableSet {X : Configuration d N | X i ∈ B} := (measurable_pi_apply i) hB
  set Φ : Configuration d N → ℝ≥0∞ := fun X => ∫⁻ z in B, G (Function.update X i z)
    ∂(tagLaw g q β i X) with hΦ
  have hΦm : Measurable Φ := by
    have h := measurable_lintegral_tagLaw g q hgm hqm β i
      (G := fun p : Configuration d N × UnitAddTorus (Fin d) =>
        B.indicator (fun z => G (Function.update p.1 i z)) p.2)
      ((hG.comp measurable_update').indicator (hB.preimage measurable_snd))
    convert h using 1
    funext X
    simp only [hΦ]
    rw [lintegral_indicator hB]
  have hνm : Measurable fun X : Configuration d N => tagLaw g q β i X B := by
    have h := measurable_lintegral_tagLaw g q hgm hqm β i
      (G := fun p : Configuration d N × UnitAddTorus (Fin d) => B.indicator (fun _ => 1) p.2)
      (measurable_const.indicator (hB.preimage measurable_snd))
    convert h using 1
    funext X
    simp only
    rw [lintegral_indicator hB, setLIntegral_one]
  have hΦi : ∀ X y, Φ (Function.update X i y) = Φ X := by
    intro X y
    simp only [hΦ, tagLaw_update, Function.update_idem]
  have hνi : ∀ X y, tagLaw g q β i (Function.update X i y) B = tagLaw g q β i X B := by
    intro X y; rw [tagLaw_update]
  have key : ∀ (H : Configuration d N → ℝ≥0∞), Measurable H →
      (∀ X y, H (Function.update X i y) = H X) →
      ∫⁻ X, {X : Configuration d N | X i ∈ B}.indicator H X ∂(CanonicalLaw g q β) =
        ∫⁻ X, H X * tagLaw g q β i X B ∂(CanonicalLaw g q β) := by
    intro H hH hHi
    rw [lintegral_canonicalLaw_slot g q hgm hg c hc hgl hqm hq0 hqi hq1 β hβ i _
      (hH.indicator hEm)]
    refine lintegral_congr fun X => ?_
    have : (fun x => {X : Configuration d N | X i ∈ B}.indicator H (Function.update X i x)) =
        B.indicator fun _ => H X := by
      funext x
      by_cases hx : x ∈ B <;> simp [Set.indicator, hx, hHi]
    rw [this, lintegral_indicator_const hB, mul_comm]
  refine (key (fun X => R X * Φ X) (hR.mul hΦm) (fun X y => by rw [hRi, hΦi])).trans ?_
  refine Eq.symm ((lintegral_canonicalLaw_slot g q hgm hg c hc hgl hqm hq0 hqi hq1 β hβ i _
      (((hR.mul hνm).mul hG).indicator hEm)).trans ?_)
  refine lintegral_congr fun X => ?_
  calc ∫⁻ x, _ ∂(tagLaw g q β i X) = ∫⁻ x, B.indicator
        (fun x => R X * tagLaw g q β i X B * G (Function.update X i x)) x ∂(tagLaw g q β i X) :=
        lintegral_congr fun x => by by_cases hx : x ∈ B <;> simp [Set.indicator, hx, hRi, hνi]
    _ = R X * Φ X * tagLaw g q β i X B := by
        rw [lintegral_indicator hB, lintegral_const_mul (R X * tagLaw g q β i X B)
          (f := fun a => G (Function.update X i a)) (hG.comp (measurable_update X)), hΦ]
        ring

end Symm

end RieszPoincare.Providers.PeriodicBulk.Assembly5
