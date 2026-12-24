module

/-
Integration of `eq:periodic-bulk-grid` against `P_{-i}` (App. A, L4835–L4836, item (ii)).

> Integrate `eq:periodic-bulk-grid` over admissible exteriors with the original marginal
> `P_{-i}(dY)`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `measurable_lintegral_tagLaw'`: parametrised measurability of `a ↦ ∫⁻ G(a, z) dν_{π a}(z)`;
* `cellLD`: the lintegral form `∫⁻_C ∫⁻_{C'} |f(X^{i→x}) - f(X^{i→z})|² dν_Y dν_Y` of a cell
  double integral, measurable in `X` (`measurable_cellLD`), dominating the Bochner `cellDouble`
  (`ofReal_cellDouble_le`);
* `cellPsi B X = ∫⁻_B |f(X) - f(X^{i→z})|² dν_Y(z)`;
* `slot_cell`: for `R` measurable and not depending on `x_i`,
  `∫ R · cellLD C C' dP = ∫_{x_i ∈ C} R · cellPsi C' dP` (the tag variable `x` of the first cell
  becomes the actual position `x_i`; `lintegral_canonicalLaw_slot`);
* `gibbsWeight_le`, `norm_sq_coordinateGradient`: elementary facts used in the assembly.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.Select

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly4

variable {d N : ℕ}

section Tag

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (hqm : Measurable q) (β : ℝ)

include hgm hqm in
/-- Parametrised measurability of one-tag integrals. -/
lemma measurable_lintegral_tagLaw' {α : Type*} [MeasurableSpace α] (i : Fin N)
    {π : α → Configuration d N} (hπ : Measurable π)
    {G : α × UnitAddTorus (Fin d) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun a : α => ∫⁻ z, G (a, z) ∂(tagLaw g q β i (π a)) := by
  have hTm := measurable_tagWeight g q hgm hqm β i
  have hZtm := measurable_tagZ g q hgm hqm β i
  have : (fun a : α => ∫⁻ z, G (a, z) ∂(tagLaw g q β i (π a))) = fun a =>
      ∫⁻ z, ENNReal.ofReal (tagWeight g q β i (π a) z / ∫ y, tagWeight g q β i (π a) y) *
        G (a, z) :=
    funext fun a => lintegral_tagLaw_eq g q hgm hqm β i (π a) _
  rw [this]
  have hT' : Measurable fun p : α × UnitAddTorus (Fin d) => tagWeight g q β i (π p.1) p.2 :=
    hTm.comp ((hπ.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.lintegral_prod_right' (f := fun p : α × UnitAddTorus (Fin d) =>
    ENNReal.ofReal (tagWeight g q β i (π p.1) p.2 / ∫ y, tagWeight g q β i (π p.1) y) * G p)
    ((ENNReal.measurable_ofReal.comp (hT'.div ((hZtm.comp hπ).comp measurable_fst))).mul hG)

/-- The lintegral cell double integral. -/
noncomputable def cellLD (i : Fin N) (f : Configuration d N → ℝ) (C C' : Set (UnitAddTorus (Fin d)))
    (X : Configuration d N) : ℝ≥0∞ :=
  ∫⁻ x in C, ∫⁻ z in C', ENNReal.ofReal ((f (Function.update X i x) - f (Function.update X i z)) ^ 2)
    ∂(tagLaw g q β i X) ∂(tagLaw g q β i X)

/-- `∫⁻_B |f(X) - f(X^{i→z})|² dν_Y(z)`. -/
noncomputable def cellPsi (i : Fin N) (f : Configuration d N → ℝ) (B : Set (UnitAddTorus (Fin d)))
    (X : Configuration d N) : ℝ≥0∞ :=
  ∫⁻ z in B, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2) ∂(tagLaw g q β i X)

include hgm hqm in
lemma measurable_cellLD (i : Fin N) {f : Configuration d N → ℝ} (hf : Measurable f)
    {C C' : Set (UnitAddTorus (Fin d))} (hC : MeasurableSet C) (hC' : MeasurableSet C') :
    Measurable (cellLD g q β i f C C') := by
  have hin : Measurable fun p : Configuration d N × UnitAddTorus (Fin d) =>
      ∫⁻ z, C'.indicator (fun z => ENNReal.ofReal
        ((f (Function.update p.1 i p.2) - f (Function.update p.1 i z)) ^ 2)) z
        ∂(tagLaw g q β i p.1) := by
    refine measurable_lintegral_tagLaw' g q hgm hqm β i measurable_fst
      (G := fun pz : (Configuration d N × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) =>
        C'.indicator (fun z => ENNReal.ofReal
          ((f (Function.update pz.1.1 i pz.1.2) - f (Function.update pz.1.1 i z)) ^ 2)) pz.2) ?_
    refine Measurable.indicator ?_ (hC'.preimage measurable_snd)
    refine Measurable.ennreal_ofReal (Measurable.pow_const (Measurable.sub ?_ ?_) 2)
    · exact hf.comp (measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst)))
    · exact hf.comp (measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))
  have hout := measurable_lintegral_tagLaw g q hgm hqm β i
    (G := fun p : Configuration d N × UnitAddTorus (Fin d) => C.indicator (fun x =>
      ∫⁻ z, C'.indicator (fun z => ENNReal.ofReal
        ((f (Function.update p.1 i x) - f (Function.update p.1 i z)) ^ 2)) z
        ∂(tagLaw g q β i p.1)) p.2) (hin.indicator (hC.preimage measurable_snd))
  convert hout using 1
  funext X
  simp only [cellLD]
  rw [lintegral_indicator hC]
  refine setLIntegral_congr_fun hC fun x _ => ?_
  rw [lintegral_indicator hC']

include hgm hqm in
lemma measurable_cellPsi (i : Fin N) {f : Configuration d N → ℝ} (hf : Measurable f)
    {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) :
    Measurable (cellPsi g q β i f B) := by
  have h := measurable_lintegral_tagLaw g q hgm hqm β i
    (G := fun p : Configuration d N × UnitAddTorus (Fin d) =>
      B.indicator (fun z => ENNReal.ofReal ((f p.1 - f (Function.update p.1 i z)) ^ 2)) p.2)
    ((((hf.comp measurable_fst).sub (hf.comp measurable_update')).pow_const 2).ennreal_ofReal.indicator
      (hB.preimage measurable_snd))
  convert h using 1
  funext X
  simp only [cellPsi]
  rw [lintegral_indicator hB]

end Tag

/-- `ofReal` of a Bochner cell double integral is at most its lintegral form. -/
lemma ofReal_cellDouble_le {Ω : Type*} [MeasurableSpace Ω] {d' : ℕ} (ν : Measure Ω)
    (π : Ω → (Fin d' → ℕ)) (φ : Ω → ℝ) (κ κ' : Fin d' → ℕ) :
    ENNReal.ofReal (cellDouble ν π φ κ κ') ≤
      ∫⁻ x in π ⁻¹' {κ}, ∫⁻ z in π ⁻¹' {κ'}, ENNReal.ofReal ((φ x - φ z) ^ 2) ∂ν ∂ν := by
  unfold cellDouble
  refine (ofReal_integral_le _ fun x => integral_nonneg fun z => sq_nonneg _).trans ?_
  exact lintegral_mono fun x => ofReal_integral_le _ fun z => sq_nonneg _

lemma cellDouble_nonneg {Ω : Type*} [MeasurableSpace Ω] {d' : ℕ} (ν : Measure Ω)
    (π : Ω → (Fin d' → ℕ)) (φ : Ω → ℝ) (κ κ' : Fin d' → ℕ) : 0 ≤ cellDouble ν π φ κ κ' :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

section Slot

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (hg : ∀ x, g (-x) = g x)
  (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
  (hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d)))) (hq1 : 0 < ∫ x, q x)
  (β : ℝ) (hβ : 0 ≤ β)

include hgm hg hc hgl hqm hq0 hqi hq1 hβ in
/-- **Integrated cell doubles** (L4835–L4836). -/
theorem slot_cell (i : Fin N) {A : Set (Configuration d N)} (hA : MeasurableSet A)
    (hAi : ∀ X y, Function.update X i y ∈ A ↔ X ∈ A) {f : Configuration d N → ℝ}
    (hf : Measurable f) {C C' : Set (UnitAddTorus (Fin d))} (hC : MeasurableSet C)
    (hC' : MeasurableSet C') :
    ∫⁻ X, A.indicator (cellLD g q β i f C C') X ∂(CanonicalLaw g q β) =
      ∫⁻ X, (A ∩ {X | X i ∈ C}).indicator (cellPsi g q β i f C') X ∂(CanonicalLaw g q β) := by
  have hBm : MeasurableSet {X : Configuration d N | X i ∈ C} := (measurable_pi_apply i) hC
  rw [lintegral_canonicalLaw_slot g q hgm hg c hc hgl hqm hq0 hqi hq1 β hβ i _
    ((measurable_cellPsi g q hgm hqm β i hf hC').indicator (hA.inter hBm))]
  refine lintegral_congr fun X => ?_
  by_cases hX : X ∈ A
  · rw [Set.indicator_of_mem hX]
    have e : ∀ x, (A ∩ {X | X i ∈ C}).indicator (cellPsi g q β i f C') (Function.update X i x) =
        C.indicator (fun x => ∫⁻ z in C', ENNReal.ofReal
          ((f (Function.update X i x) - f (Function.update X i z)) ^ 2) ∂(tagLaw g q β i X)) x := by
      intro x
      by_cases hx : x ∈ C
      · rw [Set.indicator_of_mem (show Function.update X i x ∈ A ∩ {X | X i ∈ C} from
          ⟨(hAi X x).2 hX, by simpa using hx⟩), Set.indicator_of_mem hx]
        simp only [cellPsi, tagLaw_update, Function.update_idem]
      · rw [Set.indicator_of_notMem (fun h => hx (by simpa using h.2)), Set.indicator_of_notMem hx]
    rw [lintegral_congr e, lintegral_indicator hC]
    rfl
  · rw [Set.indicator_of_notMem hX]
    have e : ∀ x, (A ∩ {X | X i ∈ C}).indicator (cellPsi g q β i f C') (Function.update X i x) = 0 :=
      fun x => Set.indicator_of_notMem (fun h => hX ((hAi X x).1 h.1)) _
    rw [lintegral_congr e, lintegral_zero]

end Slot

/-- The Gibbs weight is bounded above. -/
lemma gibbsWeight_le (g q : UnitAddTorus (Fin d) → ℝ) {c : ℝ} (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x)
    {qh : ℝ} (hq : ∀ x, 0 ≤ q x ∧ q x ≤ qh) {β : ℝ} (hβ : 0 ≤ β) (X : Configuration d N) :
    GibbsWeight g q β X ≤ Real.exp (β * c * N) * qh ^ N := by
  have hA := RieszPoincare.Providers.TorusKernel.pairEnergy_lower g c hc hgl X
  have h1 : Real.exp (-β * PairEnergy g X) ≤ Real.exp (β * c * N) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hA hβ]
  have h2 : ProductDensity q X ≤ qh ^ N := by
    calc ProductDensity q X ≤ ∏ _i : Fin N, qh :=
          Finset.prod_le_prod₀ (fun i _ => (hq _).1) fun i _ => (hq _).2
      _ = qh ^ N := by simp
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => (hq _).1) (Real.exp_pos _).le

lemma norm_sq_coordinateGradient (f : Configuration d N → ℝ) (X : Configuration d N) :
    ‖CoordinateGradient f X‖ ^ 2 = ∑ k, ∑ a, (CoordinateGradient f X (k, a)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

end RieszPoincare.Providers.PeriodicBulk.Assembly5
