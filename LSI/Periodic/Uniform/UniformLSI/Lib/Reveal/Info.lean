module

public import Mathlib
public import UniformLSI.Lib.Chain.KlChain
public import UniformLSI.Lib.Reveal.Defs

/-!
# Relative entropy of coordinate marginals

* `klDiv_map_eq_of_factor`: relative entropy of two maps that determine each other agree.
* `bridge`: chain rule for `(id × g)`-images through `condKernel` (a.e. uniqueness of
  disintegrations).
* coordinate projections `projCoord B` and the identifications of the relevant marginal entropies
  with `klDiv (S.map (projCoord B)) (P.map (projCoord B))`.
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

section Abstract

lemma klDiv_map_eq_of_factor {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] (S P : Measure Ω) [IsFiniteMeasure S] [IsFiniteMeasure P] {u : Ω → U} {v : Ω → V} (hu : Measurable u)
    (hv : Measurable v) {ξ : V → U} (hξ : Measurable ξ) {ξ' : U → V} (hξ' : Measurable ξ')
    (h1 : ∀ x, u x = ξ (v x)) (h2 : ∀ x, v x = ξ' (u x)) :
    klDiv (S.map u) (P.map u) = klDiv (S.map v) (P.map v) := by
  have e1 : u = ξ ∘ v := funext h1
  have e2 : v = ξ' ∘ u := funext h2
  apply le_antisymm
  · have a : S.map u = (S.map v).map ξ := by rw [Measure.map_map hξ hv, e1]
    have b : P.map u = (P.map v).map ξ := by rw [Measure.map_map hξ hv, e1]
    rw [a, b]; exact klDiv_map_le _ _ hξ
  · have a : S.map v = (S.map u).map ξ' := by rw [Measure.map_map hξ' hu, e2]
    have b : P.map v = (P.map u).map ξ' := by rw [Measure.map_map hξ' hu, e2]
    rw [a, b]; exact klDiv_map_le _ _ hξ'

lemma klDiv_map_equiv {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] (e : Ω ≃ᵐ U)
    (S P : Measure Ω) [IsFiniteMeasure S] [IsFiniteMeasure P] : klDiv (S.map e) (P.map e) = klDiv S P := by
  have := klDiv_map_eq_of_factor S P (u := e) (v := (id : Ω → Ω)) e.measurable measurable_id
    (ξ := e) e.measurable (ξ' := e.symm) e.symm.measurable (fun x => rfl)
    (fun x => by simp)
  simpa using this

/-- Chain rule for the image under `id × g`. -/
theorem bridge {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (S P : Measure (X × Y)) [IsProbabilityMeasure S] [IsProbabilityMeasure P] (hSP : S ≪ P)
    {g : Y → W} (hg : Measurable g) :
    klDiv (S.map (Prod.map id g)) (P.map (Prod.map id g)) =
      klDiv S.fst P.fst +
        ∫⁻ x, klDiv ((S.condKernel x).map g) ((P.condKernel x).map g) ∂S.fst := by
  have hgg : Measurable (Prod.map (id : X → X) g) := measurable_id.prodMap hg
  have hfst : ∀ Q : Measure (X × Y), (Q.map (Prod.map id g)).fst = Q.fst := fun Q => by
    show (Q.map (Prod.map id g)).map Prod.fst = Q.map Prod.fst
    rw [Measure.map_map measurable_fst hgg]; rfl
  have hker : ∀ (Q : Measure (X × Y)) [IsProbabilityMeasure Q],
      ∀ᵐ x ∂Q.fst, (Q.condKernel x).map g = ((Q.map (Prod.map id g)).condKernel x) := by
    intro Q _
    have := eq_condKernel_of_measure_eq_compProd (ρ := Q.map (Prod.map id g))
      (Q.condKernel.map g) (by
        have hdis : Q.fst ⊗ₘ Q.condKernel = Q := Measure.disintegrate Q Q.condKernel
        rw [hfst, Measure.compProd_map hg, hdis])
    rw [hfst] at this
    filter_upwards [this] with x hx
    rw [← hx, Kernel.map_apply _ hg]
  rw [Chain.klDiv_chain, hfst, hfst]
  congr 1
  have hS := hker S
  have hP := hker P
  have hP' : ∀ᵐ x ∂S.fst, (P.condKernel x).map g = ((P.map (Prod.map id g)).condKernel x) :=
    (hSP.map measurable_fst).ae_le hP
  refine lintegral_congr_ae ?_
  filter_upwards [hS, hP'] with x h1 h2
  rw [h1, h2]

end Abstract

end UniformLSI.Lib.Reveal
