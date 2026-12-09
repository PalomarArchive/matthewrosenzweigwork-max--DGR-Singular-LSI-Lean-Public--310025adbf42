module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt

/-!
# Definitions for the random-revelation proposition

`splitEquiv`, `splitMeasure`, `condLaw`, `pairLaw`, `PairBound`, `condEnt`
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

open UniformLSI

section Reveal

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
  [∀ i, Nonempty (X i)]

abbrev splitEquiv (A : Finset (Fin k)) :
    (∀ i, X i) ≃ᵐ (∀ i : {i // i ∈ A}, X i) × (∀ i : {i // i ∉ A}, X i) :=
  MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ A)

noncomputable abbrev splitMeasure (P : Measure (∀ i, X i)) (A : Finset (Fin k)) :=
  P.map (splitEquiv A)

noncomputable abbrev condLaw (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] (A : Finset (Fin k)) :
    Kernel (∀ i : {i // i ∈ A}, X i) (∀ i : {i // i ∉ A}, X i) :=
  (splitMeasure P A).condKernel

noncomputable def pairLaw (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] (A : Finset (Fin k))
    (xA : ∀ i : {i // i ∈ A}, X i) (i j : Fin k) (hi : i ∉ A) (hj : j ∉ A) : Measure (X i × X j) :=
  (condLaw P A xA).map fun y => (y ⟨i, hi⟩, y ⟨j, hj⟩)

def PairBound (δ : ℝ) (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] : Prop :=
  ∀ A : Finset (Fin k), ∀ᵐ xA ∂(splitMeasure P A).fst, ∀ (i j : Fin k) (hi : i ∉ A) (hj : j ∉ A),
    i ≠ j → pairLaw P A xA i j hi hj ≤
      ENNReal.ofReal (1 + δ) • (pairLaw P A xA i j hi hj).fst.prod (pairLaw P A xA i j hi hj).snd

noncomputable def condEnt (P : Measure (∀ i, X i)) [IsProbabilityMeasure P]
    (F : (∀ i, X i) → ℝ≥0) (hF : Measurable F) (A : Finset (Fin k))
    (xA : ∀ i : {i // i ∈ A}, X i) : ℝ≥0∞ :=
  entropyExt (condLaw P A xA) (fun y => F ((splitEquiv A).symm (xA, y)))
    (hF.comp ((splitEquiv A).symm.measurable.comp measurable_prodMk_left)).aemeasurable

end Reveal

end UniformLSI.Lib.Reveal
