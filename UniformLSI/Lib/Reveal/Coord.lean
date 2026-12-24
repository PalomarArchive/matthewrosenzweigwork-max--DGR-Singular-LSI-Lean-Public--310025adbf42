module

public import Mathlib
public import UniformLSI.Lib.Reveal.Info

/-!
# Coordinate marginal entropies and the pair inequality for the set function `A ↦ H(S_A | P_A)`

`mEnt S P B = KL(S∘π_B ‖ P∘π_B)` where `π_B` keeps the coordinates in `B` (others frozen to a
default point).  `pair_ineq`: for `i ≠ j ∉ A`,
`(1-δ)((h(A∪i)-h(A)) + (h(A∪j)-h(A))) ≤ h(A∪{i,j}) - h(A)` (chain rule + pair lemma + `PairBound`).
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

section Coord

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
  [∀ i, Nonempty (X i)]

/-- A fixed default point. -/
noncomputable def dflt (X : Fin k → Type*) [∀ i, Nonempty (X i)] : ∀ i, X i :=
  fun i => Classical.arbitrary (X i)

/-- Keep the coordinates in `B`, freeze the others at the default point. -/
noncomputable def projCoord (B : Finset (Fin k)) (x : ∀ i, X i) : ∀ i, X i :=
  fun i => if i ∈ B then x i else dflt X i

/-- Restriction to the coordinates in `A`. -/
def restrictA (A : Finset (Fin k)) (x : ∀ i, X i) : ∀ i : {i // i ∈ A}, X i := fun a => x a

omit [∀ i, StandardBorelSpace (X i)] in
lemma measurable_projCoord (B : Finset (Fin k)) : Measurable (projCoord (X := X) B) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ B
  · simp only [projCoord, hi, ↓reduceIte]; exact measurable_pi_apply i
  · simp only [projCoord, hi, ↓reduceIte]; exact measurable_const

omit [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)] in
lemma measurable_restrictA (A : Finset (Fin k)) : Measurable (restrictA (X := X) A) :=
  Measurable.of_eval fun a => measurable_pi_apply (a : Fin k)

/-- Relative entropy of the `B`-marginal. -/
noncomputable def mEnt (S P : Measure (∀ i, X i)) (B : Finset (Fin k)) : ℝ≥0∞ :=
  klDiv (S.map (projCoord B)) (P.map (projCoord B))

omit [∀ i, StandardBorelSpace (X i)] in
lemma klDiv_restrict_eq (S P : Measure (∀ i, X i)) [IsFiniteMeasure S] [IsFiniteMeasure P]
    (A : Finset (Fin k)) :
    klDiv (S.map (restrictA A)) (P.map (restrictA A)) = mEnt S P A := by
  refine klDiv_map_eq_of_factor S P (measurable_restrictA A) (measurable_projCoord A)
    (ξ := restrictA A) (measurable_restrictA A)
    (ξ' := fun a i => if h : i ∈ A then a ⟨i, h⟩ else dflt X i) ?_ ?_ ?_
  · refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ A
    · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [h, ↓reduceDIte]; exact measurable_const
  · intro x; funext a; simp [restrictA, projCoord, a.2]
  · intro x; funext i
    by_cases h : i ∈ A <;> simp [projCoord, restrictA, h]

omit [∀ i, StandardBorelSpace (X i)] in
lemma klDiv_psi1_eq (S P : Measure (∀ i, X i)) [IsFiniteMeasure S] [IsFiniteMeasure P]
    (A : Finset (Fin k)) (i : Fin k) :
    klDiv (S.map fun x => (restrictA A x, x i)) (P.map fun x => (restrictA A x, x i)) =
      mEnt S P (insert i A) := by
  refine klDiv_map_eq_of_factor S P (u := fun x => (restrictA A x, x i)) (v := projCoord (insert i A))
    ((measurable_restrictA A).prodMk (measurable_pi_apply i)) (measurable_projCoord _)
    (ξ := fun y => (restrictA A y, y i))
    ((measurable_restrictA A).prodMk (measurable_pi_apply i))
    (ξ' := fun p l => if h : l ∈ A then p.1 ⟨l, h⟩ else Function.update (dflt X) i p.2 l) ?_ ?_ ?_
  · refine Measurable.of_eval fun l => ?_
    by_cases h : l ∈ A
    · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply l).comp ((measurable_update (dflt X)).comp measurable_snd)
  · intro x
    refine Prod.ext ?_ ?_
    · funext a; simp [restrictA, projCoord, a.2]
    · simp [projCoord]
  · intro x; funext l
    by_cases h : l ∈ A
    · simp [projCoord, restrictA, h]
    · by_cases hli : l = i
      · subst hli; simp [projCoord, h]
      · simp [projCoord, h, hli]

omit [∀ i, StandardBorelSpace (X i)] in
lemma klDiv_psi2_eq (S P : Measure (∀ i, X i)) [IsFiniteMeasure S] [IsFiniteMeasure P]
    (A : Finset (Fin k)) (i j : Fin k) :
    klDiv (S.map fun x => (restrictA A x, (x i, x j)))
        (P.map fun x => (restrictA A x, (x i, x j))) =
      mEnt S P (insert i (insert j A)) := by
  refine klDiv_map_eq_of_factor S P (u := fun x => (restrictA A x, (x i, x j)))
    (v := projCoord (insert i (insert j A)))
    ((measurable_restrictA A).prodMk ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
    (measurable_projCoord _)
    (ξ := fun y => (restrictA A y, (y i, y j)))
    ((measurable_restrictA A).prodMk ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
    (ξ' := fun p l => if h : l ∈ A then p.1 ⟨l, h⟩ else
      Function.update (Function.update (dflt X) i p.2.1) j p.2.2 l) ?_ ?_ ?_
  · refine Measurable.of_eval fun l => ?_
    by_cases h : l ∈ A
    · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      have h1 : Measurable fun p : (∀ a : {a // a ∈ A}, X a) × (X i × X j) =>
          Function.update (dflt X) i p.2.1 :=
        (measurable_update (dflt X)).comp (measurable_fst.comp measurable_snd)
      have h2 : Measurable fun p : (∀ a : {a // a ∈ A}, X a) × (X i × X j) =>
          (Function.update (dflt X) i p.2.1, p.2.2) := h1.prodMk (measurable_snd.comp measurable_snd)
      exact (measurable_pi_apply l).comp ((measurable_update' (a := j)).comp h2)
  · intro x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a; simp [restrictA, projCoord, a.2]
    · simp [projCoord]
    · simp [projCoord]
  · intro x; funext l
    by_cases h : l ∈ A
    · simp [projCoord, restrictA, h]
    · by_cases hlj : l = j
      · subst hlj; simp [projCoord, h]
      · by_cases hli : l = i
        · subst hli; simp [projCoord, h, hlj]
        · simp [projCoord, h, hli, hlj]

end Coord

end UniformLSI.Lib.Reveal
