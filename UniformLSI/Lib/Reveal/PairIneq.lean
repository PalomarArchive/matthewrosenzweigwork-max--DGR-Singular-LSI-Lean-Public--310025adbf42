module

public import Mathlib
public import UniformLSI.Lib.Reveal.Coord
public import UniformLSI.Lib.Reveal.Pair

/-!
# The pair inequality for the set function `B ↦ H(S_B | P_B)`

`pair_ineq`: chain rule (`bridge`) + common pair lemma + the `PairBound` premise.
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

section PairIneq

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
  [∀ i, Nonempty (X i)]

omit [∀ i, StandardBorelSpace (X i)] in
lemma mEnt_empty (S P : Measure (∀ i, X i)) [IsProbabilityMeasure S] [IsProbabilityMeasure P] :
    mEnt S P ∅ = 0 := by
  have h : projCoord (X := X) ∅ = fun _ => dflt X := by
    funext x i; simp [projCoord]
  unfold mEnt
  rw [h, Measure.map_const, Measure.map_const]
  simp [klDiv_self]

omit [∀ i, StandardBorelSpace (X i)] in
lemma mEnt_univ (S P : Measure (∀ i, X i)) : mEnt S P Finset.univ = klDiv S P := by
  have h : projCoord (X := X) Finset.univ = id := by
    funext x i; simp [projCoord]
  unfold mEnt
  rw [h, Measure.map_id, Measure.map_id]

omit [∀ i, StandardBorelSpace (X i)] in
lemma mEnt_le (S P : Measure (∀ i, X i)) [IsFiniteMeasure S] [IsFiniteMeasure P]
    (B : Finset (Fin k)) : mEnt S P B ≤ klDiv S P :=
  klDiv_map_le S P (measurable_projCoord B)

theorem pair_ineq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (P : Measure (∀ i, X i))
    [IsProbabilityMeasure P] (hP : PairBound δ P) (S : Measure (∀ i, X i))
    [IsProbabilityMeasure S] (hSP : S ≪ P) (hfin : klDiv S P ≠ ⊤) (A : Finset (Fin k))
    (i j : Fin k) (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) :
    (1 - δ) * (((mEnt S P (insert i A)).toReal - (mEnt S P A).toReal) +
      ((mEnt S P (insert j A)).toReal - (mEnt S P A).toReal)) ≤
      (mEnt S P (insert i (insert j A))).toReal - (mEnt S P A).toReal := by
  set e := splitEquiv (X := X) A with he
  set Ss : Measure _ := S.map e with hSs_def
  set Ps : Measure _ := P.map e with hPs_def
  have hSs : Ss ≪ Ps := hSP.map e.measurable
  set gi : (∀ l : {l // l ∉ A}, X l) → X i := fun y => y ⟨i, hi⟩ with hgi
  set gj : (∀ l : {l // l ∉ A}, X l) → X j := fun y => y ⟨j, hj⟩ with hgj
  set gij : (∀ l : {l // l ∉ A}, X l) → X i × X j := fun y => (y ⟨i, hi⟩, y ⟨j, hj⟩) with hgij
  have mgi : Measurable gi := measurable_pi_apply _
  have mgj : Measurable gj := measurable_pi_apply _
  have mgij : Measurable gij := mgi.prodMk mgj
  have B_i := bridge Ss Ps hSs mgi
  have B_j := bridge Ss Ps hSs mgj
  have B_ij := bridge Ss Ps hSs mgij
  -- identify the left-hand sides
  have eA : ∀ Q : Measure (∀ i, X i), (Q.map e).fst = Q.map (restrictA A) := fun Q => by
    show (Q.map e).map Prod.fst = Q.map (restrictA A)
    rw [Measure.map_map measurable_fst e.measurable]; rfl
  have eHA : klDiv Ss.fst Ps.fst = mEnt S P A := by
    rw [hSs_def, hPs_def, eA, eA, klDiv_restrict_eq]
  have eMi : ∀ Q : Measure (∀ i, X i), (Q.map e).map (Prod.map id gi) =
      Q.map fun x => (restrictA A x, x i) := fun Q => by
    rw [Measure.map_map (measurable_id.prodMap mgi) e.measurable]; rfl
  have eMj : ∀ Q : Measure (∀ i, X i), (Q.map e).map (Prod.map id gj) =
      Q.map fun x => (restrictA A x, x j) := fun Q => by
    rw [Measure.map_map (measurable_id.prodMap mgj) e.measurable]; rfl
  have eMij : ∀ Q : Measure (∀ i, X i), (Q.map e).map (Prod.map id gij) =
      Q.map fun x => (restrictA A x, (x i, x j)) := fun Q => by
    rw [Measure.map_map (measurable_id.prodMap mgij) e.measurable]; rfl
  have L_i : klDiv (Ss.map (Prod.map id gi)) (Ps.map (Prod.map id gi)) = mEnt S P (insert i A) := by
    rw [hSs_def, hPs_def, eMi, eMi, klDiv_psi1_eq]
  have L_j : klDiv (Ss.map (Prod.map id gj)) (Ps.map (Prod.map id gj)) = mEnt S P (insert j A) := by
    rw [hSs_def, hPs_def, eMj, eMj, klDiv_psi1_eq]
  have L_ij : klDiv (Ss.map (Prod.map id gij)) (Ps.map (Prod.map id gij)) =
      mEnt S P (insert i (insert j A)) := by
    rw [hSs_def, hPs_def, eMij, eMij, klDiv_psi2_eq]
  rw [L_i, eHA] at B_i
  rw [L_j, eHA] at B_j
  rw [L_ij, eHA] at B_ij
  set Ii := ∫⁻ x, klDiv ((Ss.condKernel x).map gi) ((Ps.condKernel x).map gi) ∂Ss.fst with hIi
  set Ij := ∫⁻ x, klDiv ((Ss.condKernel x).map gj) ((Ps.condKernel x).map gj) ∂Ss.fst with hIj
  set Iij := ∫⁻ x, klDiv ((Ss.condKernel x).map gij) ((Ps.condKernel x).map gij) ∂Ss.fst with hIij
  -- pointwise pair inequality
  have hpt : ∀ᵐ x ∂Ss.fst,
      klDiv ((Ss.condKernel x).map gi) ((Ps.condKernel x).map gi) +
        klDiv ((Ss.condKernel x).map gj) ((Ps.condKernel x).map gj) ≤
      ENNReal.ofReal (1 / (1 - δ)) *
        klDiv ((Ss.condKernel x).map gij) ((Ps.condKernel x).map gij) := by
    have h1 : ∀ᵐ x ∂Ss.fst, ∀ (i j : Fin k) (hi : i ∉ A) (hj : j ∉ A), i ≠ j →
        pairLaw P A x i j hi hj ≤ ENNReal.ofReal (1 + δ) •
          (pairLaw P A x i j hi hj).fst.prod (pairLaw P A x i j hi hj).snd :=
      (hSs.map measurable_fst).ae_le (hP A)
    filter_upwards [h1] with x hx
    have hb := hx i j hi hj hij
    have hprob : IsProbabilityMeasure (pairLaw P A x i j hi hj) := by
      unfold pairLaw; infer_instance
    have key := pair_entropy_le hδ0 hδ1 (pairLaw P A x i j hi hj) ((Ss.condKernel x).map gij) hb
    have e1 : ((Ss.condKernel x).map gij).fst = (Ss.condKernel x).map gi :=
      Measure.fst_map_prodMk mgi mgj
    have e2 : ((Ss.condKernel x).map gij).snd = (Ss.condKernel x).map gj :=
      Measure.snd_map_prodMk mgi mgj
    have e3 : (pairLaw P A x i j hi hj).fst = (Ps.condKernel x).map gi :=
      Measure.fst_map_prodMk mgi mgj
    have e4 : (pairLaw P A x i j hi hj).snd = (Ps.condKernel x).map gj :=
      Measure.snd_map_prodMk mgi mgj
    rw [e1, e2, e3, e4] at key
    exact key
  have hint : Ii + Ij ≤ ENNReal.ofReal (1 / (1 - δ)) * Iij :=
    calc Ii + Ij ≤ ∫⁻ x, (klDiv ((Ss.condKernel x).map gi) ((Ps.condKernel x).map gi) +
          klDiv ((Ss.condKernel x).map gj) ((Ps.condKernel x).map gj)) ∂Ss.fst :=
          le_lintegral_add _ _
      _ ≤ ∫⁻ x, ENNReal.ofReal (1 / (1 - δ)) *
          klDiv ((Ss.condKernel x).map gij) ((Ps.condKernel x).map gij) ∂Ss.fst :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (1 / (1 - δ)) * Iij :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- finiteness
  have hfA : mEnt S P A ≠ ⊤ := ne_top_of_le_ne_top hfin (mEnt_le S P A)
  have hfi : mEnt S P (insert i A) ≠ ⊤ := ne_top_of_le_ne_top hfin (mEnt_le S P _)
  have hfj : mEnt S P (insert j A) ≠ ⊤ := ne_top_of_le_ne_top hfin (mEnt_le S P _)
  have hfij : mEnt S P (insert i (insert j A)) ≠ ⊤ := ne_top_of_le_ne_top hfin (mEnt_le S P _)
  have fIi : Ii ≠ ⊤ := fun h => hfi (by rw [B_i, h]; simp)
  have fIj : Ij ≠ ⊤ := fun h => hfj (by rw [B_j, h]; simp)
  have fIij : Iij ≠ ⊤ := fun h => hfij (by rw [B_ij, h]; simp)
  have rI : (mEnt S P (insert i A)).toReal - (mEnt S P A).toReal = Ii.toReal := by
    rw [B_i, ENNReal.toReal_add hfA fIi]; ring
  have rJ : (mEnt S P (insert j A)).toReal - (mEnt S P A).toReal = Ij.toReal := by
    rw [B_j, ENNReal.toReal_add hfA fIj]; ring
  have rIJ : (mEnt S P (insert i (insert j A))).toReal - (mEnt S P A).toReal = Iij.toReal := by
    rw [B_ij, ENNReal.toReal_add hfA fIij]; ring
  rw [rI, rJ, rIJ]
  have h1δ : 0 < 1 - δ := by linarith
  have hreal : Ii.toReal + Ij.toReal ≤ 1 / (1 - δ) * Iij.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fIij) hint
    rwa [ENNReal.toReal_add fIi fIj, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at this
  calc (1 - δ) * (Ii.toReal + Ij.toReal) ≤ (1 - δ) * (1 / (1 - δ) * Iij.toReal) :=
        mul_le_mul_of_nonneg_left hreal h1δ.le
    _ = Iij.toReal := by field_simp

end PairIneq

end UniformLSI.Lib.Reveal
