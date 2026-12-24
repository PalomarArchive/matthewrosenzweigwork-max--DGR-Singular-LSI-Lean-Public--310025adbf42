module

public import Mathlib
public import UniformLSI.Lib.Reveal.Defs
public import UniformLSI.Lib.Reveal.Comb
public import UniformLSI.Lib.Reveal.PairIneq
public import UniformLSI.Lib.Reveal.Total

/-!
# The bounded, normalized case of random revelation

`revelation_bounded`: for `F` measurable with `F ≤ M` and `P(F) = 1`,
`Ent_P(F) ≤ coeff * ∑_i ∫ condEnt P F {i}ᶜ`.  Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

open UniformLSI UniformLSI.Lib

section Bounded

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
  [∀ i, Nonempty (X i)]

lemma withDensity_map_equiv {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] (e : Ω ≃ᵐ U)
    (P : Measure Ω) (f : Ω → ℝ≥0∞) :
    (P.withDensity f).map e = (P.map e).withDensity (fun u => f (e.symm u)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs, lintegral_map_equiv _ e]
  simp

lemma isProb_withDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ≥0) (hFm : Measurable F) (M : ℝ≥0) (hFM : ∀ x, F x ≤ M)
    (hF1 : ∫ x, (F x : ℝ) ∂P = 1) :
    IsProbabilityMeasure (P.withDensity fun x => (F x : ℝ≥0∞)) := by
  have hFr : Measurable fun x => (F x : ℝ) := hFm.coe_nnreal_real
  have hFi : Integrable (fun x => (F x : ℝ)) P :=
    LSI.integrable_of_bdd_meas hFr (C := M) fun p => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast hFM p
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall fun p => (F p).2)
  rw [hF1] at this
  simp only [ENNReal.ofReal_coe_nnreal] at this
  rw [← this]; simp

theorem total_split (P : Measure (∀ i, X i)) [IsProbabilityMeasure P]
    (F : (∀ i, X i) → ℝ≥0) (hFm : Measurable F) (M : ℝ≥0) (hFM : ∀ x, F x ≤ M)
    (hF1 : ∫ x, (F x : ℝ) ∂P = 1) (A : Finset (Fin k)) :
    klDiv (P.withDensity fun x => (F x : ℝ≥0∞)) P =
      mEnt (P.withDensity fun x => (F x : ℝ≥0∞)) P A +
        ∫⁻ xA, condEnt P F hFm A xA ∂(splitMeasure P A).fst := by
  set e := splitEquiv (X := X) A with he
  set S := P.withDensity fun x => (F x : ℝ≥0∞) with hS
  have hG : Measurable fun p => F (e.symm p) := hFm.comp e.symm.measurable
  have hGM : ∀ p, F (e.symm p) ≤ M := fun p => hFM _
  have hSp : IsProbabilityMeasure S := isProb_withDensity P F hFm M hFM hF1
  have hG1 : ∫ p, (F (e.symm p) : ℝ) ∂(P.map e) = 1 := by
    rw [integral_map_equiv]; simpa using hF1
  have hT := total_abstract (P.map e) (fun p => F (e.symm p)) hG M hGM hG1
  have hdens : (P.map e).withDensity (fun p => ((F (e.symm p) : ℝ≥0) : ℝ≥0∞)) = S.map e := by
    rw [hS, withDensity_map_equiv e P]
  rw [hdens] at hT
  have hfst : (S.map e).fst = S.map (restrictA A) := by
    show (S.map e).map Prod.fst = S.map (restrictA A)
    rw [Measure.map_map measurable_fst e.measurable]; rfl
  have hfstP : (P.map e).fst = P.map (restrictA A) := by
    show (P.map e).map Prod.fst = P.map (restrictA A)
    rw [Measure.map_map measurable_fst e.measurable]; rfl
  have hK : klDiv (S.map e).fst (P.map e).fst = mEnt S P A := by
    rw [hfst, hfstP, klDiv_restrict_eq]
  rw [hK, klDiv_map_equiv] at hT
  exact hT

theorem revelation_bounded {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] (hP : PairBound δ P)
    (F : (∀ i, X i) → ℝ≥0) (hFm : Measurable F) (M : ℝ≥0) (hFM : ∀ x, F x ≤ M)
    (hF1 : ∫ x, (F x : ℝ) ∂P = 1) :
    entropyExt P F hFm.aemeasurable ≤
      ENNReal.ofReal ((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j) *
        ∑ i : Fin k, ∫⁻ xA, condEnt P F hFm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst := by
  set S := P.withDensity fun x => (F x : ℝ≥0∞) with hS
  have hSp : IsProbabilityMeasure S := isProb_withDensity P F hFm M hFM hF1
  have hSP : S ≪ P := withDensity_absolutelyContinuous _ _
  have hFr : Measurable fun x => (F x : ℝ) := hFm.coe_nnreal_real
  have hlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) P :=
    LSI.integrable_mul_log_of_bdd hFr (fun x => (F x).2) (K := M) fun x => by
      exact_mod_cast hFM x
  have hent : entropyExt P F hFm.aemeasurable = klDiv S P :=
    Chain.entropyExt_eq_klDiv P F hFm hF1
  have hfin : klDiv S P ≠ ⊤ := by
    rw [← hent, Ext.entropyExt_of_integrable P F _ hlog]; exact ENNReal.ofReal_ne_top
  set h : Finset (Fin k) → ℝ := fun B => (mEnt S P B).toReal with hh
  have hpair : ∀ (A : Finset (Fin k)) (i j : Fin k), i ∉ A → j ∉ A → i ≠ j →
      (1 - δ) * ((h (insert i A) - h A) + (h (insert j A) - h A)) ≤
        h (insert i (insert j A)) - h A := fun A i j hi hj hij =>
    pair_ineq hδ0 (by linarith) P hP S hSP hfin A i j hi hj hij
  have h0 : h ∅ = 0 := by simp [hh, mEnt_empty]
  have hmain := setfun_bound hδ0 hδ h h0 hpair k Finset.univ (by simp)
  have hhu : h Finset.univ = (klDiv S P).toReal := by simp [hh, mEnt_univ]
  -- the conditional entropies
  have hI : ∀ i : Fin k, ∫⁻ xA, condEnt P F hFm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst =
      ENNReal.ofReal (h Finset.univ - h (Finset.univ.erase i)) := by
    intro i
    have ht := total_split P F hFm M hFM hF1 {i}ᶜ
    set I := ∫⁻ xA, condEnt P F hFm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst with hIdef
    have hfinA : mEnt S P {i}ᶜ ≠ ⊤ := ne_top_of_le_ne_top hfin (mEnt_le S P _)
    have hIfin : I ≠ ⊤ := fun hI' => hfin (by rw [ht, hI']; simp)
    have : h Finset.univ - h (Finset.univ.erase i) = I.toReal := by
      rw [hhu, ← Finset.compl_singleton]
      simp only [hh]
      rw [ht, ENNReal.toReal_add hfinA hIfin]; ring
    rw [this, ENNReal.ofReal_toReal hIfin]
  have hnn : ∀ i : Fin k, 0 ≤ h Finset.univ - h (Finset.univ.erase i) := fun i => by
    have hle : mEnt S P (Finset.univ.erase i) ≤ mEnt S P Finset.univ := by
      rw [mEnt_univ]; exact mEnt_le S P _
    have hfu : mEnt S P Finset.univ ≠ ⊤ := by rw [mEnt_univ]; exact hfin
    exact sub_nonneg.mpr (ENNReal.toReal_mono hfu hle)
  have hr : 0 ≤ (1 - 2 * δ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hcoeff : 0 ≤ (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => pow_nonneg hr j)
  calc entropyExt P F hFm.aemeasurable = klDiv S P := hent
    _ = ENNReal.ofReal (h Finset.univ) := by rw [hhu, ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal (((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j) *
          ∑ i ∈ Finset.univ, (h Finset.univ - h (Finset.univ.erase i))) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = _ := by
        rw [ENNReal.ofReal_mul hcoeff, ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)]
        simp_rw [hI]

end Bounded

end UniformLSI.Lib.Reveal
