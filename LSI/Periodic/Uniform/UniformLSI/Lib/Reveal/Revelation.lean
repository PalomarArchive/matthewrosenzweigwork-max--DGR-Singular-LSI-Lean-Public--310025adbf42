module

public import Mathlib
public import UniformLSI.Lib.Reveal.Defs
public import UniformLSI.Lib.Reveal.Comb
public import UniformLSI.Lib.Reveal.Bounded
public import UniformLSI.Lib.Reveal.Hom
public import UniformLSI.Lib.Reveal.Trunc

/-!
# Random revelation (`prop:common-revelation`)

`revelation`: for `PairBound δ P`, `0 ≤ δ < 1/2` and nonnegative integrable `F`,
`Ent_P(F) ≤ [k⁻¹ ∑_{j<k} (1-2δ)^{-j}] ∑_i P[Ent_{P_i(·|X_{-i})}(F)]`.
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

open UniformLSI UniformLSI.Lib

section Reveal

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
  [∀ i, Nonempty (X i)]

lemma condEnt_smul (P : Measure (∀ i, X i)) [IsProbabilityMeasure P]
    (F : (∀ i, X i) → ℝ≥0) (hF : Measurable F) {c : ℝ≥0} (hc : c ≠ 0) (A : Finset (Fin k))
    (xA : ∀ i : {i // i ∈ A}, X i) :
    condEnt P (fun x => c * F x) (hF.const_mul c) A xA = (c : ℝ≥0∞) * condEnt P F hF A xA :=
  entropyExt_smul (condLaw P A xA) _ _ hc

lemma condEnt_mono_trunc (P : Measure (∀ i, X i)) [IsProbabilityMeasure P]
    (F : (∀ i, X i) → ℝ≥0) (hF : Measurable F) (M : ℝ≥0) (A : Finset (Fin k))
    (xA : ∀ i : {i // i ∈ A}, X i) :
    condEnt P (fun x => min (F x) M) (hF.min measurable_const) A xA ≤ condEnt P F hF A xA :=
  entropyExt_trunc_le (condLaw P A xA) (fun y => F ((splitEquiv A).symm (xA, y)))
    (hF.comp ((splitEquiv A).symm.measurable.comp measurable_prodMk_left)) M

/-- Scaling reduction: transfer the normalized bounded case to `F = c • F'`. -/
lemma revelation_scaled {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] (hP : PairBound δ P)
    (F' : (∀ i, X i) → ℝ≥0) (hF'm : Measurable F') (M' : ℝ≥0) (hF'M : ∀ x, F' x ≤ M')
    (hF'1 : ∫ x, (F' x : ℝ) ∂P = 1) (c : ℝ≥0) (hc : c ≠ 0)
    (F : (∀ i, X i) → ℝ≥0) (hFm : Measurable F) (hFeq : ∀ x, F x = c * F' x) :
    entropyExt P F hFm.aemeasurable ≤
      ENNReal.ofReal ((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j) *
        ∑ i : Fin k, ∫⁻ xA, condEnt P F hFm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst := by
  obtain rfl : F = fun x => c * F' x := funext hFeq
  have hbd := revelation_bounded hδ0 hδ P hP F' hF'm M' hF'M hF'1
  have hcT : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [entropyExt_smul P F' hF'm.aemeasurable hc]
  simp_rw [condEnt_smul P F' hF'm hc, lintegral_const_mul' _ _ hcT]
  calc (c : ℝ≥0∞) * entropyExt P F' hF'm.aemeasurable
      ≤ (c : ℝ≥0∞) * (ENNReal.ofReal ((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j) *
        ∑ i : Fin k, ∫⁻ xA, condEnt P F' hF'm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst) :=
        mul_le_mul_right hbd _
    _ = _ := by rw [mul_left_comm, ← Finset.mul_sum]

/-- Bounded case, no normalization. -/
theorem revelation_bdd {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] (hP : PairBound δ P)
    (F : (∀ i, X i) → ℝ≥0) (hFm : Measurable F) (M : ℝ≥0) (hFM : ∀ x, F x ≤ M) :
    entropyExt P F hFm.aemeasurable ≤
      ENNReal.ofReal ((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j) *
        ∑ i : Fin k, ∫⁻ xA, condEnt P F hFm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst := by
  have hFr : Measurable fun x => (F x : ℝ) := hFm.coe_nnreal_real
  have hFi : Integrable (fun x => (F x : ℝ)) P :=
    LSI.integrable_of_bdd_meas hFr (C := M) fun x => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast hFM x
  set m : ℝ := ∫ x, (F x : ℝ) ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => NNReal.coe_nonneg _
  rcases hm0.eq_or_lt with h0 | hpos
  · -- `F = 0` a.e.
    have hz : (fun x => (F x : ℝ)) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => NNReal.coe_nonneg _) hFi).mp h0.symm
    have hz' : ∀ᵐ x ∂P, F x = 0 := hz.mono fun x hx => by simpa using hx
    rw [entropyExt_zero_ae P F hFm.aemeasurable hz']
    exact bot_le
  · obtain ⟨c, hcm⟩ : ∃ c : ℝ≥0, (c : ℝ) = m := ⟨⟨m, hm0⟩, rfl⟩
    have hc0 : c ≠ 0 := fun h => by rw [h] at hcm; simp at hcm; linarith
    have hF'm : Measurable fun x => c⁻¹ * F x := hFm.const_mul _
    have hF'M : ∀ x, c⁻¹ * F x ≤ c⁻¹ * M := fun x => by gcongr; exact hFM x
    have hF'1 : ∫ x, ((c⁻¹ * F x : ℝ≥0) : ℝ) ∂P = 1 := by
      simp only [NNReal.coe_mul, NNReal.coe_inv]
      rw [integral_const_mul]
      show (c : ℝ)⁻¹ * m = 1
      rw [← hcm]
      exact inv_mul_cancel₀ (by exact_mod_cast hc0)
    exact revelation_scaled hδ0 hδ P hP (fun x => c⁻¹ * F x) hF'm (c⁻¹ * M) hF'M hF'1 c hc0 F hFm
      (fun x => by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul])

/-- **Random revelation** (`prop:common-revelation`). -/
theorem revelation {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] (hP : PairBound δ P)
    (F : (∀ i, X i) → ℝ≥0) (hFm : Measurable F) (hFi : Integrable (fun x => (F x : ℝ)) P) :
    entropyExt P F hFm.aemeasurable ≤
      ENNReal.ofReal ((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j) *
        ∑ i : Fin k, ∫⁻ xA, condEnt P F hFm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j) *
        ∑ i : Fin k, ∫⁻ xA, condEnt P F hFm {i}ᶜ xA ∂(splitMeasure P {i}ᶜ).fst with hC
  set Fn : ℕ → (∀ i, X i) → ℝ≥0 := fun n x => min (F x) (n : ℝ≥0) with hFn
  have hFnm : ∀ n, Measurable (Fn n) := fun n => hFm.min measurable_const
  have hbd : ∀ n, entropyExt P (Fn n) (hFnm n).aemeasurable ≤ C := by
    intro n
    refine (revelation_bdd hδ0 hδ P hP (Fn n) (hFnm n) n (fun x => min_le_right _ _)).trans ?_
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => lintegral_mono fun xA => ?_) _
    exact condEnt_mono_trunc P F hFm n {i}ᶜ xA
  have hFr : Measurable fun x => (F x : ℝ) := hFm.coe_nnreal_real
  have hle : ∀ n x, ((Fn n x : ℝ≥0) : ℝ) ≤ F x := fun n x => by
    simp only [hFn]; exact_mod_cast min_le_left _ _
  have hFnI : ∀ n, Integrable (fun x => ((Fn n x : ℝ≥0) : ℝ)) P := fun n =>
    hFi.mono' (hFnm n).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact hle n x)
  have hconv : Tendsto (fun n => ∫ x, |((Fn n x : ℝ≥0) : ℝ) - F x| ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n x => |((Fn n x : ℝ≥0) : ℝ) - F x|) (f := fun _ => (0 : ℝ))
      (fun x => (F x : ℝ)) (fun n => (((hFnm n).coe_nnreal_real).sub hFr).abs.aestronglyMeasurable)
      hFi
      (fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle n x))]
        have : (0 : ℝ) ≤ (Fn n x : ℝ) := NNReal.coe_nonneg _
        linarith)
      (Filter.Eventually.of_forall fun x => by
        obtain ⟨N, hN⟩ := exists_nat_ge (F x : ℝ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hn' : (F x : ℝ) ≤ n := hN.trans (by exact_mod_cast hn)
        have : Fn n x = F x := by simp only [hFn]; exact min_eq_left (by exact_mod_cast hn')
        simp [this])
    simpa using this
  calc entropyExt P F hFm.aemeasurable
      ≤ liminf (fun n => entropyExt P (Fn n) (hFnm n).aemeasurable) atTop :=
        Ext.entropyExt_le_liminf P Fn (fun n => (hFnm n).aemeasurable) F hFm.aemeasurable hFi hFnI
          hconv
    _ ≤ liminf (fun _ => C) atTop := Filter.liminf_le_liminf (Filter.Eventually.of_forall hbd)
    _ = C := Filter.liminf_const C

end Reveal

end UniformLSI.Lib.Reveal
