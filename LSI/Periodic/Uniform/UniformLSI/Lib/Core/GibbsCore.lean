module

public import Mathlib
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Lib.Kernel.LowerBound
public import UniformLSI.Lib.Gibbs.WellDefined
public import UniformLSI.Lib.Core.GibbsClosable
public import UniformLSI.Lib.Core.CoreEquality

/-!
# Core equality for the Gibbs law

For fixed parameters the Gibbs density is globally bounded above
(`g_ε ≥ -L` uniformly and `q_i ≤ q_hi`), the collision set is null, and `d ≥ 2`;
hence `core_of_density` applies.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Core

open UniformLSI

variable {d N : ℕ}

/-- **Global upper bound** of the Gibbs weight. -/
theorem gibbsWeight_le {g : Torus d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hgL : ∀ x, -L ≤ g x) {β : ℝ}
    (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} {qhi : ℝ}
    (hq : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ qhi) :
    ∀ᵐ X ∂configHaar d N, gibbsWeight g β q X ≤ Real.exp (β / N * (N * N * L)) * qhi ^ N := by
  have hq' : ∀ᵐ X ∂configHaar d N, ∀ i, 0 ≤ q i (X i) ∧ q i (X i) ≤ qhi := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => torusHaar d) (i := i)).eventually
      (hq i)
  filter_upwards [hq'] with X hX
  unfold gibbsWeight
  have hE := Lib.Gibbs.pairEnergy_ge hL hgL X
  have h3 : 0 ≤ β / N := by positivity
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ => (hX i).1) (Real.exp_pos _).le
  · apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (neg_le.1 hE) h3
    linarith
  · calc ∏ i, q i (X i) ≤ ∏ _i : Fin N, qhi :=
          Finset.prod_le_prod₀ (fun i _ => (hX i).1) fun i _ => (hX i).2
      _ = qhi ^ N := by simp

/-- **Core equality (second conjunct)** for the Gibbs law, in the frozen argument shape. -/
theorem gibbsLaw_core (d : ℕ) (hd : 2 ≤ d) (s a qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo) (hqhi : qlo ≤ qhi)
    (N : ℕ) (_hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0)
    (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q hqm
      (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
    closure (collisionFreeGraph P) = gradientGraphClosure P := by
  intro P
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  obtain ⟨L, hL, hgL⟩ := Lib.Kernel.kernel_lower_bound d s a hd hs hsd' ha
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x :=
    fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1
  have hgm := Lib.Kernel.measurable_kernel d s a hd hs hsd' ha ε
  obtain ⟨-, hZ, hprob⟩ :=
    Lib.Gibbs.gibbs_wellDefined_of_lowerBound hgm hL (hgL ε) hβ hqm hq0 hq1
  have : IsProbabilityMeasure P := hprob
  have hqhi0 : 0 ≤ qhi := hqlo.le.trans hqhi
  refine core_of_density ((Lib.Gibbs.measurable_gibbsWeight hgm β hqm).div_const _)
    (R := Real.exp (β / N * (N * N * L)) * qhi ^ N /
      ∫ Y, gibbsWeight (kernel d s a hd hs hsd' ha ε) β q Y ∂configHaar d N)
    (by positivity) ?_ (configHaar_collisionSet (by omega)) hd P rfl
  filter_upwards [gibbsWeight_le hL (hgL ε) hβ
    (fun i => (hqb i).mono fun _ hx => ⟨hqlo.le.trans hx.1, hx.2⟩)] with X hX
  exact div_le_div_of_nonneg_right hX hZ.le

end UniformLSI.Lib.Core
