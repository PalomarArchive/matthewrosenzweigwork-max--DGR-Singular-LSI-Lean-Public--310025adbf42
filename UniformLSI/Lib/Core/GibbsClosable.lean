module

public import Mathlib
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Lib.Kernel.LowerBound
public import UniformLSI.Lib.Kernel.Continuity
public import UniformLSI.Lib.Gibbs.WellDefined
public import UniformLSI.Lib.Port.Collision
public import UniformLSI.Lib.Core.Closable

/-!
# Closability of the smooth gradient graph for the Gibbs law

The Gibbs density `ρ = W/Z` is measurable, bounded below on compact subsets of the collision-free
set (the pair energy is continuous there since `g_ε` is continuous off `0`, and `q_i ≥ q_lo`),
and the collision set is null; hence `closable_of_density` applies.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Core

open UniformLSI

variable {d N : ℕ}

/-- The pair energy is continuous off collisions when `g` is continuous off `0`. -/
theorem continuousOn_pairEnergy {g : Torus d → ℝ} (hg : ContinuousOn g {x | x ≠ 0}) :
    ContinuousOn (pairEnergy (N := N) g) (collisionSet d N)ᶜ := by
  unfold pairEnergy
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    refine hg.comp ((continuous_apply i).sub (continuous_apply j)).continuousOn ?_
    intro X hX h
    exact hX ⟨i, j, hij.ne, sub_eq_zero.1 h⟩
  · simp only [hij, ↓reduceIte]
    exact continuousOn_const

/-- The collision set is `m^{⊗N}`-null. -/
theorem configHaar_collisionSet (hd : 1 ≤ d) : configHaar d N (collisionSet d N) = 0 := by
  have hsub : collisionSet d N ⊆
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), {X : Config d N | X i = X j} := by
    rintro X ⟨i, j, hij, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨i, j, hij, h⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => Lib.Port.configHaar_pairDiagonal hd hij

/-- **Local lower bound** of the normalized Gibbs density. -/
theorem locLowerBound_gibbs {g : Torus d → ℝ} (hg : ContinuousOn g {x | x ≠ 0}) {β : ℝ}
    (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} {qlo : ℝ} (hqlo : 0 < qlo)
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x) {Z : ℝ} (hZ : 0 < Z) :
    LocLowerBound (fun X => gibbsWeight g β q X / Z) := by
  intro K hK hKc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousOn_pairEnergy hg).mono hKc)
  refine ⟨Real.exp (-(β / N) * M) * qlo ^ N / Z, by positivity, ?_⟩
  have hq : ∀ᵐ X ∂configHaar d N, ∀ i, qlo ≤ q i (X i) := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => torusHaar d) (i := i)).eventually (hqb i)
  filter_upwards [hq] with X hX hXK
  unfold gibbsWeight
  refine div_le_div_of_nonneg_right ?_ hZ.le
  refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
  · apply Real.exp_le_exp.2
    have h1 := hM X hXK
    have h2 : pairEnergy g X ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h1)
    have h3 : 0 ≤ β / N := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    linarith
  · calc qlo ^ N = ∏ _i : Fin N, qlo := by simp
      _ ≤ ∏ i, q i (X i) := Finset.prod_le_prod₀ (fun _ _ => hqlo.le) (fun i _ => hX i)

/-- **Closability (first conjunct)** for the Gibbs law, in the frozen argument shape. -/
theorem gibbsLaw_closable (d : ℕ) (hd : 2 ≤ d) (s a qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo) (_hqhi : qlo ≤ qhi)
    (N : ℕ) (_hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0)
    (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q hqm
      (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
    ∀ (f : Lp ℝ 2 P) (v w : Lp (Cover d N) 2 P),
      (f, v) ∈ gradientGraphClosure P → (f, w) ∈ gradientGraphClosure P → v = w := by
  intro P
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  obtain ⟨L, hL, hgL⟩ := Lib.Kernel.kernel_lower_bound d s a hd hs hsd' ha
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x :=
    fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1
  have hgm := Lib.Kernel.measurable_kernel d s a hd hs hsd' ha ε
  obtain ⟨-, hZ, hprob⟩ :=
    Lib.Gibbs.gibbs_wellDefined_of_lowerBound hgm hL (hgL ε) hβ hqm hq0 hq1
  have : IsProbabilityMeasure P := hprob
  exact closable_of_density ((Lib.Gibbs.measurable_gibbsWeight hgm β hqm).div_const _)
    (locLowerBound_gibbs (Lib.Kernel.kernel_continuousOn_ne_zero d s a hd hs hsd' ha ε) hβ hqlo
      (fun i => (hqb i).mono fun _ hx => hx.1) hZ)
    (configHaar_collisionSet (by omega)) P rfl

end UniformLSI.Lib.Core
