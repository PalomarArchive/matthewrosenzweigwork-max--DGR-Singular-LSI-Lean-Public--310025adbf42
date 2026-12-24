module

public import Mathlib
public import UniformLSI.Lib.MobCurv.TermBound

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem gKernel_bdd (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ε : ℝ≥0), 1 / 16 ≤ (ε : ℝ) → ∀ x : Torus d,
      |gKernel d hd a ha ε x| ≤ K := by
  set K : ℝ := ∑' k : Fin d → ℤ, a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (1 / 16))) with hK
  have hKs : Summable fun k : Fin d → ℤ => a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (1 / 16))) :=
    summable_u d (a := a) (by norm_num)
  refine ⟨K, tsum_nonneg fun k => by positivity, fun ε hε x => ?_⟩
  have hε0 : 0 < (ε : ℝ) := by linarith
  obtain ⟨hl, -⟩ := torusRep_spec d x
  rw [← hl, gKernel_liftE_eq d hd a ha ε hε0]
  have hsum : Summable fun k : Fin d → ℤ => a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) :=
    summable_u d hε0
  have hb : ∀ k : Fin d → ℤ, ‖Aco d a ε k * Real.cos (phase k (torusRep d x))‖ ≤
      a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (1 / 16))) := by
    intro k
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Aco_nonneg ha _ _)]
    calc Aco d a ε k * |Real.cos (phase k (torusRep d x))| ≤ Aco d a ε k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Aco_nonneg ha _ _)
      _ ≤ a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) := by
          rw [mul_one]; exact Aco_le ha _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha.le
          have : 0 ≤ 4 * Real.pi ^ 2 * freqSq k := by
            unfold freqSq; positivity
          nlinarith
  calc |∑' k : Fin d → ℤ, Aco d a ε k * Real.cos (phase k (torusRep d x))|
      = ‖∑' k : Fin d → ℤ, Aco d a ε k * Real.cos (phase k (torusRep d x))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : Fin d → ℤ, ‖Aco d a ε k * Real.cos (phase k (torusRep d x))‖ := norm_tsum_le_tsum_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hKs)
    _ ≤ K := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hKs).tsum_le_tsum hb hKs

theorem G_bdd (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (hG : ∀ x : Torus d, x ≠ 0 → 0 ≤ gKernel d hd a ha 0 x + w x) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ (ε : ℝ≥0), 1 / 16 ≤ (ε : ℝ) → ∀ x : Torus d,
      0 ≤ gKernel d hd a ha ε x + heatSmooth w ε x ∧
      gKernel d hd a ha ε x + heatSmooth w ε x ≤ CB := by
  obtain ⟨K, hK0, hK⟩ := gKernel_bdd d hd a ha
  obtain ⟨Cw, hCw⟩ := heatSmooth_c2_bound hw
  refine ⟨K + |Cw|, by positivity, fun ε hε x => ⟨?_, ?_⟩⟩
  · exact G_nonneg d hd a ha hw hG ε x (Or.inl (by
      intro h0; rw [h0] at hε; norm_num at hε))
  · obtain ⟨hl, -⟩ := torusRep_spec d x
    have h1 := (hCw ε (torusRep d x)).1
    rw [hl] at h1
    have h2 := hK ε hε x
    have := le_abs_self (gKernel d hd a ha ε x)
    have := le_abs_self Cw
    have := le_abs_self (heatSmooth w ε x)
    linarith

end
end UniformLSI.Lib.MobCurv
