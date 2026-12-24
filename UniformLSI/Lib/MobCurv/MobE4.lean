module

public import Mathlib
public import UniformLSI.Lib.MobCurv.MobE3
public import UniformLSI.Lib.Mobile.ChartQuadEx
public import UniformLSI.Lib.MobCurv.MatrixAssembly
public import UniformLSI.Lib.MobCurv.MobE2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem mobile_coulomb_curvature (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) {w : Torus d → ℝ} (hw : IsSmoothTorus w)
    (hwe : ∀ x, w (-x) = w x) (hG : ∀ x : Torus d, x ≠ 0 → 0 ≤ gKernel d hd a ha 0 x + w x)
    (qlo qhi : ℝ) (hqlo : 0 < qlo) (hqq : qlo ≤ qhi) :
    ∃ C c M : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ (m : ℕ) (ε : ℝ≥0), 0 < ε → ∀ q : Fin m → Torus d → ℝ, MeasRef m qlo qhi q →
        ∃ B : Config d m → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ,
          (∀ c c', Measurable fun X => B X c c') ∧
          (∀ X, (B X).transpose = B X) ∧
          (∀ X (ξ : Fin m × Fin d → ℝ), 0 ≤ ξ ⬝ᵥ (B X) *ᵥ ξ ∧
            ξ ⬝ᵥ (B X) *ᵥ ξ ≤ C * (ξ ⬝ᵥ ξ)) ∧
          (∀ X (i : Fin m) (p p' : Fin d),
            B X (i, p) (i, p') = if p = p' then M / q i (X i) else 0) ∧
          (∀ φ : Config d m → ℝ, IsSmoothTest φ → ∀ c' : Fin m × Fin d,
            ∑ c, ∫ X, (∏ i, q i (X i)) * B X c c' * gradEntry φ X c ∂configHaar d m = 0) ∧
          ∀ (lam : ℝ), 0 ≤ lam → ∀ X : Config d m,
            c * mcTheta d α m lam ε X - C * (lam * (m : ℝ) ^ 2) ≤
              -(∑ c, ∑ c', B X c c' * hessEntry (mcEnergy d hd a ha w ε m lam) X c c') ∧
            mcEnergy d hd a ha w ε m lam X ≤
              C * mcTheta d α m lam ε X + C * (lam * (m : ℝ) ^ 2) ∧
            ∑ i, mcRow d hd a ha w ε m lam X i ^ mcExp d α ≤
              C * (lam * m) ^ (mcExp d α - 1) *
                (mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2) := by
  obtain ⟨Cb, -, b, hb⟩ := UniformLSI.Lib.Mobile.exists_chartQuad d
  obtain ⟨M0, hM0, hE1⟩ := mobile_matrix_assembly d hb α hα0 qlo qhi hqlo hqq
  obtain ⟨L, M, c, C2, hL, hM, hc, hC2, hE2⟩ :=
    mobile_smearing_packing d hd a ha α hα0 hα1 hw hwe hG hb qlo qhi hqlo hqq M0
  obtain ⟨C1, hC1, hQ⟩ := hE1 L M hL hM
  obtain ⟨C3, hC3, hE3⟩ := mobile_energy_row d hd a ha α hα0 hα1 hw hwe hG
  have hc1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have hc2 : C2 ≤ max C1 (max C2 C3) := le_max_of_le_right (le_max_left _ _)
  have hc3 : C3 ≤ max C1 (max C2 C3) := le_max_of_le_right (le_max_right _ _)
  set C : ℝ := max C1 (max C2 C3) with hCdef
  have hC0 : 0 ≤ C := le_trans hC1 hc1
  refine ⟨C, c, M, hc, hC0, le_trans hM0 hM, ?_⟩
  intro m ε hε q hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hQ m ε hε q hq
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  refine ⟨mcBq d m b L M α ε q, h1, h2, ?_, h4, h5, ?_⟩
  · intro X ξ
    obtain ⟨u, v⟩ := h3 X ξ
    have hξ : 0 ≤ ξ ⬝ᵥ ξ := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact ⟨u, v.trans (mul_le_mul_of_nonneg_right hc1 hξ)⟩
  · intro lam hlam X
    have hΘ := mcTheta_nonneg d α m lam ε X hε' hlam
    have hY : 0 ≤ lam * (m : ℝ) ^ 2 := by positivity
    obtain ⟨e1, e2⟩ := hE3 m ε hε lam hlam X
    have hR : 0 ≤ (lam * m) ^ (mcExp d α - 1) :=
      Real.rpow_nonneg (mul_nonneg hlam (Nat.cast_nonneg _)) _
    refine ⟨?_, ?_, ?_⟩
    · have := hE2 m ε hε q hq lam hlam X
      nlinarith [mul_le_mul_of_nonneg_right hc2 hY]
    · nlinarith [mul_le_mul_of_nonneg_right hc3 hY, mul_le_mul_of_nonneg_right hc3 hΘ]
    · refine e2.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc3 hR) (add_nonneg hΘ hY)

end
end UniformLSI.Lib.MobCurv
