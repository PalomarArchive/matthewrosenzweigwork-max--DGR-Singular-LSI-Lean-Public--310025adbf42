module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.MobCurv.Assembly
public import UniformLSI.Lib.MobCurv.DivFree

/-!
# E1: assembly of the weighted mobile matrix
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

/-! ### E1: matrix assembly -/

theorem mobile_matrix_assembly (d : ℕ) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb)
    (α : ℝ) (hα : 0 < α) (qlo qhi : ℝ) (hqlo : 0 < qlo) (hqq : qlo ≤ qhi) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ (L M : ℝ), 1 ≤ L → M0 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (ε : ℝ≥0), 0 < ε → ∀ q : Fin m → Torus d → ℝ,
        MeasRef m qlo qhi q →
        (∀ c c', Measurable fun X => mcBq d m b L M α ε q X c c') ∧
        (∀ X, (mcBq d m b L M α ε q X).transpose = mcBq d m b L M α ε q X) ∧
        (∀ X (ξ : Fin m × Fin d → ℝ), 0 ≤ ξ ⬝ᵥ (mcBq d m b L M α ε q X) *ᵥ ξ ∧
          ξ ⬝ᵥ (mcBq d m b L M α ε q X) *ᵥ ξ ≤ C * (ξ ⬝ᵥ ξ)) ∧
        (∀ X (i : Fin m) (p p' : Fin d),
          mcBq d m b L M α ε q X (i, p) (i, p') = if p = p' then M / q i (X i) else 0) ∧
        (∀ φ : Config d m → ℝ, IsSmoothTest φ → ∀ c' : Fin m × Fin d,
          ∑ c, ∫ X, (∏ i, q i (X i)) * mcBq d m b L M α ε q X c c' * gradEntry φ X c
            ∂configHaar d m = 0) := by
  have _ := hqq
  obtain ⟨M0, hM0, hQ⟩ := mcBq_quad hb hα hqlo (qhi := qhi)
  refine ⟨M0, hM0, fun L M hL hM => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hQ L M hL hM
  refine ⟨C, hC0, fun m ε hε q hq => ?_⟩
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  exact ⟨fun c c' => mcBq_measurable hb m L M α hL ε hε' q hq.1 c c',
    fun X => mcBq_symm hb m L M α hL ε hε' q X,
    fun X ξ => hC m ε hε' q hq X ξ,
    fun X i p p' => mcBq_diag_block d m b L M α ε q X i p p',
    fun φ hφ c' => mcBq_div_free hb m L M α hL ε hε' hqlo q hq φ hφ c'⟩

end

end UniformLSI.Lib.MobCurv
