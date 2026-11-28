import RieszPoincare.Providers.PFTR.Steps
import RieszPoincare.Providers.WholeFTR.SymmetrizeMain

set_option autoImplicit false

/-!
# `QBSymmetrizedCutoffStmt` (`eq:bad#square-symmetrization`, L3341–L3343, L85)

The well enters only through integrability of `e^{-V}` (normalization of the laws).


same root. Blocks and their ONLY substitutions:

* `WholeFTR/SymmetrizeMain.lean` L237–L264 (file sha256 `a75266fb4add1e99d5e1a62cd1144dee6f533be42ebc3b1ad1e006941cd400ad`):
  * `/ -- **'SymmetrizedCutoffStmt'**` ↦ `/ -- **'QBSymmetrizedCutoffStmt'**`
  * `theorem symmetrizedCutoff : SymmetrizedCutoffStmt` ↦ `theorem qbSymmetrizedCutoff : QBSymmetrizedCutoffStmt`
  * `intro d s b lam Lam C₀ hP N hN β hβ V hV hV0 f` ↦ `intro d s b lam Lam C₀ hP N hN β hβ V hV f`
  * `integrable_exp_neg_of_class hlam hLam hC₀ hV hV0` ↦ `integrable_exp_neg_of_qb hlam hV`
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.WholeFTR

variable {d N : ℕ}

/-- **`QBSymmetrizedCutoffStmt`** (`eq:bad#square-symmetrization`, L3341–L3343, L85). -/
theorem qbSymmetrizedCutoff : QBSymmetrizedCutoffStmt := by
  intro d s b lam Lam C₀ hP N hN β hβ V hV f hf hfc a c hv1 A hA hAinv δ hδ
  obtain ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  have hint := integrable_exp_neg_of_qb hlam hV
  have hprob := Norm.gibbsLaw_isProbability (N := N) hd0 hs0
    (by positivity : (0 : ℝ) ≤ s * b * β) V hint
  have : IsProbabilityMeasure (wholeLaw d N s b β V) := hprob.1
  have : IsProbabilityMeasure (ReferenceLaw V (fun _ => 1)) := hprob.2.2.2.1
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hgc : HasCompactSupport (gradient f) := by
    have h := (hfc.fderiv (𝕜 := ℝ))
    exact h.comp_left (g := (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm) (by simp)
  obtain ⟨Cg, hCg⟩ := (continuous_gradient_of_contDiff hf).bounded_above_of_compact_support hgc
  refine symmetrized_cutoff_core (contDiff_affineTest hf a c) (Bv := |a| * (C + |c|))
    (Bg := |a| * Cg) (fun X => ?_) (fun X => ?_) hv1 hA hAinv hδ
  · rw [affineTest, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    have := hC X
    rw [Real.norm_eq_abs] at this
    calc |f X - c| ≤ |f X| + |c| := abs_sub _ _
      _ ≤ C + |c| := by linarith
  · rw [gradient_affineTest hf, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCg X) (abs_nonneg a)

end RieszPoincare.Providers.PFTR
