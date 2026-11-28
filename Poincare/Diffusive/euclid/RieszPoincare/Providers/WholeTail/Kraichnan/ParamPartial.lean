import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Partial derivatives of jointly smooth maps `G : K × E → F`

`∂_X G(k, X) = DG(k,X) ∘ inr`; hence the partial derivative is jointly `C^m` when `G` is
`C^{m+1}`, and jointly continuous when `G` is `C¹`.
-/

namespace RieszPoincare.WholeTail.Kraichnan

variable {K E F : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `X`-partial derivative of `G` at `p = (k, X)`. -/
noncomputable def partialX (G : K × E → F) (p : K × E) : E →L[ℝ] F :=
  fderiv ℝ (fun X => G (p.1, X)) p.2

lemma partialX_eq {G : K × E → F} (hG : Differentiable ℝ G) (p : K × E) :
    partialX G p = (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ K E) := by
  unfold partialX
  have hl : HasFDerivAt (fun X : E => (p.1, X)) (ContinuousLinearMap.inr ℝ K E) p.2 := by
    have := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
    exact this.congr_fderiv (by ext v <;> simp)
  have h := (hG (p.1, p.2)).hasFDerivAt.comp p.2 hl
  exact h.fderiv

lemma contDiff_partialX {m : ℕ} {G : K × E → F} (hG : ContDiff ℝ (m + 1) G) :
    ContDiff ℝ m (partialX G) := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_cast <;> omega)
  have : partialX G = fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ K E) :=
    funext (partialX_eq hd)
  rw [this]
  have h1 : ContDiff ℝ m (fderiv ℝ G) := hG.fderiv_right le_rfl
  exact h1.clm_comp contDiff_const

lemma continuous_partialX {G : K × E → F} (hG : ContDiff ℝ 1 G) : Continuous (partialX G) :=
  (contDiff_partialX (m := 0) (by simpa using hG)).continuous

end RieszPoincare.WholeTail.Kraichnan
