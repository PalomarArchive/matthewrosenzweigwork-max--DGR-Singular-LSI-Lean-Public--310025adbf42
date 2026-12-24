module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Phi

@[expose] public section

set_option autoImplicit false

/-!
# Constants for `BackgroundIBPStep`

* `aJ_bounds` — `0 ≤ a_j ≤ C R^{-ξ}` (lattice tail, `lattice_tail_le`; the `tsum` over the
  infinite family is bounded through its finite partial sums, nonnegative terms).
* `b3_close` — the `b₃` pair source on the cell, uniformly in the alternative of `SmoothRef`:
  `∇g(z)·(∇b₃(w+z) - ∇b₃(w)) ≥ -C₃|z|^{-p}` with `p ≤ s+1`, `p ≤ t`
  (`b₃ = 0`: `p = s`; otherwise `p = s+1-α < t` by `AdmT`, `sec:pair#b3-pair-source`).
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

theorem aJ_bounds (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ R : ℝ, 0 < R → 0 ≤ aJ d ξ R ∧ aJ d ξ R ≤ Ct * R ^ (-ξ) := by
  classical
  obtain ⟨Ct, hCt, htail⟩ := MidTestCost.lattice_tail_le hd hξ
  refine ⟨Ct, hCt, fun R hR => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hd1
  have hc1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  have hf0 : 0 ≤ fun k : HighFreq d R => rieszWeight d ξ k.1 := fun k => rieszWeight_nonneg _ _
  have ht0 : 0 ≤ ∑' k : HighFreq d R, rieszWeight d ξ k.1 := tsum_nonneg fun k => hf0 k
  have htle : ∑' k : HighFreq d R, rieszWeight d ξ k.1 ≤ Ct * R ^ (-ξ) := by
    refine Real.tsum_le_of_sum_le hf0 fun S => ?_
    have := htail R hR (S.map ⟨Subtype.val, Subtype.val_injective⟩) (fun k hk => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hk
      exact a.2)
    rwa [sum_map] at this
  unfold aJ
  refine ⟨mul_nonneg hc0 ht0, ?_⟩
  calc (1 - 1 / (d : ℝ)) * ∑' k : HighFreq d R, rieszWeight d ξ k.1
      ≤ 1 * ∑' k : HighFreq d R, rieszWeight d ξ k.1 := mul_le_mul_of_nonneg_right hc1 ht0
    _ ≤ Ct * R ^ (-ξ) := by rw [one_mul]; exact htle

theorem b3_close (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (α L : ℝ) (hL : 0 ≤ L) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (b₃ : UnitAddTorus (Fin d) → ℝ) (t : ℝ), s < t →
      (s + 1 - α < (d : ℝ) → s + 1 - α < t) →
      (∀ p, ‖fderiv ℝ (fun z => b₃ (torusProj d z)) p‖ ≤ L) →
      (b₃ = 0 ∨ (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
        (0 < α → Differentiable ℝ (b₃ ∘ torusProj d) ∧
          ∀ x y, ‖fderiv ℝ (b₃ ∘ torusProj d) x - fderiv ℝ (b₃ ∘ torusProj d) y‖
            ≤ L * ‖x - y‖ ^ α))) →
      ∃ p : ℝ, p ≤ s + 1 ∧ p ≤ t ∧ ∀ w z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
        -(C₃ * ‖z‖ ^ (-p)) ≤
          fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
            (gradient (fun z => b₃ (torusProj d z)) (w + z) -
              gradient (fun z => b₃ (torusProj d z)) w) := by
  have hzero : ∀ (b₃ : UnitAddTorus (Fin d) → ℝ), b₃ = 0 → ∀ (C : ℝ), 0 ≤ C → ∀ (p : ℝ)
      (w z : E d), -(C * ‖z‖ ^ (-p)) ≤
        fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
          (gradient (fun z => b₃ (torusProj d z)) (w + z) -
            gradient (fun z => b₃ (torusProj d z)) w) := by
    intro b₃ h C hC p w z
    subst h
    have hg : ∀ q : E d, gradient (fun z => (0 : UnitAddTorus (Fin d) → ℝ) (torusProj d z)) q = 0 :=
      fun q => by simp [gradient]
    rw [hg, hg, sub_self, map_zero]
    have : 0 ≤ C * ‖z‖ ^ (-p) := by positivity
    linarith
  by_cases hα : 0 ≤ α
  · obtain ⟨C, hC, hb3⟩ := b3_pair_source hd hs0 hsd ha hα L hL
    refine ⟨C, hC, fun b₃ t hst hαt hbL halt => ?_⟩
    rcases halt with h0 | ⟨-, -, hαd, hH⟩
    · exact ⟨s, by linarith, hst.le, fun w z _ _ => hzero b₃ h0 C hC s w z⟩
    · refine ⟨s + 1 - α, by linarith, (hαt hαd).le, fun w z hz hc => ?_⟩
      have h := hb3 (fun z => b₃ (torusProj d z)) hbL (fun hα' p p' => (hH hα').2 p p') w z hz hc
      have := neg_abs_le (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => b₃ (torusProj d z)) (w + z) - gradient (fun z => b₃ (torusProj d z)) w))
      linarith
  · refine ⟨0, le_rfl, fun b₃ t hst _ _ halt => ?_⟩
    rcases halt with h0 | ⟨hα', -⟩
    · exact ⟨s, by linarith, hst.le, fun w z _ _ => hzero b₃ h0 0 le_rfl s w z⟩
    · exact absurd hα' hα

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
