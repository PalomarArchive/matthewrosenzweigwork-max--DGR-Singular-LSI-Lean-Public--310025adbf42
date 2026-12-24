module

public import RieszPoincare.Providers.SmoothCase.MidTestCost.Weight
public import RieszPoincare.Providers.SmoothCase.MiddleCore.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# `WeightStmt` (`eq:weight`, source L968–L979, for the smoothed weight)

`∑_i |∇_i log w̃_Q| ≤ C J³ L̃ / r`, from the block bound `logwS_BB` by testing the derivative
against the configuration vector supported on one label (`block_norm_le`).
-/

open Finset Real

namespace RieszPoincare.Providers.SmoothCase.MidTestCost

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
  RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.TorusIBP
  RieszPoincare.Providers.TorusKernel RieszPoincareDraft

variable {d N : ℕ}

/-- A per-label majorant bounds the Euclidean norm of each label block. -/
lemma block_norm_le {L : LiftSpace d N →L[ℝ] ℝ} {β : Fin N → ℝ} (hβ0 : ∀ l, 0 ≤ β l)
    (hβ : ∀ W, |L W| ≤ ∑ l, β l * ‖labelProj d N l W‖) (i : Fin N) :
    √(∑ a : Fin d, L (EuclideanSpace.single (i, a) 1) ^ 2) ≤ β i := by
  classical
  set A := √(∑ a : Fin d, L (EuclideanSpace.single (i, a) 1) ^ 2) with hA
  set W : LiftSpace d N := WithLp.toLp 2 (fun la : Fin N × Fin d =>
    if la.1 = i then L (EuclideanSpace.single la 1) else 0) with hW
  have hLW : L W = A ^ 2 := by
    rw [clm_apply_eq_sum, hA, Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _),
      Fintype.sum_prod_type, Finset.sum_eq_single i]
    · refine sum_congr rfl fun a _ => ?_
      simp [W, sq]
    · intro l _ hl
      refine sum_eq_zero fun a _ => ?_
      simp [W, hl]
    · intro h; exact absurd (mem_univ i) h
  have hproj : ∀ l, ‖labelProj d N l W‖ = if l = i then A else 0 := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [if_pos rfl, EuclideanSpace.norm_eq, hA]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [labelProj_apply]
      simp [W]
    · rw [if_neg hl]
      have : labelProj d N l W = 0 := by
        ext a
        rw [labelProj_apply]
        simp [W, hl]
      rw [this, norm_zero]
  have h := hβ W
  rw [hLW] at h
  simp only [hproj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  rw [abs_of_nonneg (sq_nonneg A)] at h
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hA0 with h0 | hpos
  · rw [← h0]; exact hβ0 i
  · nlinarith

/-- **`eq:weight`** for the smoothed weight (`WeightStmt`). -/
theorem weight : WeightStmt := by
  intro d hd u hu
  refine ⟨3 * K1 d u, by have := K1_nonneg d u; positivity, fun N j κ' X hN => ?_⟩
  obtain ⟨G', hG, β, hβ0, hβ, hβs⟩ := logwS_BB hu hN j κ' (configRep d N X)
  rw [lift_configRep] at hβs
  have hcg : ∀ i a, CoordinateGradient (fun X => Real.log (wS d u j X κ')) X (i, a) =
      G' (EuclideanSpace.single (i, a) 1) := fun i a => by
    rw [coordinateGradient_apply]
    exact DFunLike.congr_fun hG.fderiv _
  calc ∑ i : Fin N, √(∑ a : Fin d,
        CoordinateGradient (fun X => Real.log (wS d u j X κ')) X (i, a) ^ 2)
      = ∑ i : Fin N, √(∑ a : Fin d, G' (EuclideanSpace.single (i, a) 1) ^ 2) := by
        simp only [hcg]
    _ ≤ ∑ i, β i := sum_le_sum fun i _ => block_norm_le hβ0 hβ i
    _ ≤ 3 * K1 d u * (1 + (j : ℝ)) ^ 3 * LxS d u j X * 2 ^ j := hβs
    _ = _ := by rw [div_inv_eq_mul]

end RieszPoincare.Providers.SmoothCase.MidTestCost
