module

public import RieszPoincare.Providers.Ann.Low
public import RieszPoincare.Providers.Ann.Pointwise
public import RieszPoincare.Providers.SmoothCase.MacroBnd.Interfaces

@[expose] public section

set_option autoImplicit false

/-!


* `covSK_latInv`: the partial covariance `covSK w K` is `ℤ^d`-periodic on the lift.
* `macroAnnT_eq`: `MacroBnd.annT` (evaluated at `torusRep z`) equals `Ann.annT` (evaluated at
  `shortLift z`): both are lifts of `z` and both factors of the pairing are periodic.
* `annT_zero`: `T_R(0) = 0` (since `S_w(0) = 0`).
* `ann_bridge : Ann.AnnStmt → MacroBnd.AnnStmt`.
* `macroAnn_of_far : AnnLatticeFarStmt → MacroBnd.AnnStmt` (with `Ann.ann_of_far`).
-/

open RieszPoincare.Providers.TorusPair RieszPoincareDraft
open scoped ComplexOrder

namespace RieszPoincare.Providers.SmoothCase.MBFourier

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The partial covariance `S_w(y) = 2 ∑_k w_k (1 - cos 2πk·y) P_k` is `ℤ^d`-periodic. -/
lemma covSK_latInv (w : (Fin d → ℤ) → ℝ) (K : Finset (Fin d → ℤ)) :
    Ann.LatInv (covSK w K) := fun y p hp => by
  have h0 : torusProj d p = torusProj d (0 : E d) := by
    rw [hp]; funext j; simp [torusProj]
  obtain ⟨n, hn⟩ := exists_int_of_torusProj_eq h0
  have hpn : p = WithLp.toLp 2 (fun j => (n j : ℝ)) := by
    ext j; simpa using hn j
  unfold covSK
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold covTerm
  rw [hpn, inner_add_right, inner_freqVec_int,
    show 2 * Real.pi * (inner ℝ (freqVec k) y + ((∑ j, k j * n j : ℤ) : ℝ)) =
      2 * Real.pi * inner ℝ (freqVec k) y + ((∑ j, k j * n j : ℤ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- The two lifts `torusRep z` and `shortLift z` project to the same point. -/
lemma torusProj_torusRep_eq_shortLift (z : UnitAddTorus (Fin d)) :
    torusProj d (torusRep d z) = torusProj d (shortLift d z) := by
  rw [RieszPoincare.Providers.TorusKernel.torusProj_torusRep, torusProj_shortLift]

/-- The `MacroBnd` carrier of `T_R` equals the `Ann` carrier everywhere. -/
lemma macroAnnT_eq (s a : ℝ) (R : ℕ) (z : UnitAddTorus (Fin d)) :
    MacroBnd.annT d s a R z = Ann.annT d s a R z := by
  have h := torusProj_torusRep_eq_shortLift z
  unfold MacroBnd.annT Ann.annT
  rw [(covSK_latInv (annWeight d R) (annulus d R)).eq_of_proj h]
  have hD := ((Ann.kernelLift_latInv (d := d) s a).fderiv).fderiv
  have := hD.eq_of_proj h
  congr 1

/-- `T_R(0) = 0`. -/
lemma annT_zero (s a : ℝ) (R : ℕ) : Ann.annT d s a R 0 = 0 := by
  unfold Ann.annT
  have h0 : torusProj d (shortLift d (0 : UnitAddTorus (Fin d))) =
      torusProj d (0 : E d) := by
    rw [torusProj_shortLift]; funext j; simp [torusProj]
  have hc : covSK (annWeight d R) (annulus d R) (0 : E d) = 0 := by
    unfold covSK
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [covTerm, inner_zero_right, mul_zero, Real.cos_zero, sub_self]
    exact zero_smul ℝ (projPerp (freqVec k))
  rw [(covSK_latInv (annWeight d R) (annulus d R)).eq_of_proj h0, hc]
  simp [hessPair]

/-- `T_R(0) = 0` for the `MacroBnd` carrier. -/
lemma macroAnnT_zero (s a : ℝ) (R : ℕ) : MacroBnd.annT d s a R 0 = 0 := by
  rw [macroAnnT_eq, annT_zero]

/-- The pointwise bound `|T_R(z)| ≤ C_R (1 + |z|^{-s})` for every `z` (including `z = 0`) on
the `MacroBnd` carrier, for every `R` (`lem:ann#pointwise`, proved unconditionally). -/
theorem macroAnnT_abs_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : UnitAddTorus (Fin d),
      |MacroBnd.annT d s a R z| ≤ C * (1 + torusDist z 0 ^ (-s)) := by
  obtain ⟨C, hC, h⟩ := Ann.annT_abs_le hd hs hsd ha R
  refine ⟨C, hC, fun z => ?_⟩
  rw [macroAnnT_eq]
  have hp : 0 ≤ torusDist z 0 ^ (-s) := Real.rpow_nonneg (torusDist_nonneg _ _) _
  by_cases hz : z = 0
  · subst hz; rw [annT_zero, abs_zero]; positivity
  · refine (h z hz).trans ?_
    rw [torusDist_eq, sub_zero]
    nlinarith

/--
`MacroBnd.AnnStmt`. -/
theorem ann_bridge (h : Ann.AnnStmt) : MacroBnd.AnnStmt := by
  intro d hd s a hs hsd ha
  obtain ⟨c, hc, R₀, hR⟩ := h d s a hd hs hsd ha
  refine ⟨R₀, c, hc, fun R hR' => ?_⟩
  obtain ⟨h0, -, hF⟩ := hR R hR'
  have hfun : (fun z => ((MacroBnd.annT d s a R z : ℝ) : ℂ)) =
      fun z => ((Ann.annT d s a R z : ℝ) : ℂ) := by
    funext z; rw [macroAnnT_eq]
  refine ⟨?_, ?_, fun ℓ hℓ => ?_⟩
  · rw [hfun]; exact h0
  · obtain ⟨C, -, hC⟩ := macroAnnT_abs_le hd hs hsd ha R
    exact ⟨C, hC⟩
  · have := (hF ℓ hℓ).1
    rw [hfun]
    simpa [Ann.annTHat, Ann.gHat, Complex.mul_re] using this

/-- `MacroBnd.AnnStmt` from the residual far-range lattice inequality of `lem:ann`. -/
theorem macroAnn_of_far (h : Ann.AnnLatticeFarStmt) : MacroBnd.AnnStmt :=
  ann_bridge (Ann.ann_of_far h)

end RieszPoincare.Providers.SmoothCase.MBFourier
