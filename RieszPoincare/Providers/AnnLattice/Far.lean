module

public import RieszPoincare.Providers.AnnLattice.High
public import RieszPoincare.Providers.AnnLattice.Mid

@[expose] public section

/-!
# Assembly of the far range `|ℓ| > R/4` (`lem:ann#middle-frequency` + `#high-frequency`)

`AnnLatticeFarStmt` follows from the high range (proved, `annLat_high`) and the middle range
(`annLat_mid`, proved from the integrated continuum angular sign `ContinuumAngularSignStmt`).
-/

open Real

namespace RieszPoincare.Providers.AnnLattice

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.Ann

/-- The far-range lattice inequality, from the continuum angular sign. -/
theorem annLatticeFar_of_continuum (hsign : ContinuumAngularSignStmt) : AnnLatticeFarStmt := by
  intro d p hd hp hp2
  obtain ⟨cH, hcH, A₀, hA₀, RH, hH⟩ := annLat_high hd hp hp2
  set A : ℝ := max A₀ 1 with hA
  obtain ⟨cM, hcM, RM, hM⟩ := annLat_mid hd hp hp2 hsign (A := A)
    (le_trans (by norm_num) (le_max_right _ _))
  refine ⟨min cH cM, lt_min hcH hcM, max RH RM, fun R hR ℓ hℓ => ?_⟩
  have hRH : RH ≤ R := le_trans (le_max_left _ _) hR
  have hRM : RM ≤ R := le_trans (le_max_right _ _) hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hL0 : 0 ≤ ‖freqVec ℓ‖ := norm_nonneg _
  have hLp : 0 ≤ ‖freqVec ℓ‖ ^ (-p) := Real.rpow_nonneg hL0 _
  have hmin : min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) ≤ (R : ℝ) ^ 2 := min_le_right _ _
  have hmin0 : 0 ≤ min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) := le_min (by positivity) (by positivity)
  have hstep : ∀ c₀ : ℝ, 0 ≤ c₀ → min cH cM ≤ c₀ →
      min cH cM * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-p) ≤
        c₀ * (R : ℝ) ^ 2 * ‖freqVec ℓ‖ ^ (-p) := by
    intro c₀ hc₀ hle
    have h1 : min cH cM * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) ≤ c₀ * (R : ℝ) ^ 2 :=
      mul_le_mul hle hmin hmin0 hc₀
    exact mul_le_mul_of_nonneg_right h1 hLp
  by_cases hhi : A * R ≤ ‖freqVec ℓ‖
  · have hA' : A₀ * R ≤ ‖freqVec ℓ‖ :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0) hhi
    exact (hstep cH hcH.le (min_le_left _ _)).trans (hH R hRH ℓ hA')
  · push Not at hhi
    exact (hstep cM hcM.le (min_le_right _ _)).trans (hM R hRM ℓ hℓ hhi.le)

/-- `lem:ann` (all three parts), from the continuum angular sign. -/
theorem ann_of_continuum (hsign : ContinuumAngularSignStmt) : AnnStmt :=
  ann_of_far (annLatticeFar_of_continuum hsign)

end RieszPoincare.Providers.AnnLattice
