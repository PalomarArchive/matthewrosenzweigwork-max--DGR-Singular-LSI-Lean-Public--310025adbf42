module

public import RieszPoincare.Providers.Ann.FourierT

@[expose] public section

/-!
# Reduction of `eq:fourier` (Part 3 of `lem:ann`) to a lattice inequality

By `annTHat_eq` and `gHat_eq` (`ĝ(m) = a(2π|m|)^{-p}`, `ĝ(0) = 0`, `p = d - s ∈ (0,2)`),
`-T̂_R(ℓ) = 4π² a (2π)^{-p} ∑_k w_k |P_kℓ|² [2|ℓ|^{-p} - f(ℓ+k) - f(ℓ-k)]` with
`f(m) = |m|^{-p}` (`f(0) = 0`).  `AnnLatticeStmt` is the purely arithmetic content of the
three-range argument of the source (L616–L645: `#low-frequency`, `#middle-frequency`,
`#high-frequency`).
-/

open Real
open scoped ComplexOrder

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- `f(m) = |m|^{-p}` for `m ≠ 0`, `f(0) = 0`. -/
noncomputable def latPow (d : ℕ) (p : ℝ) (m : Fin d → ℤ) : ℝ :=
  if m = 0 then 0 else ‖freqVec m‖ ^ (-p)

/-- The annular lattice sum `∑_k w_k |P_k ℓ|² [2|ℓ|^{-p} - f(ℓ+k) - f(ℓ-k)]`. -/
noncomputable def annLatSum (d : ℕ) (p : ℝ) (R : ℕ) (ℓ : Fin d → ℤ) : ℝ :=
  ∑ k ∈ annulus d R, annWeight d R k * ‖projPerp (freqVec k) (freqVec ℓ)‖ ^ 2 *
    (2 * latPow d p ℓ - latPow d p (ℓ + k) - latPow d p (ℓ - k))

/-- The lattice inequality behind `eq:fourier` (manuscript L616–L645): for `0 < p < 2` there are
`c > 0` and `R₀` with `annLatSum ≥ c min(|ℓ|², R²) |ℓ|^{-p}` for all `R ≥ R₀`, `ℓ ≠ 0`. -/
def AnnLatticeStmt : Prop :=
  ∀ (d : ℕ) (p : ℝ), 2 ≤ d → 0 < p → p < 2 →
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ ℓ : Fin d → ℤ, ℓ ≠ 0 →
      c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-p) ≤ annLatSum d p R ℓ

lemma gHat_eq_latPow (hd : 2 ≤ d) {s : ℝ} (hsd : s < (d : ℝ)) (a : ℝ) (m : Fin d → ℤ) :
    gHat d s a m = ((a * (2 * π) ^ (s - d) * latPow d (d - s) m : ℝ) : ℂ) := by
  rw [gHat_eq hd hsd a m]
  unfold latPow
  split_ifs with h
  · simp
  · congr 1
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), show -((d : ℝ) - s) = s - d by ring]
    ring

theorem annFourier_of_lattice (h : AnnLatticeStmt) : AnnFourierStmt := by
  intro d s a hd hs hsd ha
  obtain ⟨c, hc, R₀, hR⟩ := h d (d - s) hd (by linarith) (by linarith)
  set A : ℝ := a * (2 * π) ^ (s - d) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨4 * π ^ 2 * c, by positivity, max R₀ 1, fun R hR' ℓ hℓ => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR'
  have key := hR R (le_trans (le_max_left _ _) hR') ℓ hℓ
  rw [annTHat_eq hd hs hsd ha hR1, gHat_eq_latPow hd hsd a]
  simp only [gHat_eq_latPow hd hsd a]
  have hlat : latPow d (d - s) ℓ = ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)) := by simp [latPow, hℓ]
  have hsum : -(∑ k ∈ annulus d R, ((annWeight d R k * (4 * π ^ 2 *
      ‖projPerp (freqVec k) (freqVec ℓ)‖ ^ 2) : ℝ) : ℂ) *
      (((A * latPow d (d - s) (ℓ + k) : ℝ) : ℂ) + ((A * latPow d (d - s) (ℓ - k) : ℝ) : ℂ) -
        2 * ((A * latPow d (d - s) ℓ : ℝ) : ℂ))) =
      ((4 * π ^ 2 * A * annLatSum d (d - s) R ℓ : ℝ) : ℂ) := by
    unfold annLatSum
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum, ← Complex.ofReal_mul, Complex.real_le_real]
  rw [hlat] at *
  calc 4 * π ^ 2 * c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * (A * ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)))
      = 4 * π ^ 2 * A * (c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) *
          ‖freqVec ℓ‖ ^ (-((d : ℝ) - s))) := by ring
    _ ≤ 4 * π ^ 2 * A * annLatSum d (d - s) R ℓ := by gcongr

/-- `lem:ann` from the lattice inequality. -/
theorem ann_of_lattice (h : AnnLatticeStmt) : AnnStmt :=
  ann_of_parts annZero annPointwise (annFourier_of_lattice h)

end RieszPoincare.Providers.Ann
