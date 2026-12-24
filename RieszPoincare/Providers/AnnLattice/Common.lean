module

public import RieszPoincare.Providers.AnnLattice.Moments
public import RieszPoincare.Providers.AnnLattice.Taylor

@[expose] public section

/-!
# Common rewriting of the annular lattice sum
-/

open Real Finset

namespace RieszPoincare.Providers.AnnLattice

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.Ann

variable {d : ℕ}

lemma freqVec_zero' : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]

lemma latPow_eq {p : ℝ} (hp : 0 < p) (m : Fin d → ℤ) : latPow d p m = ‖freqVec m‖ ^ (-p) := by
  unfold latPow
  split_ifs with h
  · subst h
    rw [freqVec_zero', norm_zero, Real.zero_rpow (neg_ne_zero.2 hp.ne')]
  · rfl

/-- The annular sum written with Euclidean vectors. -/
lemma annLatSum_eq {p : ℝ} (hp : 0 < p) (R : ℕ) (ℓ : Fin d → ℤ) :
    annLatSum d p R ℓ = ((annulus d R).card : ℝ)⁻¹ * ∑ k ∈ annulus d R,
      ‖projPerp (freqVec k) (freqVec ℓ)‖ ^ 2 * (2 * ‖freqVec ℓ‖ ^ (-p) -
        ‖freqVec ℓ + freqVec k‖ ^ (-p) - ‖freqVec ℓ - freqVec k‖ ^ (-p)) := by
  unfold annLatSum annWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [latPow_eq hp, latPow_eq hp, latPow_eq hp, freqVec_add, freqVec_sub]
  ring

lemma card_annulus_pos (hd : 1 ≤ d) (R : ℕ) : (0 : ℝ) < (annulus d R).card := by
  exact_mod_cast (annulus_nonempty hd).card_pos

/-- `‖c v‖^{-p} = c^{-p} ‖v‖^{-p}` for `c > 0` (also at `v = 0`). -/
lemma norm_smul_rpow_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (v : E) (p : ℝ) : ‖c • v‖ ^ (-p) = c ^ (-p) * ‖v‖ ^ (-p) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _)]

end RieszPoincare.Providers.AnnLattice
