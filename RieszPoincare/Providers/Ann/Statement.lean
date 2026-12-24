module

public import RieszPoincare.Providers.TorusPair.RegCommon

@[expose] public section

/-!
# Statement of `lem:ann` (the annulus lemma; manuscript L578–L587, proof L588–L645)

Source (`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L578–L587):

> For all sufficiently large integers `R` take `w_k` uniform of total mass one on
> `R ≤ |k| ≤ 2R`, and set `T_R = S_w : D²g`. Then `T̂_R(0) = 0`,
> `|T_R(z)| ≤ C_R (1 + |z|^{-s})`, and
> `-T̂_R(ℓ) ≥ c min(|ℓ|², R²) ĝ(ℓ)` (`ℓ ≠ 0`), with `c > 0` independent of `R`.

Standing hypotheses of §2 (L1912, and the frozen torus statements): `d ≥ 2`, `d - 2 < s < d`,
`g = RieszKernel d s a 0` with `a = a_{d,s} > 0` (`eq:periodic-kernel`, L64–L67).

Carriers (audited torus infrastructure):
* `S_w(z) = 2 ∑_{k≠0} w_k (1 - cos 2πk·z) P_k` (L420–L424) with `w_k = annWeight d R k`
  (`= 1/#annulus`) on `annulus d R = {k ∈ ℤ^d : R ≤ |k| ≤ 2R}` and `0` off it, i.e. the partial
  covariance `covSK (annWeight d R) (annulus d R)`;
* `D²g(z)` is the second Fréchet derivative of the lift `G = g ∘ torusProj` at the centred
  representative `z̃ = shortLift d z ∈ [-1/2,1/2)^d` (`T_R` is periodic, any lift gives the same
  value off the lattice); `A : B = tr(Aᵀ B)` is `hessPair`;
* `|z|` is the torus distance to `0`, `‖shortLift d z‖`; `|ℓ| = ‖freqVec ℓ‖`;
* `T̂_R(ℓ)`, `ĝ(ℓ)` are Mathlib's `UnitAddTorus.mFourierCoeff` of the complexified functions.
  Both functions are real and even, so their coefficients are real; the inequality
  `-T̂_R(ℓ) ≥ c min(|ℓ|²,R²) ĝ(ℓ)` is stated in `ℂ` with `ComplexOrder`
  (`z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im`).
-/

open MeasureTheory
open scoped ComplexOrder

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair RieszPoincareDraft

/-- The lift `G = g ∘ torusProj : ℝ^d → ℝ` of the periodic Riesz kernel `g = RieszKernel d s a 0`. -/
noncomputable def kernelLift (d : ℕ) (s a : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RieszKernel d s a 0 (torusProj d y)

/-- `T_R(z) = S_w(z) : D²g(z)` for the annular weights `w_k = 1/#{R ≤ |k| ≤ 2R}` on
`R ≤ |k| ≤ 2R` (manuscript L579–L580). -/
noncomputable def annT (d : ℕ) (s a : ℝ) (R : ℕ) (z : UnitAddTorus (Fin d)) : ℝ :=
  hessPair (covSK (annWeight d R) (annulus d R) (shortLift d z))
    (fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d z))

/-- `T̂_R(ℓ)`. -/
noncomputable def annTHat (d : ℕ) (s a : ℝ) (R : ℕ) (ℓ : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun z => (annT d s a R z : ℂ)) ℓ

/-- `ĝ(ℓ)` for `g = RieszKernel d s a 0`. -/
noncomputable def gHat (d : ℕ) (s a : ℝ) (ℓ : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun z => (RieszKernel d s a 0 z : ℂ)) ℓ

/-- **lem:ann** (manuscript L578–L587), exact source statement: for `d ≥ 2`, `d-2 < s < d`,
`a > 0`, there are `c > 0` and `R₀` such that for every integer `R ≥ R₀`:
`T̂_R(0) = 0`; `|T_R(z)| ≤ C_R (1 + |z|^{-s})` for `z ≠ 0` with some `C_R`; and
`-T̂_R(ℓ) ≥ c min(|ℓ|², R²) ĝ(ℓ)` for every `ℓ ≠ 0` (`c` independent of `R`). -/
def AnnStmt : Prop :=
  ∀ (d : ℕ) (s a : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < (d : ℝ) → 0 < a →
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      annTHat d s a R 0 = 0 ∧
      (∃ C : ℝ, ∀ z : UnitAddTorus (Fin d), z ≠ 0 →
        |annT d s a R z| ≤ C * (1 + ‖shortLift d z‖ ^ (-s))) ∧
      ∀ ℓ : Fin d → ℤ, ℓ ≠ 0 →
        (((c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) : ℝ) : ℂ) * gHat d s a ℓ ≤ -annTHat d s a R ℓ)

/-- Part 1 of `lem:ann` (L580): `T̂_R(0) = 0` for all sufficiently large integers `R`. -/
def AnnZeroStmt : Prop :=
  ∀ (d : ℕ) (s a : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < (d : ℝ) → 0 < a →
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → annTHat d s a R 0 = 0

/-- Part 2 of `lem:ann` (L580): `|T_R(z)| ≤ C_R (1 + |z|^{-s})` for all sufficiently large
integers `R`. -/
def AnnPointwiseStmt : Prop :=
  ∀ (d : ℕ) (s a : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < (d : ℝ) → 0 < a →
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ C : ℝ, ∀ z : UnitAddTorus (Fin d), z ≠ 0 →
      |annT d s a R z| ≤ C * (1 + ‖shortLift d z‖ ^ (-s))

/-- Part 3 of `lem:ann` (`eq:fourier`, L581–L584): `-T̂_R(ℓ) ≥ c min(|ℓ|², R²) ĝ(ℓ)` for
`ℓ ≠ 0` and all sufficiently large integers `R`, with `c > 0` independent of `R`. -/
def AnnFourierStmt : Prop :=
  ∀ (d : ℕ) (s a : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < (d : ℝ) → 0 < a →
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ ℓ : Fin d → ℤ, ℓ ≠ 0 →
      (((c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) : ℝ) : ℂ) * gHat d s a ℓ ≤ -annTHat d s a R ℓ)

/-- `lem:ann` is the conjunction of its three parts. -/
theorem ann_of_parts (h1 : AnnZeroStmt) (h2 : AnnPointwiseStmt) (h3 : AnnFourierStmt) :
    AnnStmt := by
  intro d s a hd hs hsd ha
  obtain ⟨R₁, h1⟩ := h1 d s a hd hs hsd ha
  obtain ⟨R₂, h2⟩ := h2 d s a hd hs hsd ha
  obtain ⟨c, hc, R₃, h3⟩ := h3 d s a hd hs hsd ha
  refine ⟨c, hc, max R₁ (max R₂ R₃), fun R hR => ⟨h1 R ?_, h2 R ?_, h3 R ?_⟩⟩ <;> omega

end RieszPoincare.Providers.Ann
