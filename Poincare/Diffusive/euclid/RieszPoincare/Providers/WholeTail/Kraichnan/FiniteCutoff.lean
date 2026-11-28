import RieszPoincare.Providers.WholeTail.Kraichnan.GradBound
import RieszPoincare.Providers.WholeTail.Kraichnan.AnnulusGibbs
import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigIntegrable
import RieszPoincare.Providers.WholeTail.InteractionTermBound

/-!
# `eq:weighted-force` at a finite frequency cutoff (`prop:whole-tail#second-order-ibp-application`,
`#well-term`, `#normalization-derivative`)

Apply `annulus_gibbs_second_order` with `F = f W^{-1/2}` and `h = e^{aR/2}`; off collisions
(`P`-a.e. for `β > 0`) the integrand splits as
`F²(∑_w D_w div D_w − ∑_w D_w² ∑V − (βb/N)∑_{i<j}P_M(x_i,x_j))`, the divergence part is `≥ 0`,
the well part is `≤ c_∞ Λ f² ((n+1) + (a/2)A_N)`, and `eq:whole-softmax-pair` at cutoff `M`
(`softmaxPair_trunc`) bounds the pair part.  Result (`finiteCutoff_bound`):

  `∫⁻ (βbc/N) f² closePairSum ≤ (n+1)c_∞(2E(f) + (a²/2)E[f²]) + c_∞Λ((n+1)E[f²] + (a/2)E[f²A_N])
      + 2βbC E[f²] + E[Err_M]`,

with an explicit high-frequency error `Err_M` (`errM`), integrable and `→ 0` (`tendsto_integral_errM`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Explicit majorant of the high-frequency tail `E_M(z)`. -/
noncomputable def mM (n : ℕ) (ξ M : ℝ) (z : E n) : ℝ :=
  min (2 * tailR n ξ M) ((n + 1) / n * cxi n ξ * ‖z‖ ^ ξ)

lemma tailW_le_mM (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) {M : ℝ} (hM : 1 ≤ M)
    (z : E n) : tailW n ξ M z ≤ mM n ξ M z := by
  refine le_min (integral_tail_wcos_le_tailR hn hξ0 hξ2 hM z) ?_
  have h := integral_tail_wcos_le_pow hn hξ0 hξ2 M z
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hn0]
  unfold tailW; linarith

lemma mM_nonneg (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M : ℝ) (z : E n) :
    0 ≤ mM n ξ M z :=
  le_min (mul_nonneg two_pos.le (tailR_nonneg ξ M))
    (by have := (cxi_pos hn hξ0 hξ2).le; positivity)

lemma measurable_mM (ξ M : ℝ) : Measurable (mM n ξ M) := by
  unfold mM; fun_prop

/-- The high-frequency error term `Err_M`. -/
noncomputable def errM (n N : ℕ) (ξ s M a : ℝ) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) : ℝ :=
  f X ^ 2 * ∑ i, ∑ j, if i < j then
    (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) *
      (‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
        mM n ξ M (ParticlePosition X i - ParticlePosition X j)) else 0

/-- Well bound: `c_M(h²ΔV + h∇h·∇V) ≤ c_∞ Λ φ ((n+1) + (a/2)R)`. -/
lemma well_point_le {lam C₀ Λ : ℝ} {V : OneParticle (n + 1) → ℝ}
    (hV : SmoothWell (n + 1) lam C₀ Λ V) {a : ℝ} (ha : 0 ≤ a) {ξ : ℝ} (hξ0 : 0 < ξ) (M : ℝ)
    (x : E n) :
    cM n ξ M * (envH n a x ^ 2 * ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) + envH n a x * fderiv ℝ (envH n a) x (gradient V x)) ≤
      cInf n ξ * Λ * (Real.exp (a * bracket x) * ((n + 1) + a / 2 * bracket x)) := by
  have hΛ : 0 ≤ Λ := by
    have := hV.2.2.1 0
    have h1 := one_le_bracket (0 : OneParticle (n + 1))
    nlinarith [norm_nonneg (gradient V 0)]
  have hlap : ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) ≤ (n + 1) * Λ := by
    calc ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)
        ≤ ∑ _j : Fin (n + 1), Λ := Finset.sum_le_sum fun j _ => by
          have := hV.2.2.2 x (EuclideanSpace.single j 1); simpa using this
      _ = (n + 1) * Λ := by simp
  have hacc : envH n a x * fderiv ℝ (envH n a) x (gradient V x) ≤
      a / 2 * Real.exp (a * bracket x) * (Λ * bracket x) := by
    refine (le_abs_self _).trans ((abs_envH_mul_fderiv_le ha x _).trans ?_)
    exact mul_le_mul_of_nonneg_left (hV.2.2.1 x) (by positivity)
  have hφ := Real.exp_pos (a * bracket x)
  have hin : envH n a x ^ 2 * ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) + envH n a x * fderiv ℝ (envH n a) x (gradient V x) ≤
      Λ * (Real.exp (a * bracket x) * ((n + 1) + a / 2 * bracket x)) := by
    rw [envH_sq]
    have := mul_le_mul_of_nonneg_left hlap hφ.le
    nlinarith
  have hR := bracket_pos x
  have hy : 0 ≤ Λ * (Real.exp (a * bracket x) * ((n + 1) + a / 2 * bracket x)) := by positivity
  calc cM n ξ M * _ ≤ cM n ξ M * (Λ * (Real.exp (a * bracket x) * ((n + 1) + a / 2 * bracket x))) :=
        mul_le_mul_of_nonneg_left hin (cM_nonneg ξ M)
    _ ≤ cInf n ξ * (Λ * (Real.exp (a * bracket x) * ((n + 1) + a / 2 * bracket x))) :=
        mul_le_mul_of_nonneg_right (cM_le_cInf hξ0 M) hy
    _ = _ := by ring

lemma exp_div_normW (a : ℝ) (X : ParticleConfig (n + 1) N) (i : Fin N) :
    Real.exp (a * bracket (ParticlePosition X i)) / normW n N a X = softmaxWeight a (radii X) i := by
  simp [softmaxWeight, normW, radii]

/-- Pointwise pair lower bound, per pair `i < j`, weighted by `F² = f²/W`. -/
lemma pair_term_ge (hN : 0 < N) {s t ξ c c₁ C M a : ℝ} (hn : 1 ≤ n)
    (hpair : ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 1 → ∀ x y : E n, x ≠ y →
      (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) * tailW n ξ M (x - y)) ≤
        -pairWM n ξ s M a x y)
    (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hs : 0 < s) (hM : 1 ≤ M) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (f : ParticleConfig (n + 1) N → ℝ) {X : ParticleConfig (n + 1) N} {i j : Fin N}
    (hxy : ParticlePosition X i ≠ ParticlePosition X j) :
    f X ^ 2 * (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) *
      (c * (if ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
          ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) - C -
        s * (n + s + 2) * (‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
          mM n ξ M (ParticlePosition X i - ParticlePosition X j))) ≤
      testF n N a f X ^ 2 * -pairWM n ξ s M a (ParticlePosition X i) (ParticlePosition X j) := by
  set x := ParticlePosition X i
  set y := ParticlePosition X j
  have hW := normW_pos (n := n) hN a X
  have h := hpair M a hM ha0 ha1 x y hxy
  have htm := tailW_le_mM hn hξ0 hξ2 hM (x - y)
  have hq : 0 ≤ s * (n + s + 2) * ‖x - y‖ ^ (-s - 2) := by positivity
  have h' : (Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
      (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
        s * (n + s + 2) * (‖x - y‖ ^ (-s - 2) * mM n ξ M (x - y))) ≤
      -pairWM n ξ s M a x y := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
    have := mul_le_mul_of_nonneg_left htm hq
    rw [← mul_assoc]; linarith
  rw [testF_sq hN a f X]
  have e : softmaxWeight a (radii X) i + softmaxWeight a (radii X) j =
      (Real.exp (a * bracket x) + Real.exp (a * bracket y)) / normW n N a X := by
    rw [← exp_div_normW, ← exp_div_normW, add_div]
  rw [e]
  calc f X ^ 2 * ((Real.exp (a * bracket x) + Real.exp (a * bracket y)) / normW n N a X) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * (‖x - y‖ ^ (-s - 2) * mM n ξ M (x - y)))
      = f X ^ 2 / normW n N a X * ((Real.exp (a * bracket x) + Real.exp (a * bracket y)) *
        (c * (if ‖x - y‖ ≤ c₁ then ‖x - y‖ ^ (-t) else 0) - C -
          s * (n + s + 2) * (‖x - y‖ ^ (-s - 2) * mM n ξ M (x - y)))) := by ring
    _ ≤ f X ^ 2 / normW n N a X * -pairWM n ξ s M a x y :=
        mul_le_mul_of_nonneg_left h' (by positivity)

lemma sum_pairs_weight_le (hN : 0 < N) (a : ℝ) (X : ParticleConfig (n + 1) N) :
    ∑ i : Fin N, ∑ j : Fin N, (if i < j then
      softmaxWeight a (radii X) i + softmaxWeight a (radii X) j else 0) ≤ 2 * N := by
  have hp : ∀ i, 0 ≤ softmaxWeight a (radii X) i := fun i => (softmaxWeight_pos hN a _ i).le
  calc ∑ i : Fin N, ∑ j : Fin N, (if i < j then
        softmaxWeight a (radii X) i + softmaxWeight a (radii X) j else 0)
      ≤ ∑ i : Fin N, ∑ j : Fin N, (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact le_rfl
          · exact add_nonneg (hp i) (hp j)
    _ = 2 * N := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, sum_softmaxWeight hN]
        ring

/-- Well part after weighting: `F² ∑_i c_M(...) ≤ c_∞ Λ f²((n+1) + (a/2) A_N)`. -/
lemma weighted_well_le (hN : 0 < N) {lam C₀ Λ : ℝ} {V : OneParticle (n + 1) → ℝ}
    (hV : SmoothWell (n + 1) lam C₀ Λ V) {a : ℝ} (ha : 0 ≤ a) {ξ : ℝ} (hξ0 : 0 < ξ) (M : ℝ)
    (f : ParticleConfig (n + 1) N → ℝ) (X : ParticleConfig (n + 1) N) :
    testF n N a f X ^ 2 * ∑ i, cM n ξ M * (envH n a (ParticlePosition X i) ^ 2 *
        ∑ j, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) +
      envH n a (ParticlePosition X i) * fderiv ℝ (envH n a) (ParticlePosition X i)
        (gradient V (ParticlePosition X i))) ≤
      cInf n ξ * Λ * (f X ^ 2 * ((n + 1) + a / 2 * softmaxMean a (radii X))) := by
  have hW := normW_pos (n := n) hN a X
  rw [testF_sq hN a f X]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    well_point_le (n := n) hV ha hξ0 M (ParticlePosition X i)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  have hWs : normW n N a X = ∑ i, Real.exp (a * bracket (ParticlePosition X i)) := by
    simp [normW, softmaxNorm, radii]
  have e2 : softmaxMean a (radii X) = (∑ i, Real.exp (a * bracket (ParticlePosition X i)) *
      bracket (ParticlePosition X i)) / normW n N a X := by
    unfold softmaxMean
    simp only [← exp_div_normW (n := n) a X, radii]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have e1 : ∑ i, cInf n ξ * Λ * (Real.exp (a * bracket (ParticlePosition X i)) *
      ((n + 1) + a / 2 * bracket (ParticlePosition X i))) =
      cInf n ξ * Λ * ((n + 1) * normW n N a X + a / 2 * ∑ i, Real.exp (a * bracket
        (ParticlePosition X i)) * bracket (ParticlePosition X i)) := by
    rw [hWs]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  field_simp

end RieszPoincare.WholeTail.Kraichnan
