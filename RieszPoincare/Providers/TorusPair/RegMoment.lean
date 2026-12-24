module

public import RieszPoincare.Providers.TorusPair.RegSecond
public import RieszPoincare.Providers.TorusPair.ExponentT
public import RieszPoincare.Providers.Convex.TorusPairing

@[expose] public section

/-!
# The regularity `t`-moment bound (`eq:regularity-moment`, manuscript L537–L557) and the
`β`-weighted `u`-moment (`eq:regularity-moment#u-moment`, L559–L563)

Setting: `d ≥ 2`, `d-2 < s < d`, the periodic Riesz kernel `g = RieszKernel d s a 0`, the
reference `q = e^b` with `b = c + b₁ + b₂ + b₃` under the hypotheses of `thm:scoreextension`
with smooth summands (Lipschitz constants `≤ L`; `Δb₁ ≥ -κ`; `D²b₂ ≤ κ`; `[∇b₃]_{C^{0,α}} ≤ L`
when `α > 0`), `0 ≤ α ≤ 1`, `s + 1 - α < d`, and `t` as in `sec:pair#exponent-t`
(`max{u, s+1-α} < t < d`, `u = (d+s)/2`; the case `b₃ = 0` is the instance `α = 1`).

Route: for the radial cutoffs `K_n = [-n,n]^d ∖ {0}` of the weights `|k|^{-d-ξ}`,
`ξ = 2+s-t`, `eq:second` summed over the family (`family_second_bound`) and the background
bound (`background_lower`) give `-E[f² β N⁻¹ ∑_{i<j} S^{K_n} : D²G] ≤ R` uniformly in `n`;
dominated convergence (domination `C ρ^{-t}`, Gibbs integrable since `t < d`) passes to the
full family; `t_contraction` gives `c ρ^{-t} - C`; `ρ^{-p} ≤ ε ρ^{-t} + C_ε` absorbs the
pair sources.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `ρ^{-p} ≤ ε ρ^{-t} + C_ε` for `0 ≤ p < t`, `ε > 0`, `ρ ≥ 0`. -/
lemma rpow_absorb {p t ε : ℝ} (hp : 0 ≤ p) (hpt : p < t) (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ (-p) ≤ ε * r ^ (-t) + C := by
  set δ := ε ^ (t - p)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
  have hδε : δ ^ (t - p) = ε := Real.rpow_inv_rpow hε.le (by linarith)
  refine ⟨δ ^ (-p) + 1, by positivity, fun r hr => ?_⟩
  have ht0 : 0 ≤ ε * r ^ (-t) := mul_nonneg hε.le (Real.rpow_nonneg hr _)
  rcases hr.eq_or_lt with rfl | hr0
  · have := Real.zero_rpow_le_one (-p)
    have : 0 ≤ δ ^ (-p) := by positivity
    linarith
  by_cases hrδ : r ≤ δ
  · have e : r ^ (-p) = r ^ (t - p) * r ^ (-t) := by rw [← Real.rpow_add hr0]; congr 1; ring
    have h1 : r ^ (t - p) ≤ ε := hδε ▸ Real.rpow_le_rpow hr0.le hrδ (by linarith)
    have : r ^ (-p) ≤ ε * r ^ (-t) := by
      rw [e]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0.le _)
    linarith [show (0 : ℝ) ≤ δ ^ (-p) + 1 by positivity]
  · push Not at hrδ
    have : r ^ (-p) ≤ δ ^ (-p) := Real.rpow_le_rpow_of_nonpos hδ hrδ.le (by linarith)
    linarith

/-- `∑_{i<j} (k F_{ij} + c) = k ∑_{i<j} F_{ij} + c ∑_{i<j} 1`. -/
lemma pairSum_affine (F : Fin N → Fin N → ℝ) (k c : ℝ) :
    (∑ i, ∑ j, if i < j then k * F i j + c else 0) =
      k * (∑ i, ∑ j, if i < j then F i j else 0) + c * ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then (1 : ℝ) else 0) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma pairCount_le : (∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0)) ≤ (N : ℝ) ^ 2 := by
  calc _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by split_ifs <;> norm_num
    _ = (N : ℝ) ^ 2 := by simp; ring

lemma pairCount_nonneg : 0 ≤ (∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0)) :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- `∑_{i≠k} ρ_{ik}^{-t} = 2 ∑_{i<k} ρ_{ik}^{-t}`. -/
lemma offDiag_eq_two_lt (X : Configuration d N) (t : ℝ) :
    (∑ i, ∑ k, if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) =
      2 * ∑ i, ∑ k, if i < k then torusDist (X i) (X k) ^ (-t) else 0 := by
  rw [RieszPoincare.Providers.Convex.sum_sum_eq_two_mul_sum_lt'
    (fun i k => if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0)
    (fun i k => by
      by_cases h : i = k
      · subst h; rfl
      · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, if_true, torusDist_comm])
    (fun i => by simp)]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  by_cases h : i < k
  · simp [h, h.ne]
  · simp [h]

/-! ### Pair functionals -/

/-- `∑_{i<j} S(z_{ij}) : D²G(z_{ij})` at the shortest lifts `z_{ij}`. -/
noncomputable def pairContr (s a : ℝ) (S : (E d) → (E d) →L[ℝ] (E d)) (X : Configuration d N) : ℝ :=
  ∑ i, ∑ j, if i < j then hessPair (S (shortLift d (X i - X j)))
    (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)))
      (shortLift d (X i - X j))) else 0

/-- `∑_{i<j} ρ_{ij}^{-p}`. -/
noncomputable def pairPow (p : ℝ) (X : Configuration d N) : ℝ :=
  ∑ i, ∑ j, if i < j then torusDist (X i) (X j) ^ (-p) else 0

lemma pairPow_nonneg (p : ℝ) (X : Configuration d N) : 0 ≤ pairPow p X :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split_ifs
    · exact Real.rpow_nonneg (torusDist_nonneg _ _) _
    · rfl

lemma abs_pairContr_le {s a CH t : ℝ} {S : (E d) → (E d) →L[ℝ] (E d)}
    (hS : ∀ z : E d, (∀ j, |z j| ≤ 1 / 2) → |hessPair (S z)
      (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) z)| ≤
        CH * ‖z‖ ^ (-t)) (X : Configuration d N) :
    |pairContr s a S X| ≤ CH * pairPow t X := by
  unfold pairContr pairPow
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  · rw [torusDist_eq]; exact hS _ (abs_shortLift_le _)
  · simp

lemma tendsto_pairContr (hd : 2 ≤ d) {s a ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2)
    (X : Configuration d N) :
    Tendsto (fun n => pairContr s a (covSK (rieszWeight d ξ) (freqCut d n)) X) atTop
      (𝓝 (pairContr s a (covS (rieszWeight d ξ)) X)) := by
  unfold pairContr
  refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
  split_ifs
  · exact tendsto_hessPair_freqCut hd hξ0 hξ2 _ _
  · exact tendsto_const_nhds

lemma pairContr_contraction {s a t cc C₀ : ℝ}
    (hcontr : ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      hessPair (covS (rieszWeight d (2 + s - t)) z)
        (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) z) ≤
          -cc * ‖z‖ ^ (-t) + C₀)
    {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    pairContr s a (covS (rieszWeight d (2 + s - t))) X ≤
      -cc * pairPow t X + C₀ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0) := by
  rw [pairPow, ← pairSum_affine]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with hij
  · have hne : X i - X j ≠ 0 := sub_ne_zero.mpr fun h => hX ⟨i, j, hij, h⟩
    rw [torusDist_eq]
    exact hcontr _ (shortLift_ne_zero hne) (abs_shortLift_le _)
  · rfl

/-! ### Arithmetic -/

lemma cut_arith {T Hn an W κ L Cb β Ninv N Ia Eg D1 m : ℝ} (hm : m = 1) (han0 : 0 ≤ an)
    (hanW : an ≤ W) (hL : 0 ≤ L) (hCb : 0 ≤ Cb) (hβ : 0 ≤ β) (hNinv : 0 ≤ Ninv) (hN : 0 ≤ N)
    (hIa : 0 ≤ Ia) (hsec : T - Hn ≤ D1 * W * N * Eg)
    (hlow : -(an * κ * N * m) - 2 * (N * (an * L) ^ 2 * m + Eg) - 2 * (N * (3 * L) * (an * L) * m) -
      an * Cb * β * Ninv * Ia ≤ T) :
    -Hn ≤ D1 * W * N * Eg + W * |κ| * N + 2 * (N * (W * L) ^ 2 + Eg) +
      2 * (N * (3 * L) * (W * L)) + W * Cb * β * Ninv * Ia := by
  subst hm
  have e1 : an * κ * N ≤ W * |κ| * N := by
    have : an * κ ≤ W * |κ| :=
      (mul_le_mul_of_nonneg_left (le_abs_self κ) han0).trans
        (mul_le_mul_of_nonneg_right hanW (abs_nonneg κ))
    exact mul_le_mul_of_nonneg_right this hN
  have e2 : N * (an * L) ^ 2 ≤ N * (W * L) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hanW hL) 2) hN
  have e3 : N * (3 * L) * (an * L) ≤ N * (3 * L) * (W * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hanW hL) (by positivity)
  have e4 : an * Cb * β * Ninv * Ia ≤ W * Cb * β * Ninv * Ia := by
    have h0 : 0 ≤ Cb * β * Ninv * Ia := by positivity
    have := mul_le_mul_of_nonneg_right hanW h0
    linarith [show an * Cb * β * Ninv * Ia = an * (Cb * β * Ninv * Ia) by ring,
      show W * Cb * β * Ninv * Ia = W * (Cb * β * Ninv * Ia) by ring]
  simp only [mul_one] at hlow
  linarith

lemma moment_arith {cc C₀ W Cb ε C1 C2 κ L B β N Eg J np Ia H D1 : ℝ}
    (hcc : 0 < cc) (hW : 0 ≤ W) (hCb : 0 ≤ Cb) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (hN1 : 1 ≤ N) (hEg : 0 ≤ Eg) (hJ : 0 ≤ J) (hnp0 : 0 ≤ np) (hnpN : np ≤ N ^ 2)
    (hD1 : 0 ≤ D1) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hH : -H ≤ D1 * W * N * Eg + W * |κ| * N + 2 * (N * (W * L) ^ 2 + Eg) +
      2 * (N * (3 * L) * (W * L)) + W * Cb * β * N⁻¹ * Ia)
    (hcon : β * N⁻¹ * cc * J - β * N⁻¹ * C₀ * np ≤ -H)
    (hIa : Ia ≤ (2 + C1 + C2) * np + 2 * ε * J)
    (h2ε : 2 * ε * (W * Cb) ≤ cc / 2) :
    β / N ^ 2 * (2 * J) ≤ 4 / cc * (|W * |κ| + 2 * (W * L) ^ 2 + 6 * L * (W * L) +
      B * (|C₀| + W * Cb * (2 + C1 + C2))| + (D1 * W + 2)) * (1 + Eg) := by
  have hN0 : 0 < N := by linarith
  have hlam : 0 ≤ β * N⁻¹ := by positivity
  have hx : 0 ≤ β * N⁻¹ * J := mul_nonneg hlam hJ
  have hy : β * N⁻¹ * np ≤ B * N := by
    calc β * N⁻¹ * np ≤ β * N⁻¹ * N ^ 2 := mul_le_mul_of_nonneg_left hnpN hlam
      _ = β * N := by field_simp
      _ ≤ B * N := mul_le_mul_of_nonneg_right hβB hN0.le
  have hy0 : 0 ≤ β * N⁻¹ * np := mul_nonneg hlam hnp0
  have hWCb : 0 ≤ W * Cb := mul_nonneg hW hCb
  have hRS : W * Cb * β * N⁻¹ * Ia ≤ W * Cb * (2 + C1 + C2) * (β * N⁻¹ * np) +
      (2 * ε * (W * Cb)) * (β * N⁻¹ * J) := by
    have := mul_le_mul_of_nonneg_left hIa (mul_nonneg hWCb hlam)
    calc W * Cb * β * N⁻¹ * Ia = W * Cb * (β * N⁻¹) * Ia := by ring
      _ ≤ W * Cb * (β * N⁻¹) * ((2 + C1 + C2) * np + 2 * ε * J) := this
      _ = _ := by ring
  have hεx : (2 * ε * (W * Cb)) * (β * N⁻¹ * J) ≤ cc / 2 * (β * N⁻¹ * J) :=
    mul_le_mul_of_nonneg_right h2ε hx
  have hC0y : C₀ * (β * N⁻¹ * np) ≤ |C₀| * (B * N) := by
    have h1 : C₀ * (β * N⁻¹ * np) ≤ |C₀| * (β * N⁻¹ * np) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) hy0
    have h2 : |C₀| * (β * N⁻¹ * np) ≤ |C₀| * (B * N) :=
      mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    linarith
  have hWy : W * Cb * (2 + C1 + C2) * (β * N⁻¹ * np) ≤ W * Cb * (2 + C1 + C2) * (B * N) :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have hcx : β * N⁻¹ * cc * J - β * N⁻¹ * C₀ * np =
      cc * (β * N⁻¹ * J) - C₀ * (β * N⁻¹ * np) := by ring
  have hEN : 2 * Eg ≤ 2 * N * Eg := by nlinarith
  have hmain : cc / 2 * (β * N⁻¹ * J) ≤ N * ((W * |κ| + 2 * (W * L) ^ 2 + 6 * L * (W * L) +
      B * (|C₀| + W * Cb * (2 + C1 + C2))) + (D1 * W + 2) * Eg) := by
    have hK : N * ((W * |κ| + 2 * (W * L) ^ 2 + 6 * L * (W * L) +
        B * (|C₀| + W * Cb * (2 + C1 + C2))) + (D1 * W + 2) * Eg) =
        D1 * W * N * Eg + 2 * N * Eg + W * |κ| * N + 2 * (N * (W * L) ^ 2) +
        2 * (N * (3 * L) * (W * L)) + |C₀| * (B * N) + W * Cb * (2 + C1 + C2) * (B * N) := by
      ring
    rw [hK]
    linarith
  set K1 := W * |κ| + 2 * (W * L) ^ 2 + 6 * L * (W * L) + B * (|C₀| + W * Cb * (2 + C1 + C2))
  set KE := D1 * W + 2
  have hKE : 0 ≤ KE := by positivity
  have hKK : K1 + KE * Eg ≤ (|K1| + KE) * (1 + Eg) := by
    nlinarith [le_abs_self K1, abs_nonneg K1]
  have hxJ : β / N ^ 2 * (2 * J) = 2 * (β * N⁻¹ * J) / N := by field_simp
  rw [hxJ, div_le_iff₀ hN0]
  have h1 : 2 * (β * N⁻¹ * J) ≤ 4 / cc * (N * (K1 + KE * Eg)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcc]; linarith
  calc 2 * (β * N⁻¹ * J) ≤ 4 / cc * (N * (K1 + KE * Eg)) := h1
    _ ≤ 4 / cc * (N * ((|K1| + KE) * (1 + Eg))) := by gcongr
    _ = 4 / cc * (|K1| + KE) * (1 + Eg) * N := by ring

/-- Dominated passage to the limit in a uniform upper bound. -/
lemma limit_le_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {Fi bound : α → ℝ} {R : ℝ} (hF : ∀ n, Integrable (F n) μ)
    (hb : Integrable bound μ) (hbd : ∀ n x, ‖F n x‖ ≤ bound x)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (Fi x))) (hR : ∀ n, -∫ x, F n x ∂μ ≤ R) :
    Integrable Fi μ ∧ -∫ x, Fi x ∂μ ≤ R := by
  have hT := tendsto_integral_of_dominated_convergence bound (fun n => (hF n).aestronglyMeasurable)
    hb (fun n => ae_of_all _ (hbd n)) (ae_of_all _ hlim)
  refine ⟨Integrable.mono' hb (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hF n).aestronglyMeasurable) (ae_of_all _ hlim)) (ae_of_all _ fun x =>
      le_of_tendsto' (hlim x).norm fun n => hbd n x), le_of_tendsto' hT.neg hR⟩

/-! ### The cutoff family bound -/

/-- For each radial cutoff `K_n`, the summed `eq:second` and the background bound give
`-E[f² β N⁻¹ ∑_{i<j} S^{K_n} : D²G] ≤ R` with `R` independent of `n`. -/
theorem cutoff_bound (hd : 2 ≤ d) {s a κ α ξ : ℝ} (L : ℝ≥0) (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) (hα0 : 0 ≤ α) (hαd : s + 1 - α < d) (hξ0 : 0 < ξ)
    {Cb W : ℝ}
    (hback : ∀ (N : ℕ) (β : ℝ), 0 ≤ β →
      ∀ (c : ℝ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ),
      ContDiff ℝ ∞ (fun z => b₁ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)) →
      LipschitzWith L (fun z => b₁ (torusProj d z)) →
      LipschitzWith L (fun z => b₂ (torusProj d z)) →
      LipschitzWith L (fun z => b₃ (torusProj d z)) →
      (∀ z, -κ ≤ lapl (fun z => b₁ (torusProj d z)) z) →
      (∀ z u, fderiv ℝ (fderiv ℝ (fun z => b₂ (torusProj d z))) z u u ≤ κ * ‖u‖ ^ 2) →
      (0 < α → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
        fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ L * ‖z - z'‖ ^ α) →
      ∀ (A : ℝ), 0 ≤ A → ∀ f : Configuration d N → ℝ,
      ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)) →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β
      Integrable (fun X => f X ^ 2 * (A * ∑ i,
        lapl (fun z => c + b₁ (torusProj d z) + b₂ (torusProj d z) + b₃ (torusProj d z))
          (torusRep d (X i)))) P ∧
      -(A * κ * N * ∫ X, f X ^ 2 ∂P) -
          2 * (N * (A * L) ^ 2 * ∫ X, f X ^ 2 ∂P + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) -
          2 * (N * (3 * L) * (A * L) * ∫ X, f X ^ 2 ∂P) -
          A * Cb * β * (N : ℝ)⁻¹ * ∫ X, f X ^ 2 * ∑ i, ∑ j, (if i < j then
            2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0) ∂P ≤
        ∫ X, f X ^ 2 * (A * ∑ i,
          lapl (fun z => c + b₁ (torusProj d z) + b₂ (torusProj d z) + b₃ (torusProj d z))
            (torusRep d (X i))) ∂P)
    (hCb : 0 ≤ Cb) (hW0 : 0 ≤ W) (hW : ∀ F : Finset (Fin d → ℤ), ∑ k ∈ F, rieszWeight d ξ k ≤ W)
    {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (c : ℝ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ)
    (hb₁ : ContDiff ℝ ∞ (fun z => b₁ (torusProj d z)))
    (hb₂ : ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)))
    (hb₃ : ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)))
    (hL₁ : LipschitzWith L (fun z => b₁ (torusProj d z)))
    (hL₂ : LipschitzWith L (fun z => b₂ (torusProj d z)))
    (hL₃ : LipschitzWith L (fun z => b₃ (torusProj d z)))
    (hΔ₁ : ∀ z, -κ ≤ lapl (fun z => b₁ (torusProj d z)) z)
    (hD₂ : ∀ z u, fderiv ℝ (fderiv ℝ (fun z => b₂ (torusProj d z))) z u u ≤ κ * ‖u‖ ^ 2)
    (hH₃ : 0 < α → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
        fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ L * ‖z - z'‖ ^ α)
    (f : Configuration d N → ℝ) (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)))
    (hm : ∫ X, f X ^ 2 ∂(CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β) = 1)
    (Ev : (Fin d → ℤ) → Fin (d - 1) → E d) (hEo : ∀ k, Orthonormal ℝ (Ev k))
    (hcard : Fintype.card (Fin (d - 1)) + 1 = d) (hEk : ∀ k i, ⟪Ev k i, freqVec k⟫ = 0)
    (n : ℕ) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β
    Integrable (fun X => f X ^ 2 * (β * ((N : ℝ)⁻¹ *
      pairContr s a (covSK (rieszWeight d ξ) (freqCut d n)) X))) P ∧
    -∫ X, f X ^ 2 * (β * ((N : ℝ)⁻¹ *
        pairContr s a (covSK (rieszWeight d ξ) (freqCut d n)) X)) ∂P ≤
      ((d : ℝ) - 1) * W * N * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P + W * |κ| * N +
        2 * (N * (W * L) ^ 2 + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) +
        2 * (N * (3 * L) * (W * L)) + W * Cb * β * (N : ℝ)⁻¹ *
        ∫ X, f X ^ 2 * ∑ i, ∑ j, (if i < j then
          2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0) ∂P := by
  intro P
  have hd1 : 1 ≤ d := by omega
  set b : UnitAddTorus (Fin d) → ℝ := fun x => c + b₁ x + b₂ x + b₃ x
  have hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)) :=
    ((contDiff_const.add hb₁).add hb₂).add hb₃
  obtain ⟨-, hHi, hsec⟩ := family_second_bound (ι := Fin (d - 1)) (N := N) hd hs hsd ha hβ b hb
    (freqCut d n) (zero_not_mem_freqCut n) Ev hEo hcard hEk (rieszWeight d ξ)
    (rieszWeight_nonneg ξ) (freqCut_flip n ξ) (freqCut_swap n ξ) (hW _) f hf
  have hsc := (shear_covariance_scalar (freqCut d n) (zero_not_mem_freqCut n) Ev hEo hcard hEk
    (rieszWeight d ξ) (rieszWeight_nonneg ξ) (freqCut_flip n ξ) (freqCut_swap n ξ)).2 W (hW _)
  obtain ⟨-, hlow⟩ := hback N β hβ c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃
    (covScalar d (freqCut d n) (rieszWeight d ξ)) hsc.1 f hf
  refine ⟨hHi, ?_⟩
  have hdd : ((Fintype.card (Fin (d - 1)) : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Fintype.card_fin, Nat.cast_sub hd1]; simp
  rw [hdd] at hsec
  have hIa : 0 ≤ ∫ X, f X ^ 2 * ∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0) ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs
      · have := Real.rpow_nonneg (torusDist_nonneg (X i) (X j)) (-s)
        have := Real.rpow_nonneg (torusDist_nonneg (X i) (X j)) (-(s + 1 - α))
        linarith
      · rfl)
  exact cut_arith hm hsc.1 hsc.2 L.2 hCb hβ (by positivity) (Nat.cast_nonneg N) hIa hsec hlow

end RieszPoincare.Providers.TorusPair
