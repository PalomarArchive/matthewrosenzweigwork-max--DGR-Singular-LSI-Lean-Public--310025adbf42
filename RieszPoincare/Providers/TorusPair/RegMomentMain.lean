module

public import RieszPoincare.Providers.TorusPair.RegMoment

@[expose] public section

/-!
# `eq:regularity-moment` and `eq:regularity-moment#u-moment` (manuscript L537–L563)
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Integrated pair contraction (`sec:pair#t-contraction` under `f² P`). -/
lemma contraction_integral {P : Measure (Configuration d N)} [IsFiniteMeasure P]
    (hcoll : ∀ᵐ X ∂P, X ∉ CollisionSet d N) {f : Configuration d N → ℝ}
    (hf2 : Integrable (fun X => f X ^ 2) P) (hm : ∫ X, f X ^ 2 ∂P = 1) {s a t : ℝ}
    (hfT : Integrable (fun X => f X ^ 2 * pairPow t X) P) {β : ℝ} (hβ : 0 ≤ β) {cc C₀ : ℝ}
    (hcontr : ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      hessPair (covS (rieszWeight d (2 + s - t)) z)
        (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) z) ≤
          -cc * ‖z‖ ^ (-t) + C₀)
    (hFi : Integrable (fun X => f X ^ 2 * (β * ((N : ℝ)⁻¹ *
      pairContr s a (covS (rieszWeight d (2 + s - t))) X))) P) :
    β * (N : ℝ)⁻¹ * cc * ∫ X, f X ^ 2 * pairPow t X ∂P -
        β * (N : ℝ)⁻¹ * C₀ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0) ≤
      -∫ X, f X ^ 2 * (β * ((N : ℝ)⁻¹ *
        pairContr s a (covS (rieszWeight d (2 + s - t))) X)) ∂P := by
  set np : ℝ := ∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0)
  have hk : 0 ≤ β * (N : ℝ)⁻¹ := by positivity
  have hi : Integrable (fun X => β * (N : ℝ)⁻¹ * cc * (f X ^ 2 * pairPow t X) -
      β * (N : ℝ)⁻¹ * C₀ * np * f X ^ 2) P :=
    (hfT.const_mul _).sub (hf2.const_mul _)
  have h1 : ∫ X, (β * (N : ℝ)⁻¹ * cc * (f X ^ 2 * pairPow t X) -
      β * (N : ℝ)⁻¹ * C₀ * np * f X ^ 2) ∂P ≤ ∫ X, -(f X ^ 2 * (β * ((N : ℝ)⁻¹ *
      pairContr s a (covS (rieszWeight d (2 + s - t))) X))) ∂P := integral_mono_ae hi hFi.neg (by
    filter_upwards [hcoll] with X hX
    have hpt := pairContr_contraction (s := s) (a := a) (t := t) hcontr hX
    have := mul_le_mul_of_nonneg_left hpt (mul_nonneg (sq_nonneg (f X)) hk)
    nlinarith)
  rw [integral_neg, integral_sub (hfT.const_mul _) (hf2.const_mul _), integral_const_mul,
    integral_const_mul, hm, mul_one] at h1
  exact h1

/-- Absorption of the pair sources: `E[f² ∑_{i<j}(2 + ρ^{-s} + ρ^{-(s+1-α)})] ≤
(2 + C₁ + C₂) #pairs + 2ε E[f² ∑_{i<j} ρ^{-t}]`. -/
lemma absorb_integral {P : Measure (Configuration d N)} [IsFiniteMeasure P]
    {f : Configuration d N → ℝ} (hf2 : Integrable (fun X => f X ^ 2) P)
    (hm : ∫ X, f X ^ 2 ∂P = 1) {s t α ε C1 C2 : ℝ}
    (hfT : Integrable (fun X => f X ^ 2 * pairPow t X) P)
    (hSa : Integrable (fun X => f X ^ 2 * ∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0)) P)
    (habs1 : ∀ r : ℝ, 0 ≤ r → r ^ (-s) ≤ ε * r ^ (-t) + C1)
    (habs2 : ∀ r : ℝ, 0 ≤ r → r ^ (-(s + 1 - α)) ≤ ε * r ^ (-t) + C2) :
    ∫ X, f X ^ 2 * ∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0) ∂P ≤
      (2 + C1 + C2) * ∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0) +
        2 * ε * ∫ X, f X ^ 2 * pairPow t X ∂P := by
  set np : ℝ := ∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0)
  have hpt : ∀ X : Configuration d N, (∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0)) ≤
      2 * ε * pairPow t X + (2 + C1 + C2) * np := fun X => by
    rw [pairPow, ← pairSum_affine]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs
    · have := habs1 _ (torusDist_nonneg (X i) (X j))
      have := habs2 _ (torusDist_nonneg (X i) (X j))
      linarith
    · rfl
  have hi : Integrable (fun X => 2 * ε * (f X ^ 2 * pairPow t X) + (2 + C1 + C2) * np * f X ^ 2) P :=
    (hfT.const_mul _).add (hf2.const_mul _)
  have h1 := integral_mono hSa hi fun X => by
    have := mul_le_mul_of_nonneg_left (hpt X) (sq_nonneg (f X))
    simp only
    nlinarith
  rw [integral_add (hfT.const_mul _) (hf2.const_mul _), integral_const_mul, integral_const_mul,
    hm, mul_one] at h1
  linarith

/-- **eq:regularity-moment.**  Under the hypotheses of `thm:scoreextension` with smooth summands
(`b = c + b₁ + b₂ + b₃`, Lipschitz constants `≤ L`, `Δb₁ ≥ -κ`, `D²b₂ ≤ κ`,
`[∇b₃]_{C^{0,α}} ≤ L` if `α > 0`, `0 ≤ α ≤ 1`, `s+1-α < d`) and `t` from `sec:pair#exponent-t`
(`max{(d+s)/2, s+1-α} < t < d`), there is `C` (depending only on `d, s, a, B, L, κ, α, t`)
such that for all `N ≥ 2`, `0 ≤ β ≤ B` and smooth `f` with `E_P[f²] = 1`:
`I_t = (β/N²) E_P[f² ∑_{i≠k} ρ_{ik}^{-t}] ≤ C (1 + E_P(f))`, `E_P(f) = E_P[|∇_{X_N} f|²]`,
`ρ` the torus distance, `P` the canonical law of the periodic Riesz kernel with `q = e^b`. -/
theorem regularity_moment (hd : 2 ≤ d) {s a B κ α t : ℝ} (L : ℝ≥0)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαd : s + 1 - α < d)
    (ht : max (((d : ℝ) + s) / 2) (s + 1 - α) < t) (htd : t < d) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ (c : ℝ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ),
      ContDiff ℝ ∞ (fun z => b₁ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)) →
      LipschitzWith L (fun z => b₁ (torusProj d z)) →
      LipschitzWith L (fun z => b₂ (torusProj d z)) →
      LipschitzWith L (fun z => b₃ (torusProj d z)) →
      (∀ z, -κ ≤ ∑ j, fderiv ℝ (fderiv ℝ (fun z => b₁ (torusProj d z))) z
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
      (∀ z u, fderiv ℝ (fderiv ℝ (fun z => b₂ (torusProj d z))) z u u ≤ κ * ‖u‖ ^ 2) →
      (0 < α → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
        fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ L * ‖z - z'‖ ^ α) →
      ∀ f : Configuration d N → ℝ, f ∈ SmoothCore d N →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β
      ∫ X, f X ^ 2 ∂P = 1 →
      β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
          ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) ∂P ≤
        C * (1 + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by linarith
  have hst : s < t := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans_lt ht).le
  have hp3 : s + 1 - α < t := (le_max_right _ _).trans_lt ht
  have hξ0 : 0 < 2 + s - t := by linarith
  have hξ2 : 2 + s - t < 2 := by linarith
  obtain ⟨Cb, hCb, hback⟩ := background_lower (κ := κ) hd L hs hsd ha hα0 hαd
  obtain ⟨cc, hcc, C₀, hcontr⟩ := t_contraction hd hs hsd hst htd ha
  obtain ⟨CH, hCH, hHb⟩ := hessPair_cell_bound hd hs hsd hst htd ha
  obtain ⟨W, hW0, hW⟩ := rieszWeight_sum_le hd1 hξ0
  set ε := cc / (4 * (W * Cb + 1))
  have hWCb : 0 ≤ W * Cb := mul_nonneg hW0 hCb
  have hε : 0 < ε := by positivity
  have h2ε : 2 * ε * (W * Cb) ≤ cc / 2 := by
    have key : 2 * ε * (W * Cb) = cc / 2 * (W * Cb / (W * Cb + 1)) := by
      simp only [ε]; field_simp; ring
    rw [key]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨C1, hC1, habs1⟩ := rpow_absorb hs0.le hst hε
  obtain ⟨C2, hC2, habs2⟩ := rpow_absorb (p := s + 1 - α) (by linarith) hp3 hε
  refine ⟨4 / cc * (|W * |κ| + 2 * (W * L) ^ 2 + 6 * L * (W * L) +
      B * (|C₀| + W * Cb * (2 + C1 + C2))| + (((d : ℝ) - 1) * W + 2)), ?_⟩
  intro N hN β hβ hβB c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ f hfS P hm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hfS' : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hfS
  have hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)) := hfS'.of_le (by simp)
  have hb : ContDiff ℝ ∞ (fun z => (fun x => c + b₁ x + b₂ x + b₃ x) (torusProj d z)) :=
    ((contDiff_const.add hb₁).add hb₂).add hb₃
  obtain ⟨-, hq0, -, hqm, Q, hqQ⟩ := expRef_facts (b := fun x => c + b₁ x + b₂ x + b₃ x) hb
  have : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  have hfm : Measurable f := measurable_of_lift hf.continuous
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hf.continuous
  have hf2 : Integrable (fun X => f X ^ 2) P :=
    integrable_of_abs_le (hfm.pow_const 2) (C := Cf ^ 2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
  have hEg : 0 ≤ ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  choose Ev hEo hEk using fun k => exists_perp_onb hd1 k
  have hcard : Fintype.card (Fin (d - 1)) + 1 = d := by simp; omega
  have hcut := cutoff_bound hd L hs hsd ha hα0 hαd hξ0 hback hCb hW0 hW hβ c b₁ b₂ b₃
    hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ f hf hm Ev hEo hcard hEk
  have hT : Integrable (pairPow (N := N) t) P := integrable_pairSum fun i j hij =>
    integrable_torusDist_rpow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ htd hij.ne
  have hfT : Integrable (fun X => f X ^ 2 * pairPow t X) P := integrable_sq_mul hfm hCf hT
  have hbound : Integrable (fun X => Cf ^ 2 * (β * ((N : ℝ)⁻¹ * (CH * pairPow t X)))) P :=
    ((hT.const_mul CH).const_mul _ |>.const_mul _).const_mul _
  have hbd : ∀ n X, ‖f X ^ 2 * (β * ((N : ℝ)⁻¹ *
      pairContr s a (covSK (rieszWeight d (2 + s - t)) (freqCut d n)) X))‖ ≤
      Cf ^ 2 * (β * ((N : ℝ)⁻¹ * (CH * pairPow t X))) := fun n X => by
    have h1 := abs_pairContr_le (fun z hz => (hHb z hz).1 (freqCut d n)) X
    have hf2b : f X ^ 2 ≤ Cf ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg hβ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    have h0 : 0 ≤ β * ((N : ℝ)⁻¹ * |pairContr s a
        (covSK (rieszWeight d (2 + s - t)) (freqCut d n)) X|) := by positivity
    exact mul_le_mul hf2b (by gcongr) h0 (sq_nonneg _)
  have hlim : ∀ X, Tendsto (fun n => f X ^ 2 * (β * ((N : ℝ)⁻¹ *
      pairContr s a (covSK (rieszWeight d (2 + s - t)) (freqCut d n)) X))) atTop
      (𝓝 (f X ^ 2 * (β * ((N : ℝ)⁻¹ * pairContr s a (covS (rieszWeight d (2 + s - t))) X)))) :=
    fun X => tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_pairContr hd hξ0 hξ2 X)))
  obtain ⟨hFi, hFR⟩ := limit_le_of_dominated (fun n => (hcut n).1) hbound hbd hlim
    (fun n => (hcut n).2)
  have hcon := contraction_integral (ae_not_collision_canonical hd1 _ _ β) hf2 hm hfT hβ
    hcontr hFi
  have hSa : Integrable (fun X => f X ^ 2 * ∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0)) P := by
    refine integrable_sq_mul hfm hCf (integrable_pairSum fun i j hij => ?_)
    exact ((integrable_const 2).add (integrable_torusDist_rpow hd hs hsd ha hβ hqm
      (fun x => (hq0 x).le) hqQ hsd hij.ne)).add (integrable_torusDist_rpow hd hs hsd ha hβ hqm
      (fun x => (hq0 x).le) hqQ hαd hij.ne)
  have hIa := absorb_integral hf2 hm hfT hSa habs1 habs2
  have hgoal : ∫ X, f X ^ 2 * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) ∂P =
      2 * ∫ X, f X ^ 2 * pairPow t X ∂P := by
    rw [← integral_const_mul]
    congr 1; funext X
    rw [offDiag_eq_two_lt, pairPow]; ring
  rw [hgoal]
  have hdd : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  exact moment_arith hcc hW0 hCb L.2 hβ hβB hN1 hEg
    (integral_nonneg fun X => mul_nonneg (sq_nonneg _) (pairPow_nonneg t X)) pairCount_nonneg
    pairCount_le hdd hC1 hC2 hFR hcon hIa h2ε

/-- **eq:regularity-moment#u-moment.**  Under the same hypotheses (without `t`), the
`β`-weighted `u`-moment, `u = (d+s)/2`, satisfies
`(β/N²) E_P[f² ∑_{i≠k} ρ_{ik}^{-u}] ≤ C (1 + E_P(f))`. -/
theorem regularity_u_moment (hd : 2 ≤ d) {s a B κ α : ℝ} (L : ℝ≥0)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαd : s + 1 - α < d) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ (c : ℝ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ),
      ContDiff ℝ ∞ (fun z => b₁ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)) →
      LipschitzWith L (fun z => b₁ (torusProj d z)) →
      LipschitzWith L (fun z => b₂ (torusProj d z)) →
      LipschitzWith L (fun z => b₃ (torusProj d z)) →
      (∀ z, -κ ≤ ∑ j, fderiv ℝ (fderiv ℝ (fun z => b₁ (torusProj d z))) z
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
      (∀ z u, fderiv ℝ (fderiv ℝ (fun z => b₂ (torusProj d z))) z u u ≤ κ * ‖u‖ ^ 2) →
      (0 < α → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
        fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ L * ‖z - z'‖ ^ α) →
      ∀ f : Configuration d N → ℝ, f ∈ SmoothCore d N →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β
      ∫ X, f X ^ 2 ∂P = 1 →
      β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
          ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-(((d : ℝ) + s) / 2)) else 0) ∂P ≤
        C * (1 + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) := by
  obtain ⟨t, ht, htd, -, -, -⟩ := exponent_t (d : ℝ) s α hs hsd hαd
  obtain ⟨C, hC⟩ := regularity_moment hd L hs hsd ha hα0 hα1 hαd ht htd (B := B) (κ := κ)
  set u := ((d : ℝ) + s) / 2
  have hut : u < t := (le_max_left _ _).trans_lt ht
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 < u := by simp only [u]; linarith
  set M := (√(d : ℝ)) ^ (t - u)
  refine ⟨M * C, ?_⟩
  intro N hN β hβ hβB c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ f hfS P hm
  have hmain := hC N hN β hβ hβB c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ f hfS hm
  have hd1 : 1 ≤ d := by omega
  have hfS' : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hfS
  have hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)) := hfS'.of_le (by simp)
  have hb : ContDiff ℝ ∞ (fun z => (fun x => c + b₁ x + b₂ x + b₃ x) (torusProj d z)) :=
    ((contDiff_const.add hb₁).add hb₂).add hb₃
  obtain ⟨-, hq0, -, hqm, Q, hqQ⟩ := expRef_facts (b := fun x => c + b₁ x + b₂ x + b₃ x) hb
  have : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  have hfm : Measurable f := measurable_of_lift hf.continuous
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hf.continuous
  have hM0 : 0 ≤ M := by positivity
  -- pointwise comparison `ρ^{-u} ≤ M ρ^{-t}`
  have hpt : ∀ r : ℝ, 0 ≤ r → r ≤ √(d : ℝ) → r ^ (-u) ≤ M * r ^ (-t) := fun r hr hrd => by
    rcases hr.eq_or_lt with rfl | hr0
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; simp
    · have e : r ^ (-u) = r ^ (t - u) * r ^ (-t) := by rw [← Real.rpow_add hr0]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr0.le hrd (by linarith))
        (Real.rpow_nonneg hr0.le _)
  have hoff : ∀ (p : ℝ), p < d → Integrable (fun X : Configuration d N => f X ^ 2 *
      ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-p) else 0)) P := fun p hp => by
    refine integrable_sq_mul hfm hCf (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k _ => ?_)
    by_cases h : i ≠ k
    · simp only [if_pos h]
      exact integrable_torusDist_rpow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ hp h
    · simp only [if_neg h]; exact integrable_zero _ _ _
  have hle : ∫ X, f X ^ 2 *
      ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) ∂P ≤
      M * ∫ X, f X ^ 2 *
      ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono (hoff u (by linarith)) ((hoff t htd).const_mul M) fun X => ?_
    simp only
    rw [← mul_assoc, mul_comm M, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · exact hpt _ (torusDist_nonneg _ _) (torusDist_le_sqrt _ _)
    · simp
  have hk : 0 ≤ β / (N : ℝ) ^ 2 := by positivity
  calc β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
        ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) ∂P
      ≤ β / (N : ℝ) ^ 2 * (M * ∫ X, f X ^ 2 *
        ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) ∂P) :=
        mul_le_mul_of_nonneg_left hle hk
    _ = M * (β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
        ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) ∂P) := by ring
    _ ≤ M * (C * (1 + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P)) :=
        mul_le_mul_of_nonneg_left hmain hM0
    _ = M * C * (1 + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) := by ring

end RieszPoincare.Providers.TorusPair
