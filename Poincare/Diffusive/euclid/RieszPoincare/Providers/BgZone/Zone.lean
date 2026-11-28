import RieszPoincare.Providers.BgZone.Basic
import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigIntegrable

set_option autoImplicit false

/-!
# Lane (a+b): the C3 zone sums of `cor:Rperturb#local-background-terms` (`PBgZoneStep`)

Source L3604–L3627.  Fix a cell `(j, c)`, `r = side j ≤ r₁`, `K = K_j ≥ 1`, `λ = K/r`,
`q = b₀ r^{2−ξ}`, `γ = q a_λ χ` (`bgGamma`) and `Z = γ∇b`.  By `abs_inner_gradient_pair_le` and
the split `Zᵢ − Z_l = γᵢ(uᵢ − u_l) + (γᵢ − γ_l)u_l` (`BgIbp.norm_gField_sub_le`), the pair source
is bounded off collisions by `(sbβ/N) ∑_{i<l} ρ^{-s-1}(|γᵢ| |uᵢ − u_l| + |γᵢ − γ_l| L)`.

* **(a) coefficients** (`eq:eu-local-background-coeff`): `0 ≤ q a_λ ≤ b₀ C_a r² K^{−ξ}`
  (`RshearStep`, `side_rpow_lam`), and `|χ(x) − χ(y)| ≤ C₁ χ(x) ρ/r` for `ρ ≤ r`
  (`abs_chiP_sub_le`, from `abs_profH_sub_le` and `profH_le_of_near`).
* **(b) close pairs** `ρ ≤ c₀r/K` (`close_pair_le`): the Hölder bound `|uᵢ − u_l| ≤ 2Lρ^α`
  (`norm_fderiv_sub_le_holder`, `ρ < 1`) and the two positive exponents `1 + α − ξ`, `2 − ξ`
  give the ratio `≤ b₀C_aL(2 + C₁) r` to the reserved gain `b₀ r^{2−ξ} χᵢ ρ^{−t}`, which is
  `≤ c₁/s` for `r ≤ r₁`.
* **(b) band and far pairs** `ρ > c₀r/K` (`far_pair_le`): `≤ 3L(|γᵢ| + |γ_l|)ρ^{-s-1}`;
  after symmetrization (`sum_pairs_le`) each particle sees the band `c₀r/K < ρ < r` (at most
  `A N r^u` neighbours, `PopBound`) and the shells `ρ ≥ r` (`NeighborSumStep`, `s + 1 > u`,
  including the shells beyond one through `N`), and `∑ᵢ χᵢ ≤ C_χ A N r^u` (`ChiSumStep`),
  `A = C L♯` (`BallPopulationStep`).  This gives `C B L♯² m_r (K^{s+2} r^{u−s} + K^{−ξ} r^{1+u−s})`.

Integration (`pBgZoneStep`): the pointwise bound holds off collisions (`P`-null for `β > 0`;
for `β = 0` the pair term vanishes); the singular gain `F² ρ^{−t}` is integrable since
`t = 2 + s − ξ < d` (`integrable_gibbs_mul_rpow`), and `F² L♯²` by `integrable_sq_mul_Locc_sq`.
-/

open MeasureTheory Real Filter
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgZone

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-! ### (a) one-particle bounds -/

/-- Hölder increment of the background force: `|∇b(x) − ∇b(y)| ≤ 2Lρ^α` for `ρ < 1`
(`ρ^α = 1` at `α = 0`). -/
lemma norm_fderiv_sub_le_holder {L α : ℝ} (hα0 : 0 ≤ α) {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) (x y : E n) (hxy : ‖x - y‖ < 1) :
    ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ 2 * L * ‖x - y‖ ^ α := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  rcases hα0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.rpow_zero, mul_one]
    refine (norm_sub_le _ _).trans ?_
    linarith [hw.2.1 x, hw.2.1 y]
  · have := hw.2.2 hpos x y (by rw [dist_eq_norm]; exact hxy)
    have : 0 ≤ L * ‖x - y‖ ^ α := mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _)
    linarith

/-- `|χ(x) − χ(y)| ≤ C₁ χ(x) ρ/r` for `ρ = |x − y| ≤ r`,
`C₁ = (d/4) 17^{d/4} (1 + 17^{d/4})`. -/
lemma abs_chiP_sub_le (j : ℕ) (c : E n) {x y : E n} (hxy : ‖x - y‖ ≤ side j) :
    |chiP j c x - chiP j c y| ≤
      ((n + 1 : ℕ) : ℝ) / 4 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) *
        (1 + (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4)) * (chiP j c x * ‖x - y‖ / side j) := by
  have hr := WholeRmeso.side_pos j
  have h1 := abs_profH_sub_le j c hxy
  have h2 : profH j c y ≤ (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * profH j c x :=
    profH_le_of_near j c (by have := norm_nonneg (x - c); linarith)
  have hx0 := profH_pos j c x
  have hy0 := profH_pos j c y
  have e : chiP j c x - chiP j c y =
      (profH j c x - profH j c y) * (profH j c x + profH j c y) := by
    simp only [chiP]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < profH j c x + profH j c y)]
  have h17 : 0 ≤ (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) := by positivity
  calc |profH j c x - profH j c y| * (profH j c x + profH j c y)
      ≤ (((n + 1 : ℕ) : ℝ) / 4 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * profH j c x *
          ‖x - y‖ / side j) * (profH j c x + (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * profH j c x) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = _ := by simp only [chiP]; ring

/-- `0 ≤ q a_λ ≤ b₀ C_a r² K^{−ξ}` for `q = b₀ r^{2−ξ}`, `λ = K/r`. -/
lemma qa_le {ξ b₀ Ca K : ℝ} (hb₀ : 0 ≤ b₀) (hK : 0 < K) (j : ℕ)
    (ha : aLoc n ξ (K / side j) ≤ Ca * (K / side j) ^ (-ξ)) :
    b₀ * side j ^ (2 - ξ) * aLoc n ξ (K / side j) ≤ b₀ * Ca * side j ^ 2 * K ^ (-ξ) := by
  have hr := WholeRmeso.side_pos j
  have h := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ b₀ * side j ^ (2 - ξ))
  have e : b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ)) =
      b₀ * Ca * (side j ^ (2 - ξ) * (K / side j) ^ (-ξ)) := by ring
  rw [e, side_rpow_lam j hK, Real.rpow_two] at h
  linarith

/-! ### (b) per-pair bounds -/

/-- **Close pairs.** With `|γ(x)| ≤ M r² χ`, `|γ(x) − γ(y)| ≤ M r² C₁ χ ρ/r`,
`|∇b(x) − ∇b(y)| ≤ 2Lρ^α`, `ρ ≤ r ≤ 1`, `ξ < 1 + α`, `ξ < 2`:
`ρ^{-s-1}(|γ(x)||Δu| + |Δγ|L) ≤ M L (2 + C₁) r · r^{2−ξ} χ ρ^{−(2+s−ξ)}`. -/
lemma close_pair_le {ρ r s ξ α L C₁ M χ gx gd Dd : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hr1 : r ≤ 1) (hα : 0 ≤ α) (hξα : ξ < 1 + α) (hξ2 : ξ < 2) (hL : 0 ≤ L) (hχ : 0 ≤ χ)
    (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hgx : gx ≤ M * r ^ 2 * χ)
    (hgd : gd ≤ M * r ^ 2 * (C₁ * (χ * ρ / r))) (hDd0 : 0 ≤ Dd) (hDd : Dd ≤ 2 * L * ρ ^ α) :
    ρ ^ (-s - 1) * (gx * Dd + gd * L) ≤
      M * L * (2 + C₁) * r * (r ^ (2 - ξ) * χ * ρ ^ (-(2 + s - ξ))) := by
  have hr : 0 < r := hρ.trans_le hρr
  set P := ρ ^ (-s - 1) with hPdef
  set t := ρ ^ (-(2 + s - ξ)) with htdef
  have hP : 0 ≤ P := Real.rpow_nonneg hρ.le _
  have ht : 0 ≤ t := Real.rpow_nonneg hρ.le _
  have i1 : P * ρ ^ α = t * ρ ^ (1 + α - ξ) := by
    rw [hPdef, htdef, ← Real.rpow_add hρ, ← Real.rpow_add hρ]; ring_nf
  have i2 : P * ρ = t * ρ ^ (2 - ξ) := by
    rw [hPdef, htdef, ← Real.rpow_add hρ]
    conv_lhs => rw [show ρ ^ (-s - 1) * ρ = ρ ^ (-s - 1) * ρ ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hρ]; ring_nf
  have m1 : ρ ^ (1 + α - ξ) ≤ r ^ (1 + α - ξ) := Real.rpow_le_rpow hρ.le hρr (by linarith)
  have m2 : ρ ^ (2 - ξ) ≤ r ^ (2 - ξ) := Real.rpow_le_rpow hρ.le hρr (by linarith)
  have i3 : r ^ 2 * r ^ (1 + α - ξ) = r ^ (2 - ξ) * r ^ (1 + α) := by
    rw [← Real.rpow_two, ← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
  have m3 : r ^ (1 + α) ≤ r := by
    calc r ^ (1 + α) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
      _ = r := Real.rpow_one r
  have hr2ξ : 0 ≤ r ^ (2 - ξ) := Real.rpow_nonneg hr.le _
  -- first term
  have a1 : P * (gx * Dd) ≤ 2 * M * L * χ * t * (r ^ 2 * r ^ (1 + α - ξ)) := by
    calc P * (gx * Dd) ≤ P * ((M * r ^ 2 * χ) * (2 * L * ρ ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hgx hDd hDd0 (by positivity)) hP
      _ = 2 * M * L * χ * r ^ 2 * (P * ρ ^ α) := by ring
      _ = 2 * M * L * χ * r ^ 2 * (t * ρ ^ (1 + α - ξ)) := by rw [i1]
      _ ≤ 2 * M * L * χ * r ^ 2 * (t * r ^ (1 + α - ξ)) := by gcongr
      _ = _ := by ring
  have a1' : P * (gx * Dd) ≤ 2 * M * L * χ * t * (r ^ (2 - ξ) * r) := by
    rw [i3] at a1
    refine a1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m3 hr2ξ)
      (by positivity))
  -- second term
  have a2 : P * (gd * L) ≤ M * C₁ * L * χ * t * (r ^ (2 - ξ) * r) := by
    calc P * (gd * L) ≤ P * ((M * r ^ 2 * (C₁ * (χ * ρ / r))) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgd hL) hP
      _ = M * C₁ * L * χ * (r ^ 2 / r) * (P * ρ) := by ring
      _ = M * C₁ * L * χ * (r ^ 2 / r) * (t * ρ ^ (2 - ξ)) := by rw [i2]
      _ ≤ M * C₁ * L * χ * (r ^ 2 / r) * (t * r ^ (2 - ξ)) := by gcongr
      _ = _ := by field_simp
  have e : ρ ^ (-s - 1) * (gx * Dd + gd * L) = P * (gx * Dd) + P * (gd * L) := by
    rw [hPdef]; ring
  rw [e]
  have e2 : M * L * (2 + C₁) * r * (r ^ (2 - ξ) * χ * t) =
      2 * M * L * χ * t * (r ^ (2 - ξ) * r) + M * C₁ * L * χ * t * (r ^ (2 - ξ) * r) := by ring
  rw [e2]
  linarith

/-- **Band and far pairs.** `ρ^{-s-1}(|γ(x)||Δu| + |Δγ|L) ≤ 3L(|γ(x)| + |γ(y)|) ρ^{-s-1}`
when `|Δu| ≤ 2L`. -/
lemma far_pair_le {P gx gy Dd L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hDd : Dd ≤ 2 * L) :
    P * (|gx| * Dd + |gx - gy| * L) ≤ 3 * L * (|gx| + |gy|) * P := by
  have h1 : |gx| * Dd ≤ |gx| * (2 * L) := mul_le_mul_of_nonneg_left hDd (abs_nonneg _)
  have h2 : |gx - gy| * L ≤ (|gx| + |gy|) * L := mul_le_mul_of_nonneg_right (abs_sub _ _) hL
  have h3 : |gx| * Dd + |gx - gy| * L ≤ 3 * L * (|gx| + |gy|) := by
    have : 0 ≤ |gy| * L := mul_nonneg (abs_nonneg _) hL
    nlinarith [abs_nonneg gx]
  calc P * (|gx| * Dd + |gx - gy| * L) ≤ P * (3 * L * (|gx| + |gy|)) :=
        mul_le_mul_of_nonneg_left h3 hP
    _ = _ := by ring

/-- The close-zone constant `C₁ = (d/4) 17^{d/4} (1 + 17^{d/4})` of `abs_chiP_sub_le`. -/
noncomputable def chiC (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) / 4 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) *
    (1 + (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4))

lemma chiC_nonneg (n : ℕ) : 0 ≤ chiC n := by unfold chiC; positivity

/-- **Per-pair zone bound** for the background field of the cell `(j, c)`
(`λ = K/r`, `q = b₀ r^{2−ξ}`, `r ≤ 1/2`): close pairs `ρ ≤ c₀/λ` are bounded by
`C_a L (2 + C₁) r` times the gain unit `q χ(x) ρ^{−t}`; band and far pairs by
`3L b₀C_a r²K^{−ξ}(χ(x) + χ(y)) ρ^{-s-1}`. -/
lemma pair_term_le {s ξ α L b₀ Ca c₀ : ℝ} {mexp j : ℕ} {c : E n} {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) (hα0 : 0 ≤ α) (hξα : ξ < 1 + α) (hξ2 : ξ < 2)
    (hξ0 : 0 < ξ) (hb₀ : 0 ≤ b₀) (hc₀1 : c₀ ≤ 1) (hr12 : side j ≤ 1 / 2)
    (ha0 : 0 ≤ aLoc n ξ (lamJ mexp j)) (ha : aLoc n ξ (lamJ mexp j) ≤ Ca * lamJ mexp j ^ (-ξ))
    {x y : E n} (hxy : x ≠ y) :
    ‖x - y‖ ^ (-s - 1) *
        ‖gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w x -
          gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w y‖ ≤
      (if ‖x - y‖ ≤ c₀ / lamJ mexp j then
        Ca * L * (2 + chiC n) * side j *
          (b₀ * side j ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ))) else 0) +
      (if c₀ / lamJ mexp j < ‖x - y‖ then
        3 * L * (b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ)) * (chiP j c x + chiP j c y) *
          ‖x - y‖ ^ (-s - 1) else 0) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hr := WholeRmeso.side_pos j
  have hK1 : 1 ≤ Kj mexp j := one_le_pow₀ (one_le_JJ j)
  have hK0 : 0 < Kj mexp j := by linarith
  have hlam : lamJ mexp j = Kj mexp j / side j := rfl
  have hρ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set qa := b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) with hqa_def
  have hqa0 : 0 ≤ qa := by positivity
  have hqa : qa ≤ b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) := by
    rw [hqa_def, hlam] at *; exact qa_le hb₀ hK0 j ha
  have hKξ : Kj mexp j ^ (-ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
  have hCa : 0 ≤ Ca := by
    have h1 : 0 < lamJ mexp j ^ (-ξ) := by rw [hlam]; positivity
    by_contra hneg
    have : Ca * lamJ mexp j ^ (-ξ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) h1
    linarith
  have hγ : ∀ z, bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c z = qa * chiP j c z :=
    fun z => rfl
  have hχx := WholeRmesoDrift.chiP_nonneg j c x
  have hχy := WholeRmesoDrift.chiP_nonneg j c y
  set P := ‖x - y‖ ^ (-s - 1) with hPdef
  have hP : 0 ≤ P := Real.rpow_nonneg hρ.le _
  have hsplit := mul_le_mul_of_nonneg_left (norm_gField_sub_le (γ :=
    bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) hw.2.1 x y) hP
  rw [hγ, hγ] at hsplit
  by_cases hcl : ‖x - y‖ ≤ c₀ / lamJ mexp j
  · rw [if_pos hcl, if_neg (not_lt.mpr hcl), add_zero]
    have hcr : c₀ / lamJ mexp j ≤ side j := by
      rw [hlam, div_div_eq_mul_div, div_le_iff₀ hK0]; nlinarith
    have hρr : ‖x - y‖ ≤ side j := hcl.trans hcr
    have hDd := norm_fderiv_sub_le_holder hα0 hw x y (by linarith)
    have hgx : |qa * chiP j c x| ≤ b₀ * Ca * side j ^ 2 * chiP j c x := by
      rw [abs_of_nonneg (by positivity)]
      have : qa ≤ b₀ * Ca * side j ^ 2 := by
        have h0 : 0 ≤ b₀ * Ca * side j ^ 2 := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right this hχx
    have hgd : |qa * chiP j c x - qa * chiP j c y| ≤
        b₀ * Ca * side j ^ 2 * (chiC n * (chiP j c x * ‖x - y‖ / side j)) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hqa0]
      have h1 := abs_chiP_sub_le j c hρr
      have : qa ≤ b₀ * Ca * side j ^ 2 := by
        have h0 : 0 ≤ b₀ * Ca * side j ^ 2 := by positivity
        nlinarith
      calc qa * |chiP j c x - chiP j c y| ≤ (b₀ * Ca * side j ^ 2) * |chiP j c x - chiP j c y| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ ≤ (b₀ * Ca * side j ^ 2) * (chiC n * (chiP j c x * ‖x - y‖ / side j)) :=
            mul_le_mul_of_nonneg_left (by unfold chiC; exact h1) (by positivity)
    have hc := close_pair_le (s := s) hρ hρr (by linarith) hα0 hξα hξ2 hL hχx (chiC_nonneg n)
      (by positivity : 0 ≤ b₀ * Ca) hgx hgd (norm_nonneg _) hDd
    refine hsplit.trans (hc.trans (le_of_eq ?_))
    ring
  · replace hcl := not_le.mp hcl
    rw [if_neg (not_le.mpr hcl), if_pos hcl, zero_add]
    have hDd : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ 2 * L := by
      refine (norm_sub_le _ _).trans ?_; linarith [hw.2.1 x, hw.2.1 y]
    have hf := far_pair_le (gx := qa * chiP j c x) (gy := qa * chiP j c y) hP hL hDd
    refine hsplit.trans (hf.trans ?_)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have : qa * chiP j c x + qa * chiP j c y ≤
        b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) * (chiP j c x + chiP j c y) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_right hqa (by positivity)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 * L))
      hP
    linarith

/-! ### (b) summation over the pairs -/

/-- Band exponents: `r² K^{−ξ} r^u (c₀r/K)^{-s-1} ≤ c₀^{-s-1} K^{s+2} r^{u−s}`. -/
lemma rpow_band_le {r K c₀ s u ξ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hK : 1 ≤ K) (hc₀ : 0 < c₀)
    (hξ : 0 ≤ ξ) :
    r ^ 2 * K ^ (-ξ) * (r ^ u * (c₀ / (K / r)) ^ (-s - 1)) ≤
      c₀ ^ (-s - 1) * (K ^ (s + 2) * r ^ (u - s)) := by
  have hK0 : 0 < K := by linarith
  have e1 : c₀ / (K / r) = c₀ * r / K := by field_simp
  rw [e1, Real.div_rpow (by positivity) hK0.le, Real.mul_rpow hc₀.le hr.le]
  have hKp : 0 < K ^ (-s - 1) := by positivity
  have eK : K ^ (-ξ) / K ^ (-s - 1) = K ^ (s + 1 - ξ) := by
    rw [← Real.rpow_sub hK0]; ring_nf
  have er : r ^ 2 * r ^ u * r ^ (-s - 1) = r ^ (1 + u - s) := by
    rw [← Real.rpow_two, ← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
  have e2 : r ^ 2 * K ^ (-ξ) * (r ^ u * (c₀ ^ (-s - 1) * r ^ (-s - 1) / K ^ (-s - 1))) =
      c₀ ^ (-s - 1) * ((K ^ (-ξ) / K ^ (-s - 1)) * (r ^ 2 * r ^ u * r ^ (-s - 1))) := by
    field_simp
  rw [e2, eK, er]
  have m1 : K ^ (s + 1 - ξ) ≤ K ^ (s + 2) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have m2 : r ^ (1 + u - s) ≤ r ^ (u - s) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hc0p : 0 ≤ c₀ ^ (-s - 1) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul m1 m2 (by positivity) (by positivity)) hc0p

/-- Far exponents: `r² K^{−ξ} r^{u−(s+1)} = K^{−ξ} r^{1+u−s}`. -/
lemma rpow_far_eq {r K s u ξ : ℝ} (hr : 0 < r) :
    r ^ 2 * K ^ (-ξ) * r ^ (u - (s + 1)) = K ^ (-ξ) * r ^ (1 + u - s) := by
  rw [← Real.rpow_two, mul_comm (r ^ (2 : ℝ)), mul_assoc, ← Real.rpow_add hr]; ring_nf

/-- The final real-number bookkeeping of `zone_pointwise`. -/
lemma zone_final_arith {Lhs κ0 q g s b β N L G W0 Cχ A ru b₀ Ca c0p Cn1 Kb Kf c₁ : ℝ}
    (hs : 0 < s) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hN : 0 < N) (hL : 0 ≤ L) (hCχ : 0 ≤ Cχ)
    (hA : 0 ≤ A) (hru : 0 ≤ ru) (hq : 0 ≤ q) (hg : 0 ≤ g) (hc0p : 0 ≤ c0p) (hCn1 : 0 ≤ Cn1)
    (hKb : 0 ≤ Kb) (hKf : 0 ≤ Kf) (hb₀Ca : 0 ≤ b₀ * Ca)
    (h : Lhs ≤ s * b * β / N * (κ0 * (q * g) + 3 * L * (G * W0) * (Cχ * A * N * ru)))
    (hκ : κ0 ≤ c₁ / s) (hGW : G * W0 ≤ b₀ * Ca * A * N * (c0p * Kb + Cn1 * Kf)) :
    Lhs ≤ c₁ * (b * β / N * q * g) + s * b * 3 * L * b₀ * Ca * Cχ * (c0p + Cn1) *
      (β * A ^ 2 * (N * ru) * (Kb + Kf)) := by
  have hcpl : 0 ≤ s * b * β / N := by positivity
  have t1 : s * b * β / N * (κ0 * (q * g)) ≤ c₁ * (b * β / N * q * g) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ (mul_nonneg hq hg)) hcpl
    refine this.trans (le_of_eq ?_)
    field_simp
  have t2 : s * b * β / N * (3 * L * (G * W0) * (Cχ * A * N * ru)) ≤
      s * b * β / N * (3 * L * (b₀ * Ca * A * N * (c0p * Kb + Cn1 * Kf)) * (Cχ * A * N * ru)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGW (by positivity)) (by positivity)) hcpl
  have e3 : s * b * β / N * (3 * L * (b₀ * Ca * A * N * (c0p * Kb + Cn1 * Kf)) *
      (Cχ * A * N * ru)) = s * b * 3 * L * (b₀ * Ca) * Cχ *
        (β * A ^ 2 * (N * ru) * (c0p * Kb + Cn1 * Kf)) := by
    field_simp
  have t4 : s * b * 3 * L * (b₀ * Ca) * Cχ * (β * A ^ 2 * (N * ru) * (c0p * Kb + Cn1 * Kf)) ≤
      s * b * 3 * L * (b₀ * Ca) * Cχ * (β * A ^ 2 * (N * ru) * ((c0p + Cn1) * (Kb + Kf))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    nlinarith [mul_nonneg hc0p hKf, mul_nonneg hCn1 hKb]
  have e5 : s * b * 3 * L * (b₀ * Ca) * Cχ * (β * A ^ 2 * (N * ru) * ((c0p + Cn1) * (Kb + Kf))) =
      s * b * 3 * L * b₀ * Ca * Cχ * (c0p + Cn1) * (β * A ^ 2 * (N * ru) * (Kb + Kf)) := by ring
  have hsplit : s * b * β / N * (κ0 * (q * g) + 3 * L * (G * W0) * (Cχ * A * N * ru)) =
      s * b * β / N * (κ0 * (q * g)) + s * b * β / N * (3 * L * (G * W0) * (Cχ * A * N * ru)) := by
    ring
  linarith

/-- Neighbour sum of one particle beyond the close zone:
`∑_{l : c₀/λ < ρ} ρ^{-s-1} ≤ A N r^u (c₀/λ)^{-s-1} + C_{n1} A N r^{u−(s+1)}`. -/
lemma far_neighbour_le {s u A Cn1 a₀ : ℝ} {j : ℕ} (hs : 0 < s) (ha₀ : 0 < a₀)
    {X : ParticleConfig (n + 1) N} (hP : PopBound A (side j) u X) (y : E n)
    (hnb : ∑ l ∈ Finset.univ.filter (fun l => side j ≤ ‖ParticlePosition X l - y‖),
        ‖ParticlePosition X l - y‖ ^ (-(s + 1)) ≤ Cn1 * A * N * side j ^ (u - (s + 1))) :
    ∑ l, (if a₀ < ‖y - ParticlePosition X l‖ then ‖y - ParticlePosition X l‖ ^ (-s - 1) else 0) ≤
      A * N * side j ^ u * a₀ ^ (-s - 1) + Cn1 * A * N * side j ^ (u - (s + 1)) := by
  classical
  have hr := WholeRmeso.side_pos j
  have hpt : ∀ l, (if a₀ < ‖y - ParticlePosition X l‖ then
      ‖y - ParticlePosition X l‖ ^ (-s - 1) else 0) ≤
      (if ‖ParticlePosition X l - y‖ < side j then a₀ ^ (-s - 1) else 0) +
        (if side j ≤ ‖ParticlePosition X l - y‖ then
          ‖ParticlePosition X l - y‖ ^ (-(s + 1)) else 0) := by
    intro l
    rw [norm_sub_rev y]
    have h1 : 0 ≤ a₀ ^ (-s - 1) := by positivity
    by_cases hc : a₀ < ‖ParticlePosition X l - y‖
    · rw [if_pos hc]
      by_cases hr' : ‖ParticlePosition X l - y‖ < side j
      · rw [if_pos hr', if_neg (not_le.mpr hr'), add_zero]
        exact Real.rpow_le_rpow_of_nonpos ha₀ hc.le (by linarith)
      · rw [if_neg hr', if_pos (not_lt.mp hr'), zero_add, show -(s + 1) = -s - 1 by ring]
    · rw [if_neg hc]
      have h2 : 0 ≤ (if side j ≤ ‖ParticlePosition X l - y‖ then
          ‖ParticlePosition X l - y‖ ^ (-(s + 1)) else 0) := by
        split_ifs
        · positivity
        · exact le_rfl
      have h3 : 0 ≤ (if ‖ParticlePosition X l - y‖ < side j then a₀ ^ (-s - 1) else 0) := by
        split_ifs
        · exact h1
        · exact le_rfl
      linarith
  refine (Finset.sum_le_sum fun l _ => hpt l).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  have hcard := hP y (side j) le_rfl (by linarith [WholeRmeso.side_le_one j])
  have h1 : 0 ≤ a₀ ^ (-s - 1) := by positivity
  have := mul_le_mul_of_nonneg_right hcard h1
  linarith

/-- **(a+b) pointwise, one cell** (conditional helper; the hypotheses are the outputs of
`RshearStep`, `BallPopulationStep`, `ChiSumStep`, `NeighborSumStep` and the smallness of `r`).
Off collisions,
`|⟨∇(βH), Y⟩| ≤ c₁ (bβ/N) q pairGain + s b 3L b₀C_a C_χ (c₀^{-s-1} + C_{n1})
   β A² m_r (K^{s+2} r^{u−s} + K^{−ξ} r^{1+u−s})`. -/
lemma zone_pointwise {s b β ξ α L b₀ Ca c₀ c₁ A Cχ Cn1 u : ℝ} {mexp j : ℕ} {c : E n}
    {w : (E n) → ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hN : 0 < N)
    (hw : SmoothBackground (n + 1) L α w) (hα0 : 0 ≤ α) (hξα : ξ < 1 + α) (hξ2 : ξ < 2)
    (hξ0 : 0 < ξ) (hb₀ : 0 ≤ b₀) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hr12 : side j ≤ 1 / 2)
    (ha0 : 0 ≤ aLoc n ξ (lamJ mexp j)) (ha : aLoc n ξ (lamJ mexp j) ≤ Ca * lamJ mexp j ^ (-ξ))
    (hsmall : Ca * L * (2 + chiC n) * side j ≤ c₁ / s)
    {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N)
    (hA : 1 ≤ A) (hP : PopBound A (side j) u X) (hCχ : 0 ≤ Cχ) (hCn1 : 0 ≤ Cn1)
    (hχs : ∑ i, chiP j c (ParticlePosition X i) ≤ Cχ * A * N * side j ^ u)
    (hnb : ∀ y : E n, ∑ l ∈ Finset.univ.filter (fun l => side j ≤ ‖ParticlePosition X l - y‖),
        ‖ParticlePosition X l - y‖ ^ (-(s + 1)) ≤ Cn1 * A * N * side j ^ (u - (s + 1))) :
    |⟪gradient (PairInteraction (N := N) s (s * b * β) 0) X,
        commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w)
          X⟫| ≤
      c₁ * ((b * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X) +
        s * b * 3 * L * b₀ * Ca * Cχ * (c₀ ^ (-s - 1) + Cn1) *
          (β * A ^ 2 * mr N u j * (Kj mexp j ^ (s + 2) * side j ^ (u - s) +
            Kj mexp j ^ (-ξ) * side j ^ (1 + u - s))) := by
  classical
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hr := WholeRmeso.side_pos j
  have hr1 : side j ≤ 1 := WholeRmeso.side_le_one j
  have hK1 : 1 ≤ Kj mexp j := one_le_pow₀ (one_le_JJ j)
  have hK0 : 0 < Kj mexp j := by linarith
  have hlam : lamJ mexp j = Kj mexp j / side j := rfl
  have hlam0 : 0 < lamJ mexp j := by rw [hlam]; positivity
  have hCa : 0 ≤ Ca := by
    have h1 : 0 < lamJ mexp j ^ (-ξ) := by positivity
    by_contra hneg
    have : Ca * lamJ mexp j ^ (-ξ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) h1
    linarith
  have hA0 : 0 ≤ A := by linarith
  set γ := bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c with hγdef
  set x : Fin N → E n := fun i => ParticlePosition X i with hxdef
  set a₀ := c₀ / lamJ mexp j with ha₀def
  have ha₀ : 0 < a₀ := by positivity
  set q := b₀ * side j ^ (2 - ξ) with hqdef
  have hq : 0 ≤ q := by positivity
  set G := b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) with hGdef
  have hG : 0 ≤ G := by positivity
  set κ0 := Ca * L * (2 + chiC n) * side j with hκ0def
  have hκ00 : 0 ≤ κ0 := by have := chiC_nonneg n; positivity
  set t := 2 + s - ξ with htdef
  -- the pair source
  have h1 := abs_inner_gradient_pair_le hs (by positivity : 0 ≤ s * b * β) hX
    (commonField (N := N) (gField γ w) X)
  simp only [RieszPoincare.WholeTail.Kraichnan.particlePosition_commonField] at h1
  -- per-pair split
  set cl : Fin N → Fin N → ℝ := fun i l => if ‖x i - x l‖ ≤ a₀ then
    κ0 * (q * chiP j c (x i) * ‖x i - x l‖ ^ (-t)) else 0 with hcl
  set fr : Fin N → Fin N → ℝ := fun i l => if a₀ < ‖x i - x l‖ then
    3 * L * G * (chiP j c (x i) + chiP j c (x l)) * ‖x i - x l‖ ^ (-s - 1) else 0 with hfr
  have hS : ∑ i : Fin N, ∑ l : Fin N, (if i < l then
      ‖x i - x l‖ ^ (-s - 1) * ‖gField γ w (x i) - gField γ w (x l)‖ else 0) ≤
      ∑ i : Fin N, ∑ l : Fin N, (if i < l then cl i l else 0) +
        ∑ i : Fin N, ∑ l : Fin N, (if i < l then fr i l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hil : i < l
    · simp only [if_pos hil, hcl, hfr]
      have hne : x i ≠ x l := fun h0 => hX ⟨i, l, hil, h0⟩
      exact pair_term_le (s := s) hw hα0 hξα hξ2 hξ0 hb₀ hc₀1 hr12 ha0 ha hne
    · simp only [if_neg hil, add_zero, le_refl]
  -- close pairs: the gain
  have hclose : ∑ i : Fin N, ∑ l : Fin N, (if i < l then cl i l else 0) =
      κ0 * (q * pairGain n s ξ c₀ mexp j c X) := by
    unfold pairGain
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hcl, ha₀def, htdef, hxdef]
    by_cases hil : i < l
    · simp only [hil, true_and, if_true]
      split_ifs <;> ring
    · simp [hil]
  -- band and far pairs: symmetrization
  set g : Fin N → Fin N → ℝ := fun i l => if a₀ < ‖x i - x l‖ then
    3 * L * G * chiP j c (x i) * ‖x i - x l‖ ^ (-s - 1) else 0 with hg
  have hfar1 : ∑ i : Fin N, ∑ l : Fin N, (if i < l then fr i l else 0) ≤
      ∑ i : Fin N, ∑ l : Fin N, (if i ≠ l then g i l else 0) := by
    refine WholeRmesoDrift.sum_pairs_le fr g fun i l _ => ?_
    simp only [hfr, hg, norm_sub_rev (x l) (x i)]
    split_ifs <;> linarith
  have hfar2 : ∀ i, ∑ l : Fin N, (if i ≠ l then g i l else 0) ≤
      3 * L * G * chiP j c (x i) * (A * N * side j ^ u * a₀ ^ (-s - 1) +
        Cn1 * A * N * side j ^ (u - (s + 1))) := by
    intro i
    have hgn : ∀ l, 0 ≤ g i l := fun l => by
      simp only [hg]; split_ifs
      · have := WholeRmesoDrift.chiP_nonneg j c (x i); positivity
      · exact le_rfl
    have s1 : ∑ l : Fin N, (if i ≠ l then g i l else 0) ≤ ∑ l : Fin N, g i l :=
      Finset.sum_le_sum fun l _ => by split_ifs; exacts [le_rfl, hgn l]
    have s2 : ∑ l : Fin N, g i l = 3 * L * G * chiP j c (x i) *
        ∑ l : Fin N, (if a₀ < ‖x i - x l‖ then ‖x i - x l‖ ^ (-s - 1) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hg]; split_ifs <;> ring
    have s3 := far_neighbour_le hs ha₀ hP (x i) (hnb (x i))
    rw [s2] at s1
    refine s1.trans (mul_le_mul_of_nonneg_left s3 ?_)
    have := WholeRmesoDrift.chiP_nonneg j c (x i); positivity
  set W0 := A * N * side j ^ u * a₀ ^ (-s - 1) + Cn1 * A * N * side j ^ (u - (s + 1)) with hW0
  have hfar3 : ∑ i : Fin N, ∑ l : Fin N, (if i ≠ l then g i l else 0) ≤
      3 * L * (G * W0) * (Cχ * A * N * side j ^ u) := by
    refine (Finset.sum_le_sum fun i _ => hfar2 i).trans ?_
    have e : ∑ i : Fin N, 3 * L * G * chiP j c (x i) * W0 =
        3 * L * G * W0 * ∑ i : Fin N, chiP j c (x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have hW00 : 0 ≤ W0 := by positivity
    have := mul_le_mul_of_nonneg_left hχs (by positivity : 0 ≤ 3 * L * G * W0)
    linarith
  -- the exponents
  have hGW : G * W0 ≤ b₀ * Ca * A * N * (c₀ ^ (-s - 1) * (Kj mexp j ^ (s + 2) * side j ^ (u - s)) +
      Cn1 * (Kj mexp j ^ (-ξ) * side j ^ (1 + u - s))) := by
    have hb := rpow_band_le (u := u) (s := s) hr hr1 hK1 hc₀ hξ0.le
    have hf := rpow_far_eq (K := Kj mexp j) (s := s) (u := u) (ξ := ξ) hr
    rw [← hlam] at hb
    have e : G * W0 = b₀ * Ca * A * N * (side j ^ 2 * Kj mexp j ^ (-ξ) *
        (side j ^ u * a₀ ^ (-s - 1)) + Cn1 * (side j ^ 2 * Kj mexp j ^ (-ξ) *
          side j ^ (u - (s + 1)))) := by
      rw [hGdef, hW0]; ring
    rw [e, hf]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine mul_le_mul_of_nonneg_left (add_le_add_left hb _) (by positivity) |>.trans ?_
    exact le_of_eq (by ring)
  -- assemble
  have htot : |⟪gradient (PairInteraction (N := N) s (s * b * β) 0) X,
      commonField (N := N) (gField γ w) X⟫| ≤
      s * b * β / N * (κ0 * (q * pairGain n s ξ c₀ mexp j c X) +
        3 * L * (G * W0) * (Cχ * A * N * side j ^ u)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hclose]
    exact hS.trans (add_le_add le_rfl (hfar1.trans hfar3))
  have hfin := zone_final_arith hs hb hβ (by exact_mod_cast hN : (0 : ℝ) < N) hL hCχ hA0
    (Real.rpow_nonneg hr.le u) hq (pairGain_nonneg s ξ c₀ mexp j c X) (by positivity) hCn1
    (by positivity) (by positivity) (by positivity) htot hsmall hGW
  refine hfin.trans (le_of_eq ?_)
  rw [show mr N u j = (N : ℝ) * side j ^ u from rfl]

/-! ### Integration -/

/-- `F² pairGain` is integrable: `χ ≤ 1` and `F² ρ^{−t}` is integrable for `t = 2 + s − ξ < d`. -/
lemma integrable_sq_mul_pairGain (hN : 0 < N) {s coupling ξ c₀ : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 1 V)
    (ht : 2 + s - ξ < ((n + 1 : ℕ) : ℝ)) (mexp j : ℕ) (c : E n)
    {F : ParticleConfig (n + 1) N → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    Integrable (fun X => F X ^ 2 * pairGain n s ξ c₀ mexp j c X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
  have hF2c : HasCompactSupport fun X => F X ^ 2 :=
    hFc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hbd : Integrable (fun X => ∑ i : Fin N, ∑ l : Fin N, (if i < l then
      F X ^ 2 * ‖ParticlePosition X i - ParticlePosition X l‖ ^ (-(2 + s - ξ)) else 0))
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ?_
    by_cases hil : i < l
    · simp only [hil, if_true]
      exact RieszPoincare.WholeTail.Kraichnan.integrable_gibbs_mul_rpow hN hs hc hV
        (g := fun X => F X ^ 2) (hF.pow 2) hF2c (ne_of_lt hil) ht
    · simp only [hil, if_false]; exact integrable_zero _ _ _
  refine hbd.mono' ((hF.measurable.pow_const 2).mul
    (measurable_pairGain s ξ c₀ mexp j c)).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (pairGain_nonneg _ _ _ _ _ _ _))]
  unfold pairGain
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hρ : 0 ≤ ‖ParticlePosition X i - ParticlePosition X l‖ ^ (-(2 + s - ξ)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hF2 := sq_nonneg (F X)
  by_cases hil : i < l
  · simp only [hil, true_and, if_true]
    split_ifs
    · have h1 := WholeRmesoTest.chiP_le_one j c (ParticlePosition X i)
      have h0 := WholeRmesoDrift.chiP_nonneg j c (ParticlePosition X i)
      have : chiP j c (ParticlePosition X i) * ‖ParticlePosition X i - ParticlePosition X l‖ ^
          (-(2 + s - ξ)) ≤ ‖ParticlePosition X i - ParticlePosition X l‖ ^ (-(2 + s - ξ)) := by
        nlinarith
      exact mul_le_mul_of_nonneg_left this hF2
    · rw [mul_zero]; positivity
  · simp [hil]

/-- **(a+b) C3 zone sums** (`cor:Rperturb#local-background-terms`, L3608–L3627). -/
theorem pBgZoneStep : PBgZoneStep := by
  intro n s b B L α hn hs1 hs2 hb hL hα0 _hα1 ξ mexp c₀ c₁ hξ1 hξ2 hξα hc₀ hc₀1 hc₁ b₀ hb₀
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  have hd : 2 ≤ n + 1 := by omega
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < ξ := by linarith
  set u := wholeU (n + 1) s with hudef
  have hu : u = (((n + 1 : ℕ) : ℝ) + s) / 2 := rfl
  have hu0 : 0 < u := by rw [hu]; linarith
  have huD : u < ((n + 1 : ℕ) : ℝ) := by rw [hu]; linarith
  have hus1 : u < s + 1 := by rw [hu]; linarith
  obtain ⟨Ca, hCa, haL, -⟩ := rshearStep n hn ξ hξ0 hξ2
  obtain ⟨Cpop, hCpop, hpop⟩ := ballPopulationStep (n + 1) u hu0.le
  obtain ⟨Cχ, hCχ, hchi⟩ := chiSumStep (n + 1) hd u hu0 huD
  obtain ⟨Cn1, hCn1, hnb⟩ := neighborSumStep (n + 1) u (s + 1) hu0 (by linarith)
  set κc := Ca * L * (2 + chiC n) with hκc
  have hκc0 : 0 ≤ κc := by have := chiC_nonneg n; positivity
  set K0 := s * b * 3 * L * b₀ * Ca * Cχ * (c₀ ^ (-s - 1) + Cn1) with hK0
  have hK00 : 0 ≤ K0 := by
    have : 0 ≤ c₀ ^ (-s - 1) := by positivity
    positivity
  refine ⟨min (1 / 2) (c₁ / s / (κc + 1)), lt_min (by norm_num) (by positivity),
    K0 * Cpop ^ 2, by positivity, ?_⟩
  intro N hN2 β hβ0 hβB V₀ w hV₀ hw F hF hFc j c hr
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hB : 0 ≤ B := hβ0.trans hβB
  have hr12 : side j ≤ 1 / 2 := hr.trans (min_le_left _ _)
  have hrs : side j ≤ c₁ / s / (κc + 1) := hr.trans (min_le_right _ _)
  have hsmall : Ca * L * (2 + chiC n) * side j ≤ c₁ / s := by
    have hX0 : 0 ≤ c₁ / s / (κc + 1) := by positivity
    calc κc * side j ≤ κc * (c₁ / s / (κc + 1)) := mul_le_mul_of_nonneg_left hrs hκc0
      _ ≤ (κc + 1) * (c₁ / s / (κc + 1)) := by nlinarith
      _ = c₁ / s := by field_simp
  have hlam : 0 < lamJ mexp j :=
    div_pos (pow_pos (JJ_pos j) _) (WholeRmeso.side_pos j)
  obtain ⟨ha0, ha⟩ := haL (lamJ mexp j) hlam
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := hV₀.sub (hw.1.of_le (by norm_cast))
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hγ : ContDiff ℝ 1 (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) :=
    (contDiff_bgGamma _ _ _ j _).of_le (by norm_cast)
  have hFin : IsFiniteMeasure (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) := by
    by_cases hint : Integrable fun x => Real.exp (-(fun x => V₀ x - w x) x)
    · have hProb := (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (d := n + 1) (N := N)
        (by omega) hs0 (coupling := s * b * β) (by positivity) _ hint).1
      exact ⟨by rw [hProb.measure_univ]; exact ENNReal.one_lt_top⟩
    · rw [wholeLaw_eq_zero_of_not_integrable hN1 hint]; infer_instance
  obtain ⟨-, -, -, -, hIpair, -, -⟩ := gbg_identity_split (N := N) hN0 hs0
    (coupling := s * b * β) (by positivity) hV₀ hw2 hγ hF hFc
  -- abbreviations
  set M := B * mr N u j * (Kj mexp j ^ (s + 2) * side j ^ (u - s) +
    Kj mexp j ^ (-ξ) * side j ^ (1 + u - s)) with hMdef
  have hK1 : 1 ≤ Kj mexp j := one_le_pow₀ (one_le_JJ j)
  have hr0 := WholeRmeso.side_pos j
  have hM0 : 0 ≤ M := by
    have := mr_nonneg N u j
    have : 0 ≤ Kj mexp j := by linarith
    positivity
  set Gk : ParticleConfig (n + 1) N → ℝ := fun X =>
    (b * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X with hGk
  have hGk0 : ∀ X, 0 ≤ Gk X := fun X => by
    have := pairGain_nonneg (N := N) s ξ c₀ mexp j c X
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [hGk]; positivity
  -- integrability of the majorant
  have hIG : Integrable (fun X => F X ^ 2 * Gk X)
      (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) := by
    have h := (integrable_sq_mul_pairGain (n := n) (ξ := ξ) (c₀ := c₀) hN0 hs0 (coupling := s * b * β)
      (by positivity) hV1 (by linarith) mexp j c hF.continuous hFc).const_mul
      ((b * β / N) * (b₀ * side j ^ (2 - ξ)))
    refine h.congr (Eventually.of_forall fun X => ?_)
    simp only [hGk]; ring
  have hIL := integrable_sq_mul_Locc_sq hN1 hFin hF.continuous hFc u j
  -- collisions are null
  have hae : ∀ᵐ X ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x),
      β = 0 ∨ X ∉ CollisionSet (n + 1) N := by
    rcases hβ0.eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun X => Or.inl h0.symm
    · have h0 : wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) (CollisionSet (n + 1) N) = 0 :=
        gibbsLaw_collisionSet_eq_zero hN0 hs0 (by positivity) _ hV1.continuous
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with X hX using Or.inr hX
  -- pointwise
  have hpt : ∀ X : ParticleConfig (n + 1) N, (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
      |⟪gradient (PairInteraction (N := N) s (s * b * β) 0) X,
        commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w)
          X⟫| ≤ c₁ * Gk X + K0 * Cpop ^ 2 * M * Locc u j X ^ 2 := by
    intro X hX
    have hR0 : 0 ≤ c₁ * Gk X + K0 * Cpop ^ 2 * M * Locc u j X ^ 2 := by
      have := hGk0 X; positivity
    rcases hX with h0 | hX
    · have hP0 : PairInteraction (d := n + 1) (N := N) s (s * b * β) 0 = fun _ => 0 := by
        funext Y; simp [PairInteraction, h0]
      rw [hP0]
      simpa [gradient] using hR0
    · have hL1 := WholeRmeso.one_le_Locc u j X
      have hA : 1 ≤ Cpop * Locc u j X := one_le_mul_of_one_le_of_one_le hCpop hL1
      have hP := hpop N j X
      have hzp := zone_pointwise (c₁ := c₁) hs0 hb.le hβ0 hN0 hw hα0 hξα hξ2 hξ0 hb₀.le hc₀
        hc₀1 hr12 ha0 ha hsmall hX hA hP hCχ hCn1 (hchi N j _ c X hA hP)
        (fun y => (hnb N j _ y X (side j) (side j) hA hP le_rfl le_rfl).2 hus1)
      refine hzp.trans ?_
      have hm := mr_nonneg N u j
      have hKK : 0 ≤ Kj mexp j ^ (s + 2) * side j ^ (u - s) +
          Kj mexp j ^ (-ξ) * side j ^ (1 + u - s) := by
        have : 0 ≤ Kj mexp j := by linarith
        positivity
      have h1 : K0 * (β * (Cpop * Locc u j X) ^ 2 * mr N u j *
          (Kj mexp j ^ (s + 2) * side j ^ (u - s) + Kj mexp j ^ (-ξ) * side j ^ (1 + u - s))) ≤
          K0 * Cpop ^ 2 * M * Locc u j X ^ 2 := by
        have h0 : 0 ≤ K0 * Cpop ^ 2 * mr N u j * (Kj mexp j ^ (s + 2) * side j ^ (u - s) +
            Kj mexp j ^ (-ξ) * side j ^ (1 + u - s)) * Locc u j X ^ 2 := by positivity
        calc K0 * (β * (Cpop * Locc u j X) ^ 2 * mr N u j *
              (Kj mexp j ^ (s + 2) * side j ^ (u - s) + Kj mexp j ^ (-ξ) * side j ^ (1 + u - s)))
            = K0 * Cpop ^ 2 * mr N u j * (Kj mexp j ^ (s + 2) * side j ^ (u - s) +
                Kj mexp j ^ (-ξ) * side j ^ (1 + u - s)) * Locc u j X ^ 2 * β := by ring
          _ ≤ K0 * Cpop ^ 2 * mr N u j * (Kj mexp j ^ (s + 2) * side j ^ (u - s) +
                Kj mexp j ^ (-ξ) * side j ^ (1 + u - s)) * Locc u j X ^ 2 * B :=
              mul_le_mul_of_nonneg_left hβB h0
          _ = _ := by rw [hMdef]; ring
      linarith
  -- integrate
  have hmaj : Integrable (fun X => c₁ * (F X ^ 2 * Gk X) +
      K0 * Cpop ^ 2 * M * (F X ^ 2 * Locc u j X ^ 2))
      (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) :=
    (hIG.const_mul c₁).add (hIL.const_mul _)
  have hle : -∫ X, F X ^ 2 * ⟪gradient (PairInteraction (N := N) s (s * b * β) 0) X,
        commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w)
          X⟫ ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) ≤
      ∫ X, (c₁ * (F X ^ 2 * Gk X) + K0 * Cpop ^ 2 * M * (F X ^ 2 * Locc u j X ^ 2))
        ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) := by
    rw [← integral_neg]
    refine integral_mono_ae hIpair.neg hmaj ?_
    filter_upwards [hae] with X hX
    have h := hpt X hX
    have hF2 := sq_nonneg (F X)
    have e1 : -(F X ^ 2 * ⟪gradient (PairInteraction (N := N) s (s * b * β) 0) X,
        commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w)
          X⟫) ≤ F X ^ 2 * |⟪gradient (PairInteraction (N := N) s (s * b * β) 0) X,
        commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w)
          X⟫| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hF2
    have e2 := mul_le_mul_of_nonneg_left h hF2
    exact e1.trans (e2.trans (le_of_eq (by ring)))
  refine hle.trans (le_of_eq ?_)
  rw [integral_add (hIG.const_mul c₁) (hIL.const_mul _), integral_const_mul, integral_const_mul]

end RieszPoincare.Providers.BgZone
