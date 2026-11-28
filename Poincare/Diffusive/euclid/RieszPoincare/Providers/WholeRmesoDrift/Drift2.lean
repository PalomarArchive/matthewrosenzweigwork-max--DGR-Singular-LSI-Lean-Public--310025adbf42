import RieszPoincare.Providers.WholeRmesoDrift.Drift1

set_option autoImplicit false

/-!
# `sec:Rlocal#pair-drift` (source L3067–L3113): pointwise pair bound and its summation

For a pair at distance `ρ = |x − y|`, the combined pair term
`∇G(x−y)·(W(x) − W(y)) + b₀ r^{2−ξ} pairLoc(x,y)` is bounded (`pair_pointwise`) by
`Fo(x,y) + Fo(y,x)`, where `Fo(x,y)` collects
* `M₁ K^{s+2} r^{-s} χ_x` on `ρ ≤ r` (close pairs `ρ ≤ c₀r/K`: the first-order term is absorbed
  by `eq:Rlocalpair`; band `c₀r/K < ρ ≤ r`: `PairBoundStep`),
* `M₂ r χ_x ρ^{-s-1}` on `ρ > r` (far shear terms),
* `M₃ χ_x ρ^{-s}` on `r < ρ ≤ R_x` and `M₃ R_xχ_x ρ^{-s-1}` on `ρ > r, ρ ≥ R_x/2` (far first-order
  terms: mean value of `W` when `ρ ≤ r + |x−c|/2`, else `|W_x| + |W_y|`).
Summation over the neighbours of each particle uses `PopBound` and the dyadic neighbour sums.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The one-sided majorant of the pair term. -/
noncomputable def Fo (M1 M2 M3 K s : ℝ) (j : ℕ) (c x y : E n) : ℝ :=
  (if ‖x - y‖ ≤ side j then M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c x else 0) +
  (if side j < ‖x - y‖ then M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) else 0) +
  (if side j < ‖x - y‖ ∧ ‖x - y‖ ≤ RX j c x then M3 * chiP j c x * ‖x - y‖ ^ (-s) else 0) +
  (if side j < ‖x - y‖ ∧ RX j c x / 2 ≤ ‖x - y‖ then
    M3 * RX j c x * chiP j c x * ‖x - y‖ ^ (-s - 1) else 0)

section
variable {M1 M2 M3 K s : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hK : 0 ≤ K)
include hM1 hM2 hM3 hK

lemma Fo_parts_nonneg (j : ℕ) (c x y : E n) :
    0 ≤ (if ‖x - y‖ ≤ side j then M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c x else 0) ∧
    0 ≤ (if side j < ‖x - y‖ then M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) else 0) ∧
    0 ≤ (if side j < ‖x - y‖ ∧ ‖x - y‖ ≤ RX j c x then M3 * chiP j c x * ‖x - y‖ ^ (-s)
      else 0) ∧
    0 ≤ (if side j < ‖x - y‖ ∧ RX j c x / 2 ≤ ‖x - y‖ then
      M3 * RX j c x * chiP j c x * ‖x - y‖ ^ (-s - 1) else 0) := by
  have hr := side_pos j
  have hχ := chiP_nonneg j c x
  have hR := RX_pos j c x
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | exact le_rfl | positivity

lemma Fo_nonneg (j : ℕ) (c x y : E n) : 0 ≤ Fo M1 M2 M3 K s j c x y := by
  obtain ⟨h1, h2, h3, h4⟩ := Fo_parts_nonneg hM1 hM2 hM3 hK (s := s) j c x y
  unfold Fo; linarith

end

/-- `r^e ρ^{-e} ≤ B^S` when `r/ρ ≤ B`, `1 ≤ B`, `0 ≤ e ≤ S`. -/
lemma ratio_pow_le {r ρ B e S : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hB : 1 ≤ B) (hrρ : r / ρ ≤ B)
    (he : 0 ≤ e) (heS : e ≤ S) : r ^ e * ρ ^ (-e) ≤ B ^ S := by
  rw [Real.rpow_neg hρ.le, ← div_eq_mul_inv, ← Real.div_rpow hr.le hρ.le]
  calc (r / ρ) ^ e ≤ B ^ e := Real.rpow_le_rpow (by positivity) hrρ he
    _ ≤ B ^ S := Real.rpow_le_rpow_of_exponent_le hB heS

lemma rpow_split {r : ℝ} (hr : 0 < r) (a b : ℝ) : r ^ a = r ^ (a - b) * r ^ b := by
  rw [← Real.rpow_add hr]; ring_nf

/-- **Pointwise pair bound.** -/
lemma pair_pointwise {s ξ c₀ c₁ Cp CW b₀ K : ℝ} (hs : 0 < s) (hξ0 : 0 < ξ) (hξ2 : ξ < 2)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hc₁ : 0 < c₁) (hCp : 0 ≤ Cp) (hb₀ : 0 < b₀) (hK : 1 ≤ K)
    (hRP : ∀ (lam : ℝ) (j : ℕ) (c x y : E n), 1 / side j ≤ lam → x ≠ y → ‖x - y‖ ≤ c₀ / lam →
      pairLoc n ξ s lam j c x y ≤ -(c₁ * chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ))))
    (hPB : ∀ (lam : ℝ) (j : ℕ) (c x y : E n), 0 < lam → x ≠ y →
      |pairLoc n ξ s lam j c x y| ≤ Cp * lam ^ (-ξ) * (chiP j c x + chiP j c y) *
        (‖x - y‖ ^ (-s - 2) + ‖x - y‖ ^ (-s - 1) / side j))
    (hb₀c : s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ b₀ * c₁)
    {j : ℕ} {c : E n} {W : (E n) → E n} (hW : FieldProps CW j c W) {x y : E n} (hxy : x ≠ y) :
    fderiv ℝ (fun z : E n => ‖z‖ ^ (-s)) (x - y) (W x - W y) +
        b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y ≤
      Fo ((s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 2 * b₀ * Cp) * c₀ ^ (-(s + 2)))
          (2 * b₀ * Cp) (s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) K s j c x y +
        Fo ((s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 2 * b₀ * Cp) * c₀ ^ (-(s + 2)))
          (2 * b₀ * Cp) (s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) K s j c y x := by
  have hCW := fieldProps_CW_nonneg hW
  set D := ((n + 1 : ℕ) : ℝ)
  set e17 := (17 : ℝ) ^ (D / 2)
  have he17 : 1 ≤ e17 := Real.one_le_rpow (by norm_num) (by positivity)
  set M3 := s * CW * e17
  set M2 := 2 * b₀ * Cp
  set M1 := (M3 + 2 * b₀ * Cp) * c₀ ^ (-(s + 2))
  have hM3 : 0 ≤ M3 := by positivity
  have hM2 : 0 ≤ M2 := by positivity
  have hM1 : 0 ≤ M1 := by positivity
  have hK0 : 0 ≤ K := by linarith
  have hr := side_pos j
  have hρ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hyx : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hlam0 : 0 < (K / side j) := by positivity
  have hlam : 1 / side j ≤ (K / side j) := div_le_div_of_nonneg_right hK hr.le
  have hχx := chiP_nonneg j c x
  have hχy := chiP_nonneg j c y
  obtain ⟨px1, px2, px3, px4⟩ := Fo_parts_nonneg hM1 hM2 hM3 hK0 (s := s) j c x y
  obtain ⟨py1, py2, py3, py4⟩ := Fo_parts_nonneg hM1 hM2 hM3 hK0 (s := s) j c y x
  have hFo := fun a b => Fo_nonneg hM1 hM2 hM3 hK0 (s := s) j c a b
  have hfirst := first_pair_le hs hz (W x - W y)
  have hρs1 : ‖x - y‖ ^ (-s - 1) * ‖x - y‖ = ‖x - y‖ ^ (-s) := by
    rw [← Real.rpow_add_one hρ.ne']; ring_nf
  -- first-order term when the mean value applies at `x`
  have hfirst_x : ‖x - y‖ ≤ side j + ‖x - c‖ / 2 →
      fderiv ℝ (fun z : E n => ‖z‖ ^ (-s)) (x - y) (W x - W y) ≤ M3 * chiP j c x * ‖x - y‖ ^ (-s) := by
    intro h
    have hW' := W_sub_le hW h
    calc _ ≤ s * ‖x - y‖ ^ (-s - 1) * ‖W x - W y‖ := hfirst
      _ ≤ s * ‖x - y‖ ^ (-s - 1) * (CW * e17 * chiP j c x * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hW' (by positivity)
      _ = M3 * chiP j c x * (‖x - y‖ ^ (-s - 1) * ‖x - y‖) := by simp only [M3]; ring
      _ = _ := by rw [hρs1]
  by_cases hclose : ‖x - y‖ ≤ c₀ / (K / side j)
  · -- close pairs: the gain of `eq:Rlocalpair` absorbs the first-order term
    have hρr : ‖x - y‖ ≤ side j := by
      have : c₀ / (K / side j) ≤ side j := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have h1 := hfirst_x (by have := norm_nonneg (x - c); linarith)
    have h2 := hRP (K / side j) j c x y hlam hxy hclose
    set t := 2 + s - ξ
    have hsplit : ‖x - y‖ ^ (-s) = ‖x - y‖ ^ (2 - ξ) * ‖x - y‖ ^ (-t) := by
      rw [← Real.rpow_add hρ]; congr 1; simp only [t]; ring
    have hρξ : ‖x - y‖ ^ (2 - ξ) ≤ side j ^ (2 - ξ) := Real.rpow_le_rpow hρ.le hρr (by linarith)
    have hρt : 0 ≤ ‖x - y‖ ^ (-t) := by positivity
    have key : M3 * chiP j c x * ‖x - y‖ ^ (-s) ≤ b₀ * c₁ * side j ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-t) := by
      rw [hsplit]
      have := mul_le_mul hb₀c hρξ (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hχx hρt)
      linarith
    have h3 : b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y ≤
        -(b₀ * c₁ * side j ^ (2 - ξ) * chiP j c x * ‖x - y‖ ^ (-t)) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ b₀ * side j ^ (2 - ξ))
      linarith
    have := hFo x y
    have := hFo y x
    linarith
  · push_neg at hclose
    -- second-order term via `PairBoundStep`
    have hsec : b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y ≤
        b₀ * Cp * (chiP j c x + chiP j c y) * (side j ^ 2 * ‖x - y‖ ^ (-s - 2) + side j * ‖x - y‖ ^ (-s - 1)) := by
      have hpb := (le_abs_self _).trans (hPB (K / side j) j c x y hlam0 hxy)
      have hKξ : K ^ (-ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith)
      have hrl : side j ^ (2 - ξ) * (K / side j) ^ (-ξ) = side j ^ 2 * K ^ (-ξ) := by
        rw [side_rpow_lam j (by linarith : 0 < K), Real.rpow_two]
      calc b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y
          ≤ b₀ * side j ^ (2 - ξ) * (Cp * (K / side j) ^ (-ξ) * (chiP j c x + chiP j c y) *
              (‖x - y‖ ^ (-s - 2) + ‖x - y‖ ^ (-s - 1) / side j)) :=
            mul_le_mul_of_nonneg_left hpb (by positivity)
        _ = b₀ * Cp * (chiP j c x + chiP j c y) * K ^ (-ξ) *
              (side j ^ 2 * ‖x - y‖ ^ (-s - 2) + side j * ‖x - y‖ ^ (-s - 1)) := by
            rw [show b₀ * side j ^ (2 - ξ) * (Cp * (K / side j) ^ (-ξ) * (chiP j c x + chiP j c y) *
              (‖x - y‖ ^ (-s - 2) + ‖x - y‖ ^ (-s - 1) / side j)) = b₀ * Cp * (chiP j c x + chiP j c y) *
              (side j ^ (2 - ξ) * (K / side j) ^ (-ξ)) * (‖x - y‖ ^ (-s - 2) + ‖x - y‖ ^ (-s - 1) / side j) by ring, hrl]
            field_simp
        _ ≤ b₀ * Cp * (chiP j c x + chiP j c y) * 1 *
              (side j ^ 2 * ‖x - y‖ ^ (-s - 2) + side j * ‖x - y‖ ^ (-s - 1)) := by gcongr
        _ = _ := by ring
    by_cases hmid : ‖x - y‖ ≤ side j
    · -- band `c₀r/K < ‖x - y‖ ≤ side j`
      set B := K / c₀
      have hB : 1 ≤ B := by rw [le_div_iff₀ hc₀]; linarith
      have hrρ : side j / ‖x - y‖ ≤ B := by
        rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith)] at hclose
        rw [div_le_iff₀ hρ]; simp only [B]
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
      have hBK : B ^ (s + 2) = K ^ (s + 2) * c₀ ^ (-(s + 2)) := by
        simp only [B]; rw [Real.div_rpow (by linarith) hc₀.le, Real.rpow_neg hc₀.le, div_eq_mul_inv]
      have hrs : 0 < side j ^ (-s) := by positivity
      have e1 : ‖x - y‖ ^ (-s) ≤ side j ^ (-s) * B ^ (s + 2) := by
        have := ratio_pow_le hr hρ hB hrρ hs.le (by linarith : s ≤ s + 2)
        calc ‖x - y‖ ^ (-s) = side j ^ (-s) * (side j ^ s * ‖x - y‖ ^ (-s)) := by
              rw [← mul_assoc, ← Real.rpow_add hr]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hrs.le
      have e2 : side j ^ 2 * ‖x - y‖ ^ (-s - 2) ≤ side j ^ (-s) * B ^ (s + 2) := by
        have := ratio_pow_le hr hρ hB hrρ (by linarith : (0 : ℝ) ≤ s + 2) le_rfl
        calc side j ^ 2 * ‖x - y‖ ^ (-s - 2) = side j ^ (-s) * (side j ^ (s + 2) * ‖x - y‖ ^ (-(s + 2))) := by
              rw [← mul_assoc, ← Real.rpow_add hr, show -s + (s + 2) = (2 : ℝ) by ring,
                show -(s + 2) = -s - 2 by ring, Real.rpow_two]
          _ ≤ _ := mul_le_mul_of_nonneg_left this hrs.le
      have e3 : side j * ‖x - y‖ ^ (-s - 1) ≤ side j ^ (-s) * B ^ (s + 2) := by
        have := ratio_pow_le hr hρ hB hrρ (by linarith : (0 : ℝ) ≤ s + 1) (by linarith : s + 1 ≤ s + 2)
        calc side j * ‖x - y‖ ^ (-s - 1) = side j ^ (-s) * (side j ^ (s + 1) * ‖x - y‖ ^ (-(s + 1))) := by
              rw [← mul_assoc, ← Real.rpow_add hr, show -s + (s + 1) = (1 : ℝ) by ring,
                show -(s + 1) = -s - 1 by ring, Real.rpow_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left this hrs.le
      have h1 := hfirst_x (by have := norm_nonneg (x - c); linarith)
      have hc1x : (if ‖x - y‖ ≤ side j then M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c x else 0) =
          M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c x := if_pos hmid
      have hc1y : (if ‖y - x‖ ≤ side j then M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c y else 0) =
          M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c y := if_pos (hyx ▸ hmid)
      have hFx : M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c x ≤ Fo M1 M2 M3 K s j c x y := by
        unfold Fo; rw [hc1x]; linarith
      have hFy : M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c y ≤ Fo M1 M2 M3 K s j c y x := by
        unfold Fo; rw [hc1y]; linarith
      have hM1K : M1 * K ^ (s + 2) = (M3 + 2 * b₀ * Cp) * B ^ (s + 2) := by
        simp only [M1]; rw [hBK]; ring
      have hB0 : 0 ≤ B ^ (s + 2) := by positivity
      have t1 : M3 * chiP j c x * ‖x - y‖ ^ (-s) ≤ M3 * chiP j c x * (side j ^ (-s) * B ^ (s + 2)) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      have t2 : b₀ * Cp * (chiP j c x + chiP j c y) * (side j ^ 2 * ‖x - y‖ ^ (-s - 2) + side j * ‖x - y‖ ^ (-s - 1)) ≤
          b₀ * Cp * (chiP j c x + chiP j c y) * (2 * (side j ^ (-s) * B ^ (s + 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hfin : M3 * chiP j c x * (side j ^ (-s) * B ^ (s + 2)) +
          b₀ * Cp * (chiP j c x + chiP j c y) * (2 * (side j ^ (-s) * B ^ (s + 2))) ≤
          M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c x + M1 * K ^ (s + 2) * side j ^ (-s) * chiP j c y := by
        rw [hM1K]
        have : 0 ≤ M3 * chiP j c y * (side j ^ (-s) * B ^ (s + 2)) := by positivity
        linarith
      linarith
    · -- far pairs `‖x - y‖ > side j`
      push_neg at hmid
      have hsec' : b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y ≤
          M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) + M2 * side j * chiP j c y * ‖x - y‖ ^ (-s - 1) := by
        have e : side j ^ 2 * ‖x - y‖ ^ (-s - 2) ≤ side j * ‖x - y‖ ^ (-s - 1) := by
          have hsp : ‖x - y‖ ^ (-s - 2) = ‖x - y‖ ^ (-s - 1) * ‖x - y‖⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hρ]; ring_nf
          rw [hsp]
          have : side j * ‖x - y‖⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hρ]; linarith
          have h0 : 0 ≤ side j * ‖x - y‖ ^ (-s - 1) := by positivity
          calc side j ^ 2 * (‖x - y‖ ^ (-s - 1) * ‖x - y‖⁻¹) = side j * ‖x - y‖ ^ (-s - 1) * (side j * ‖x - y‖⁻¹) := by ring
            _ ≤ side j * ‖x - y‖ ^ (-s - 1) * 1 := mul_le_mul_of_nonneg_left this h0
            _ = _ := by ring
        have := mul_le_mul_of_nonneg_left (add_le_add_right e (side j * ‖x - y‖ ^ (-s - 1)))
          (by positivity : 0 ≤ b₀ * Cp * (chiP j c x + chiP j c y))
        simp only [M2]
        nlinarith
      have hc2x : (if side j < ‖x - y‖ then M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) else 0) =
          M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) := if_pos hmid
      have hc2y : (if side j < ‖y - x‖ then M2 * side j * chiP j c y * ‖y - x‖ ^ (-s - 1) else 0) =
          M2 * side j * chiP j c y * ‖x - y‖ ^ (-s - 1) := by rw [hyx, if_pos hmid]
      by_cases hx : ‖x - y‖ ≤ side j + ‖x - c‖ / 2
      · have h1 := hfirst_x hx
        have hc3 : (if side j < ‖x - y‖ ∧ ‖x - y‖ ≤ RX j c x then M3 * chiP j c x * ‖x - y‖ ^ (-s) else 0) =
            M3 * chiP j c x * ‖x - y‖ ^ (-s) := by
          rw [if_pos ⟨hmid, by unfold RX; have := norm_nonneg (x - c); linarith⟩]
        have hFx : M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) + M3 * chiP j c x * ‖x - y‖ ^ (-s) ≤
            Fo M1 M2 M3 K s j c x y := by
          unfold Fo; rw [hc2x, hc3]; linarith
        have hFy : M2 * side j * chiP j c y * ‖x - y‖ ^ (-s - 1) ≤ Fo M1 M2 M3 K s j c y x := by
          unfold Fo; rw [hc2y]; linarith
        linarith
      · push_neg at hx
        by_cases hy : ‖x - y‖ ≤ side j + ‖y - c‖ / 2
        · have hW' := W_sub_le hW (x := y) (y := x) (by rw [hyx]; exact hy)
          rw [hyx, norm_sub_rev] at hW'
          have h1 : fderiv ℝ (fun z : E n => ‖z‖ ^ (-s)) (x - y) (W x - W y) ≤
              M3 * chiP j c y * ‖x - y‖ ^ (-s) := by
            calc _ ≤ s * ‖x - y‖ ^ (-s - 1) * ‖W x - W y‖ := hfirst
              _ ≤ s * ‖x - y‖ ^ (-s - 1) * (CW * e17 * chiP j c y * ‖x - y‖) :=
                  mul_le_mul_of_nonneg_left hW' (by positivity)
              _ = M3 * chiP j c y * (‖x - y‖ ^ (-s - 1) * ‖x - y‖) := by simp only [M3]; ring
              _ = _ := by rw [hρs1]
          have hc3 : (if side j < ‖y - x‖ ∧ ‖y - x‖ ≤ RX j c y then
              M3 * chiP j c y * ‖y - x‖ ^ (-s) else 0) = M3 * chiP j c y * ‖x - y‖ ^ (-s) := by
            rw [hyx, if_pos ⟨hmid, by unfold RX; have := norm_nonneg (y - c); linarith⟩]
          have hFx : M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) ≤ Fo M1 M2 M3 K s j c x y := by
            unfold Fo; rw [hc2x]; linarith
          have hFy : M2 * side j * chiP j c y * ‖x - y‖ ^ (-s - 1) + M3 * chiP j c y * ‖x - y‖ ^ (-s) ≤
              Fo M1 M2 M3 K s j c y x := by
            unfold Fo; rw [hc2y, hc3]; linarith
          linarith
        · push_neg at hy
          have hWx := hW.2.1 x
          have hWy := hW.2.1 y
          have h1 : fderiv ℝ (fun z : E n => ‖z‖ ^ (-s)) (x - y) (W x - W y) ≤
              M3 * RX j c x * chiP j c x * ‖x - y‖ ^ (-s - 1) +
                M3 * RX j c y * chiP j c y * ‖x - y‖ ^ (-s - 1) := by
            have hnorm : ‖W x - W y‖ ≤ CW * RX j c x * chiP j c x + CW * RX j c y * chiP j c y :=
              (norm_sub_le _ _).trans (add_le_add hWx hWy)
            have hp : 0 ≤ s * ‖x - y‖ ^ (-s - 1) := by positivity
            have hRx := RX_pos j c x
            have hRy := RX_pos j c y
            calc _ ≤ s * ‖x - y‖ ^ (-s - 1) * ‖W x - W y‖ := hfirst
              _ ≤ s * ‖x - y‖ ^ (-s - 1) * (CW * RX j c x * chiP j c x + CW * RX j c y * chiP j c y) :=
                  mul_le_mul_of_nonneg_left hnorm hp
              _ ≤ s * ‖x - y‖ ^ (-s - 1) * (CW * e17 * RX j c x * chiP j c x +
                    CW * e17 * RX j c y * chiP j c y) := by
                  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hp
                  · have h0 := mul_nonneg (mul_nonneg hCW hRx.le) hχx
                    have := mul_le_mul_of_nonneg_right he17 h0
                    linarith
                  · have h0 := mul_nonneg (mul_nonneg hCW hRy.le) hχy
                    have := mul_le_mul_of_nonneg_right he17 h0
                    linarith
              _ = _ := by simp only [M3]; ring
          have hc4x : (if side j < ‖x - y‖ ∧ RX j c x / 2 ≤ ‖x - y‖ then
              M3 * RX j c x * chiP j c x * ‖x - y‖ ^ (-s - 1) else 0) =
              M3 * RX j c x * chiP j c x * ‖x - y‖ ^ (-s - 1) := by
            rw [if_pos ⟨hmid, by unfold RX; linarith⟩]
          have hc4y : (if side j < ‖y - x‖ ∧ RX j c y / 2 ≤ ‖y - x‖ then
              M3 * RX j c y * chiP j c y * ‖y - x‖ ^ (-s - 1) else 0) =
              M3 * RX j c y * chiP j c y * ‖x - y‖ ^ (-s - 1) := by
            rw [hyx, if_pos ⟨hmid, by unfold RX; linarith⟩]
          have hFx : M2 * side j * chiP j c x * ‖x - y‖ ^ (-s - 1) +
              M3 * RX j c x * chiP j c x * ‖x - y‖ ^ (-s - 1) ≤ Fo M1 M2 M3 K s j c x y := by
            unfold Fo; rw [hc2x, hc4x]; linarith
          have hFy : M2 * side j * chiP j c y * ‖x - y‖ ^ (-s - 1) +
              M3 * RX j c y * chiP j c y * ‖x - y‖ ^ (-s - 1) ≤ Fo M1 M2 M3 K s j c y x := by
            unfold Fo; rw [hc2y, hc4y]; linarith
          linarith

/-- Symmetrization: `∑_{i<l} f ≤ ∑_{i≠l} g` when `f(i,l) ≤ g(i,l) + g(l,i)` for `i < l`. -/
lemma sum_pairs_le (f g : Fin N → Fin N → ℝ) (h : ∀ i l, i < l → f i l ≤ g i l + g l i) :
    ∑ i, ∑ l, (if i < l then f i l else 0) ≤ ∑ i, ∑ l, (if i ≠ l then g i l else 0) := by
  calc ∑ i, ∑ l, (if i < l then f i l else 0)
      ≤ ∑ i, ∑ l, ((if i < l then g i l else 0) + (if i < l then g l i else 0)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        split_ifs with hil
        · exact h i l hil
        · simp
    _ = ∑ i, ∑ l, (if i < l then g i l else 0) + ∑ i, ∑ l, (if i < l then g l i else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    _ = ∑ i, ∑ l, (if i < l then g i l else 0) + ∑ i, ∑ l, (if l < i then g i l else 0) := by
        rw [Finset.sum_comm (f := fun i l => if i < l then g l i else 0)]
    _ = ∑ i, ∑ l, (if i ≠ l then g i l else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rcases lt_trichotomy i l with hil | hil | hil
        · simp [hil, ne_of_lt hil, not_lt.mpr hil.le]
        · subst hil; simp
        · simp [hil, ne_of_gt hil, not_lt.mpr hil.le]

end RieszPoincare.Providers.WholeRmesoDrift
