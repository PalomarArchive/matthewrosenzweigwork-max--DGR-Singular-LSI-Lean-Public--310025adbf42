module

public import RieszPoincare.Providers.SmoothCase.MPBandFar.Pairs

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middle#band-pair-cost` (source L1112–L1121): `bandStep : BandStep`

On the added band `c₁ r/K < ρ ≤ c₁ r` every endpoint weight is at most
`χ (4c₁^{-s} + c₁^{-s-2} + c₁^{-s-1}) K^{s+2} r^{-s}` (`band_endPt`), every endpoint has at most
`C L_X N ((c₁+1) r)^u` band neighbours (`count_le`), `∑_i χ_i ≤ C L_X m_r`
(`weightedShellSum`, `σ = 0`), and `∑_Q w̃_Q L_X² ≤ 2` (`sum_wS_mul_le`).  Hence
`∑_Q w̃_Q (β/N) ∑_{band} |pair| ≤ C B m_r K^{s+2} r^{u-s}`, for every `a₀ > 0`, `c₁ > 0`
(the endpoint bound `|V| ≤ C_V R χ` covers `R ≤ 3ρ`, so no smallness of `c₁` is used).
-/

open Finset Real

namespace RieszPoincare.Providers.SmoothCase.MPBandFar

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d N : ℕ}

/-- `r^q ρ^{-(s+q)} ≤ c₁^{-(s+q)} K^{s+2} r^{-s}` for `ρ > c₁ r/K`, `0 ≤ q ≤ 2`. -/
lemma band_term {r K c₁ ρ s q : ℝ} (hr : 0 < r) (hK : 1 ≤ K) (hc : 0 < c₁) (hs : 0 ≤ s)
    (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (hρ : c₁ * r / K < ρ) :
    r ^ q * ρ ^ (-(s + q)) ≤ c₁ ^ (-(s + q)) * (K ^ (s + 2) * r ^ (-s)) := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hρ0 : 0 < c₁ * r / K := by positivity
  have h1 : ρ ^ (-(s + q)) ≤ (c₁ * r / K) ^ (-(s + q)) :=
    Real.rpow_le_rpow_of_nonpos hρ0 hρ.le (by linarith)
  have h2 : (c₁ * r / K) ^ (-(s + q)) = c₁ ^ (-(s + q)) * r ^ (-(s + q)) * K ^ (s + q) := by
    rw [Real.div_rpow (by positivity) hK0.le, Real.mul_rpow hc.le hr.le, Real.rpow_neg hK0.le,
      div_inv_eq_mul]
  have h3 : r ^ q * r ^ (-(s + q)) = r ^ (-s) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have h4 : K ^ (s + q) ≤ K ^ (s + 2) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  calc r ^ q * ρ ^ (-(s + q)) ≤ r ^ q * (c₁ * r / K) ^ (-(s + q)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c₁ ^ (-(s + q)) * (r ^ q * r ^ (-(s + q))) * K ^ (s + q) := by rw [h2]; ring
    _ = c₁ ^ (-(s + q)) * r ^ (-s) * K ^ (s + q) := by rw [h3]
    _ ≤ c₁ ^ (-(s + q)) * r ^ (-s) * K ^ (s + 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- The endpoint weight on the band. -/
lemma band_endPt (j : ℕ) (c : UnitAddTorus (Fin d)) {s Kx c₁ K : ℝ} (hs : 0 ≤ s) (hc₁ : 0 < c₁)
    (hK : 1 ≤ K) (_hKx0 : 0 ≤ Kx) (hKx : Kx ≤ 1) (p : UnitAddTorus (Fin d)) {ρ : ℝ}
    (hlo : c₁ * ((2 : ℝ) ^ j)⁻¹ / K < ρ) :
    endPt j c s Kx p ρ ≤ chiP d j c p * ((4 * c₁ ^ (-s) + c₁ ^ (-(s + 2)) + c₁ ^ (-(s + 1))) *
      (K ^ (s + 2) * (((2 : ℝ) ^ j)⁻¹) ^ (-s))) := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hρ0 : 0 < ρ := lt_trans (by positivity) hlo
  set KK : ℝ := K ^ (s + 2) * r ^ (-s) with hKK
  have t0 : ρ ^ (-s) ≤ c₁ ^ (-s) * KK := by
    have := band_term (q := 0) hr0 hK hc₁ hs le_rfl (by norm_num) hlo
    simpa using this
  have t2 : r ^ (2 : ℝ) * ρ ^ (-(s + 2)) ≤ c₁ ^ (-(s + 2)) * KK :=
    band_term hr0 hK hc₁ hs (by norm_num) le_rfl hlo
  have t1 : r ^ (1 : ℝ) * ρ ^ (-(s + 1)) ≤ c₁ ^ (-(s + 1)) * KK :=
    band_term hr0 hK hc₁ hs (by norm_num) (by norm_num) hlo
  have hρs : ρ * ρ ^ (-(s + 1)) = ρ ^ (-s) := by
    rw [mul_comm, ← Real.rpow_add_one hρ0.ne']; congr 1; ring
  have a1 : (if 2 * ρ ≤ RX j c p then ρ ^ (-s) else 0) ≤ ρ ^ (-s) := by
    split_ifs
    · exact le_rfl
    · positivity
  have a2 : (if RX j c p ≤ 3 * ρ then RX j c p * ρ ^ (-(s + 1)) else 0) ≤ 3 * ρ ^ (-s) := by
    split_ifs with h
    · calc RX j c p * ρ ^ (-(s + 1)) ≤ 3 * ρ * ρ ^ (-(s + 1)) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ = 3 * ρ ^ (-s) := by rw [mul_assoc, hρs]
    · positivity
  have a3 : Kx * (r ^ (2 : ℝ) * ρ ^ (-(s + 2)) + r ^ (1 : ℝ) * ρ ^ (-(s + 1))) ≤
      r ^ (2 : ℝ) * ρ ^ (-(s + 2)) + r ^ (1 : ℝ) * ρ ^ (-(s + 1)) := by
    have : 0 ≤ r ^ (2 : ℝ) * ρ ^ (-(s + 2)) + r ^ (1 : ℝ) * ρ ^ (-(s + 1)) := by positivity
    nlinarith
  unfold endPt
  rw [← hr]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc _ ≤ ρ ^ (-s) + 3 * ρ ^ (-s) +
        (r ^ (2 : ℝ) * ρ ^ (-(s + 2)) + r ^ (1 : ℝ) * ρ ^ (-(s + 1))) := by linarith
    _ ≤ c₁ ^ (-s) * KK + 3 * (c₁ ^ (-s) * KK) + (c₁ ^ (-(s + 2)) * KK + c₁ ^ (-(s + 1)) * KK) := by
        linarith
    _ = _ := by ring

/-- **`eq:middle#band-pair-cost`** (L1112–L1121). -/
theorem bandStep : BandStep := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV a₀ ha₀ c₁ hc₁
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by linarith
  have hξ0 := xi_pos_of_admT hs ht
  obtain ⟨A, hA, hP⟩ := abs_pairAt_le hd hs hsd ha hξ0 mexp hCV ha₀
  set u : ℝ := (d + s) / 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  obtain ⟨C0, hC0, hsh0⟩ := weightedShellSum d hd1 u 0 hu0 le_rfl (by rw [hu]; linarith)
  set Cb : ℝ := 4 * c₁ ^ (-s) + c₁ ^ (-(s + 2)) + c₁ ^ (-(s + 1)) with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set Cn : ℝ := 9 ^ d * 2 ^ u * (1 + (1 : ℝ)⁻¹) ^ u with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  set Kb : ℝ := A * Cb * Cn * (c₁ + 1) ^ u * C0 with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  refine ⟨1, one_pos, 2 * Kb, by positivity, ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f j hR V hV X _hX
  obtain ⟨hN, hβ0, hβB, -⟩ := hR
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set K : ℝ := (1 + (j : ℝ)) ^ mexp with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  set Kx : ℝ := K ^ (-(2 + s - t)) with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  have hKx1 : Kx ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
  set Lv : ℝ := Lx d u j X with hLv
  have hLv0 : 0 ≤ Lv := zero_le_one.trans (one_le_Lx u j X)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set v : ℝ := (c₁ + 1) * r with hv
  have hv1 : 1 * r ≤ v := by rw [hv]; nlinarith
  set KK : ℝ := K ^ (s + 2) * r ^ (-s) with hKK
  have hKK0 : 0 ≤ KK := by positivity
  -- per cube
  have hcube : ∀ κ' : Fin d → ℤ, β * ((N : ℝ)⁻¹ *
      bandAbs j mexp c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X)) ≤
      Lv ^ 2 * (Kb * (mr N u j * (B * K ^ (s + 2) * r ^ (u - s)))) := by
    intro κ'
    set c := cellCenter d j κ'
    -- reduce to endpoint sums
    have hreg := regionAbs_le X (fun ρ => c₁ * r / K < ρ ∧ ρ ≤ c₁ * r)
      (fun ρ h => lt_trans (by positivity) h.1) (pairAt d j κ' s a t mexp a₀ (V κ') X)
      (endPt j c s Kx) hA (fun p ρ hρ => endPt_nonneg j c s hKx0 p hρ)
      (fun i k hρ => hP j κ' (V κ') (hV κ') X i k hρ)
    simp only [ite_and] at hreg
    have hband : bandAbs j mexp c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X) ≤
        A * ∑ i, ∑ k, (if c₁ * r / K < pairRho X i k then
          (if pairRho X i k ≤ c₁ * r then endPt j c s Kx (X i) (pairRho X i k) else 0) else 0) :=
      hreg
    -- per label
    have hlab : ∀ i, ∑ k, (if c₁ * r / K < pairRho X i k then
          (if pairRho X i k ≤ c₁ * r then endPt j c s Kx (X i) (pairRho X i k) else 0) else 0) ≤
        chiP d j c (X i) * (Cb * KK) * (Cn * Lv * N * v ^ u) := by
      intro i
      have hpt : ∀ k, (if c₁ * r / K < pairRho X i k then
          (if pairRho X i k ≤ c₁ * r then endPt j c s Kx (X i) (pairRho X i k) else 0) else 0) ≤
          (if pairRho X i k < v then chiP d j c (X i) * (Cb * KK) else 0) := by
        intro k
        have hχ0 : 0 ≤ chiP d j c (X i) * (Cb * KK) := by
          have := sq_nonneg (profH d j c (X i)); unfold chiP; positivity
        by_cases h1 : c₁ * r / K < pairRho X i k
        · by_cases h2 : pairRho X i k ≤ c₁ * r
          · have hlt : pairRho X i k < v := by rw [hv]; nlinarith
            rw [if_pos h1, if_pos h2, if_pos hlt]
            exact band_endPt j c hs0.le hc₁ hK1 hKx0 hKx1 (X i) h1
          · rw [if_pos h1, if_neg h2]; split_ifs <;> simp [hχ0]
        · rw [if_neg h1]; split_ifs <;> simp [hχ0]
      refine (sum_le_sum fun k _ => hpt k).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hcnt := count_le hu0 j X i one_pos hv1
      have hχ0 : 0 ≤ chiP d j c (X i) * (Cb * KK) := by
        have := sq_nonneg (profH d j c (X i)); unfold chiP; positivity
      calc chiP d j c (X i) * (Cb * KK) * ((univ.filter fun k => pairRho X i k < v).card : ℝ)
          ≤ chiP d j c (X i) * (Cb * KK) * (9 ^ d * 2 ^ u * (1 + (1 : ℝ)⁻¹) ^ u * Lv * N * v ^ u) :=
            mul_le_mul_of_nonneg_left hcnt hχ0
        _ = _ := by rw [hCn]
    have hsum : ∑ i, ∑ k, (if c₁ * r / K < pairRho X i k then
          (if pairRho X i k ≤ c₁ * r then endPt j c s Kx (X i) (pairRho X i k) else 0) else 0) ≤
        (Cb * KK) * (Cn * Lv * N * v ^ u) * (C0 * Lv * mr N u j) := by
      have hs1 := hsh0 N j c X
      simp only [Real.rpow_zero, mul_one] at hs1
      calc _ ≤ ∑ i, chiP d j c (X i) * (Cb * KK) * (Cn * Lv * N * v ^ u) :=
            sum_le_sum fun i _ => hlab i
        _ = (Cb * KK) * (Cn * Lv * N * v ^ u) * ∑ i, chiP d j c (X i) := by
            rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (by positivity)
    have hvu : v ^ u = (c₁ + 1) ^ u * r ^ u := by
      rw [hv, Real.mul_rpow (by positivity) hr0.le]
    have hKKu : KK * r ^ u = K ^ (s + 2) * r ^ (u - s) := by
      rw [hKK, mul_assoc, ← Real.rpow_add hr0, show -s + u = u - s by ring]
    have hfin : (N : ℝ)⁻¹ * (A * ((Cb * KK) * (Cn * Lv * N * v ^ u) * (C0 * Lv * mr N u j))) =
        Lv ^ 2 * (Kb * (mr N u j * (K ^ (s + 2) * r ^ (u - s)))) := by
      rw [hvu, show (Cb * KK) * (Cn * Lv * N * ((c₁ + 1) ^ u * r ^ u)) * (C0 * Lv * mr N u j) =
        (Cb * Cn * (c₁ + 1) ^ u * C0) * (KK * r ^ u) * (Lv ^ 2 * N * mr N u j) by ring, hKKu,
        hKb]
      have hNinv : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
      calc _ = ((N : ℝ)⁻¹ * N) * (Lv ^ 2 * (A * Cb * Cn * (c₁ + 1) ^ u * C0 *
            (mr N u j * (K ^ (s + 2) * r ^ (u - s))))) := by ring
        _ = _ := by rw [hNinv, one_mul]
    have hmr0 := mr_nonneg N u j
    calc β * ((N : ℝ)⁻¹ * bandAbs j mexp c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))
        ≤ β * ((N : ℝ)⁻¹ * (A * ((Cb * KK) * (Cn * Lv * N * v ^ u) * (C0 * Lv * mr N u j)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hband.trans (mul_le_mul_of_nonneg_left hsum hA)) (by positivity)) hβ0
      _ = Lv ^ 2 * (Kb * mr N u j) * (β * (K ^ (s + 2) * r ^ (u - s))) := by rw [hfin]; ring
      _ ≤ Lv ^ 2 * (Kb * mr N u j) * (B * (K ^ (s + 2) * r ^ (u - s))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hβB (by positivity)) (by positivity)
      _ = _ := by ring
  have hw : ∀ κ' ∈ cellBox d j, wS d u j X κ' * (β * ((N : ℝ)⁻¹ *
      bandAbs j mexp c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))) ≤
      wS d u j X κ' * (Lv ^ 2 * (Kb * (mr N u j * (B * K ^ (s + 2) * r ^ (u - s))))) :=
    fun κ' _ => mul_le_mul_of_nonneg_left (hcube κ') (wS_pos _ j X κ').le
  have hM0 : 0 ≤ Kb * (mr N u j * (B * K ^ (s + 2) * r ^ (u - s))) := by
    have := mr_nonneg N u j
    have hB0 : 0 ≤ B := hβ0.trans hβB
    positivity
  calc _ ≤ _ := sum_le_sum hw
    _ ≤ 2 * (Kb * (mr N u j * (B * K ^ (s + 2) * r ^ (u - s)))) := sum_wS_mul_le j X hM0
    _ = _ := by ring

end RieszPoincare.Providers.SmoothCase.MPBandFar
