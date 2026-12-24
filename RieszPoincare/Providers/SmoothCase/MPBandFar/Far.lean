module

public import RieszPoincare.Providers.SmoothCase.MPBandFar.Pairs

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middle#far-pair-cost` (source L1123–L1145): `farStep : FarStep`

On the far region `ρ > c₁ r`, with `θ = u - s ∈ (0, 1)` and `δ = (d-u)/2 ≤ θ`, the neighbours of
one endpoint `x_i` (`R = R_i`) cost, by the shell sums of `Shell.lean`,
* first-order field, `2ρ ≤ R`: `∑_{c₁r ≤ ρ ≤ R/2} ρ^{-s} ≤ C L_X N R^θ` (`inc_sum`);
* first-order field, `R ≤ 3ρ`: `R ∑_{ρ ≥ R/3} ρ^{-s-1} ≤ C L_X N R^θ` (`dec_sum`);
* second order and acceleration: `r² ∑_{ρ ≥ c₁r} ρ^{-s-2} + r ∑_{ρ ≥ c₁r} ρ^{-s-1}
  ≤ C L_X N r^θ` (`dec_sum`, `u - s - 2 < u - s - 1 < 0`);
so `∑_k ≤ C χ_i L_X N R_i^θ ≤ C χ_i L_X N R_i^δ` (`R_i ≤ 1 + √d`), and
`∑_i χ_i R_i^δ ≤ C L_X m_r r^δ` (`weightedShellSum`, `σ = δ < d - u`).  With `β ≤ B` and
`∑_Q w̃_Q L_X² ≤ 2` this gives `C m_r r^δ` (`C` depending on `B`), for every `a₀, c₁ > 0`.
-/

open Finset Real

namespace RieszPoincare.Providers.SmoothCase.MPBandFar

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d N : ℕ}

/-- Pointwise splitting of the far endpoint weight. -/
lemma far_endPt (j : ℕ) (c : UnitAddTorus (Fin d)) {s Kx c₁ : ℝ} (_hKx0 : 0 ≤ Kx)
    (hKx : Kx ≤ 1) (p : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : c₁ * ((2 : ℝ) ^ j)⁻¹ < ρ)
    (hc₁ : 0 < c₁) :
    endPt j c s Kx p ρ ≤ chiP d j c p *
      ((if c₁ * ((2 : ℝ) ^ j)⁻¹ ≤ ρ ∧ ρ ≤ RX j c p / 2 then ρ ^ (-s) else 0) +
        RX j c p * (if RX j c p / 3 ≤ ρ then ρ ^ (-(s + 1)) else 0) +
        (((2 : ℝ) ^ j)⁻¹) ^ (2 : ℝ) *
          (if c₁ * ((2 : ℝ) ^ j)⁻¹ ≤ ρ then ρ ^ (-(s + 2)) else 0) +
        (((2 : ℝ) ^ j)⁻¹) ^ (1 : ℝ) *
          (if c₁ * ((2 : ℝ) ^ j)⁻¹ ≤ ρ then ρ ^ (-(s + 1)) else 0)) := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hR0 : 0 ≤ RX j c p := hr0.le.trans (r_le_RX j c p)
  unfold endPt
  rw [← hr]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have a1 : (if 2 * ρ ≤ RX j c p then ρ ^ (-s) else 0) ≤
      (if c₁ * r ≤ ρ ∧ ρ ≤ RX j c p / 2 then ρ ^ (-s) else 0) := by
    by_cases h : 2 * ρ ≤ RX j c p
    · rw [if_pos h, if_pos ⟨by linarith, by linarith⟩]
    · rw [if_neg h]; split_ifs <;> positivity
  have a2 : (if RX j c p ≤ 3 * ρ then RX j c p * ρ ^ (-(s + 1)) else 0) ≤
      RX j c p * (if RX j c p / 3 ≤ ρ then ρ ^ (-(s + 1)) else 0) := by
    by_cases h : RX j c p ≤ 3 * ρ
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h]; split_ifs <;> positivity
  have hle : c₁ * r ≤ ρ := by linarith
  rw [if_pos hle, if_pos hle]
  have a3 : Kx * (r ^ (2 : ℝ) * ρ ^ (-(s + 2)) + r ^ (1 : ℝ) * ρ ^ (-(s + 1))) ≤
      r ^ (2 : ℝ) * ρ ^ (-(s + 2)) + r ^ (1 : ℝ) * ρ ^ (-(s + 1)) := by
    have : 0 ≤ r ^ (2 : ℝ) * ρ ^ (-(s + 2)) + r ^ (1 : ℝ) * ρ ^ (-(s + 1)) := by positivity
    nlinarith
  linarith

/-- Conversion of the four shell bounds to `R^θ`. -/
lemma far_conv {R r c₁ θ Ci Cd1 Cd2 Cd3 : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hc₁ : 0 < c₁)
    (hθ0 : 0 ≤ θ) (hCi : 0 ≤ Ci) :
    Ci * (R / 2) ^ θ + R * (Cd1 * (R / 3) ^ (θ - 1)) + r ^ (2 : ℝ) * (Cd2 * (c₁ * r) ^ (θ - 2)) +
        r ^ (1 : ℝ) * (Cd3 * (c₁ * r) ^ (θ - 1)) ≤
      (Ci + Cd1 * ((3 : ℝ) ^ (θ - 1))⁻¹ + |Cd2| * c₁ ^ (θ - 2) + |Cd3| * c₁ ^ (θ - 1)) * R ^ θ := by
  have hR : 0 < R := hr.trans_le hrR
  have h1 : (R / 2) ^ θ ≤ R ^ θ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hθ0
  have h2 : R * (R / 3) ^ (θ - 1) = ((3 : ℝ) ^ (θ - 1))⁻¹ * R ^ θ := by
    rw [Real.div_rpow hR.le (by norm_num), mul_div_assoc', mul_comm R,
      ← Real.rpow_add_one hR.ne', show θ - 1 + 1 = θ by ring]
    field_simp
  have hrθ : r ^ θ ≤ R ^ θ := Real.rpow_le_rpow hr.le hrR hθ0
  have h3 : r ^ (2 : ℝ) * (c₁ * r) ^ (θ - 2) = c₁ ^ (θ - 2) * r ^ θ := by
    rw [Real.mul_rpow hc₁.le hr.le, mul_left_comm, ← Real.rpow_add hr, show 2 + (θ - 2) = θ by ring]
  have h4 : r ^ (1 : ℝ) * (c₁ * r) ^ (θ - 1) = c₁ ^ (θ - 1) * r ^ θ := by
    rw [Real.mul_rpow hc₁.le hr.le, mul_left_comm, ← Real.rpow_add hr, show 1 + (θ - 1) = θ by ring]
  have e3 : r ^ (2 : ℝ) * (Cd2 * (c₁ * r) ^ (θ - 2)) ≤ |Cd2| * c₁ ^ (θ - 2) * R ^ θ := by
    rw [mul_left_comm, h3]
    calc Cd2 * (c₁ ^ (θ - 2) * r ^ θ) ≤ |Cd2| * (c₁ ^ (θ - 2) * r ^ θ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cd2| * (c₁ ^ (θ - 2) * R ^ θ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrθ (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  have e4 : r ^ (1 : ℝ) * (Cd3 * (c₁ * r) ^ (θ - 1)) ≤ |Cd3| * c₁ ^ (θ - 1) * R ^ θ := by
    rw [mul_left_comm, h4]
    calc Cd3 * (c₁ ^ (θ - 1) * r ^ θ) ≤ |Cd3| * (c₁ ^ (θ - 1) * r ^ θ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cd3| * (c₁ ^ (θ - 1) * R ^ θ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrθ (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  have e2 : R * (Cd1 * (R / 3) ^ (θ - 1)) = Cd1 * ((3 : ℝ) ^ (θ - 1))⁻¹ * R ^ θ := by
    rw [mul_left_comm, h2]; ring
  have e1 : Ci * (R / 2) ^ θ ≤ Ci * R ^ θ := mul_le_mul_of_nonneg_left h1 hCi
  rw [e2]
  nlinarith

/-- **`eq:middle#far-pair-cost`** (L1123–L1145). -/
theorem farStep : FarStep := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV a₀ ha₀ c₁ hc₁
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by linarith
  have hξ0 := xi_pos_of_admT hs ht
  obtain ⟨A, hA, hP⟩ := abs_pairAt_le hd hs hsd ha hξ0 mexp hCV ha₀
  set u : ℝ := (d + s) / 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  set θ : ℝ := u - s with hθ
  have hθ0 : 0 < θ := by rw [hθ, hu]; linarith
  have hsu : s < u := by linarith
  have hu1 : u < s + 1 := by rw [hu]; linarith
  have hu2 : u < s + 2 := by linarith
  set δ : ℝ := ((d : ℝ) - u) / 2 with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ, hu]; linarith
  have hδθ : δ ≤ θ := by rw [hδ, hθ, hu]; linarith
  have hδu : δ < (d : ℝ) - u := by rw [hδ, hu]; linarith
  obtain ⟨Cδ, hCδ, hshδ⟩ := weightedShellSum d hd1 u δ hu0 hδ0 hδu
  set Ci : ℝ := 9 ^ d * 2 ^ u * (1 + c₁⁻¹) ^ u * 2 ^ u *
    ((2 : ℝ) ^ (u - s) / ((2 : ℝ) ^ (u - s) - 1)) with hCi
  have hq1 : 1 < (2 : ℝ) ^ (u - s) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hCi0 : 0 ≤ Ci := by
    have : 0 < (2 : ℝ) ^ (u - s) - 1 := by linarith
    positivity
  set Cd1 : ℝ := 9 ^ d * 2 ^ u * (1 + (1 / 3 : ℝ)⁻¹) ^ u * 2 ^ u / (1 - (2 : ℝ) ^ (u - (s + 1)))
    with hCd1
  have hCd10 : 0 ≤ Cd1 := by
    have : (2 : ℝ) ^ (u - (s + 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 < 1 - (2 : ℝ) ^ (u - (s + 1)) := by linarith
    positivity
  set Cd2 : ℝ := 9 ^ d * 2 ^ u * (1 + c₁⁻¹) ^ u * 2 ^ u / (1 - (2 : ℝ) ^ (u - (s + 2))) with hCd2
  set Cd3 : ℝ := 9 ^ d * 2 ^ u * (1 + c₁⁻¹) ^ u * 2 ^ u / (1 - (2 : ℝ) ^ (u - (s + 1))) with hCd3
  set Cf : ℝ := Ci + Cd1 * ((3 : ℝ) ^ (θ - 1))⁻¹ + |Cd2| * c₁ ^ (θ - 2) + |Cd3| * c₁ ^ (θ - 1)
    with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set M : ℝ := 1 + √(d : ℝ) with hM
  have hM0 : 0 < M := by positivity
  set Kf : ℝ := A * Cf * M ^ (θ - δ) * Cδ with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  refine ⟨1, one_pos, 2 * (|B| * Kf), by positivity, ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f j hR V hV X _hX
  obtain ⟨hN, hβ0, hβB, -⟩ := hR
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set K : ℝ := (1 + (j : ℝ)) ^ mexp with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  set Kx : ℝ := K ^ (-(2 + s - t)) with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  have hKx1 : Kx ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
  set Lv : ℝ := Lx d u j X with hLv
  have hLv0 : 0 ≤ Lv := zero_le_one.trans (one_le_Lx u j X)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hcube : ∀ κ' : Fin d → ℤ, β * ((N : ℝ)⁻¹ *
      farAbs j c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X)) ≤
      Lv ^ 2 * (|B| * Kf * (mr N u j * r ^ δ)) := by
    intro κ'
    set c := cellCenter d j κ'
    have hfar : farAbs j c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X) ≤
        A * ∑ i, ∑ k, (if c₁ * r < pairRho X i k then
          endPt j c s Kx (X i) (pairRho X i k) else 0) :=
      regionAbs_le X (fun ρ => c₁ * r < ρ) (fun ρ h => lt_trans (by positivity) h)
        (pairAt d j κ' s a t mexp a₀ (V κ') X) (endPt j c s Kx) hA
        (fun p ρ hρ => endPt_nonneg j c s hKx0 p hρ)
        (fun i k hρ => hP j κ' (V κ') (hV κ') X i k hρ)
    have hlab : ∀ i, ∑ k, (if c₁ * r < pairRho X i k then
          endPt j c s Kx (X i) (pairRho X i k) else 0) ≤
        chiP d j c (X i) * RX j c (X i) ^ δ * (Lv * N * Cf * M ^ (θ - δ)) := by
      intro i
      set R := RX j c (X i) with hRdef
      set χ := chiP d j c (X i) with hχdef
      have hχ0 : 0 ≤ χ := sq_nonneg _
      have hrR : r ≤ R := r_le_RX j c (X i)
      have hR0 : 0 < R := hr0.trans_le hrR
      have hRM : R ≤ M := by
        rw [hRdef, hM]; unfold RX; linarith [tnorm_le_sqrt (X i - c)]
      have hnn : ∀ k (P : Prop) [Decidable P] (p : ℝ), 0 ≤ (if P then pairRho X i k ^ p else 0) :=
        fun k P _ p => by split_ifs
                          · exact Real.rpow_nonneg (pairRho_nonneg X i k) _
                          · exact le_rfl
      have hpt : ∀ k, (if c₁ * r < pairRho X i k then
          endPt j c s Kx (X i) (pairRho X i k) else 0) ≤
          χ * ((if c₁ * r ≤ pairRho X i k ∧ pairRho X i k ≤ R / 2 then
                pairRho X i k ^ (-s) else 0) +
              R * (if R / 3 ≤ pairRho X i k then pairRho X i k ^ (-(s + 1)) else 0) +
              r ^ (2 : ℝ) * (if c₁ * r ≤ pairRho X i k then pairRho X i k ^ (-(s + 2)) else 0) +
              r ^ (1 : ℝ) * (if c₁ * r ≤ pairRho X i k then pairRho X i k ^ (-(s + 1)) else 0)) := by
        intro k
        by_cases h : c₁ * r < pairRho X i k
        · rw [if_pos h]
          exact far_endPt j c hKx0 hKx1 (X i) h hc₁
        · rw [if_neg h]
          have := hnn k (c₁ * r ≤ pairRho X i k ∧ pairRho X i k ≤ R / 2) (-s)
          have := hnn k (R / 3 ≤ pairRho X i k) (-(s + 1))
          have := hnn k (c₁ * r ≤ pairRho X i k) (-(s + 2))
          have := hnn k (c₁ * r ≤ pairRho X i k) (-(s + 1))
          positivity
      have hS1 := inc_sum hu0 j X i (c := c₁) (a := c₁ * r) (p := s) (b := R / 2) hc₁ le_rfl
        hs0.le hsu (by positivity)
      have hS2 := dec_sum hu0 j X i (c := 1 / 3) (a := R / 3) (p := s + 1) (by norm_num)
        (by linarith) hu1
      have hS3 := dec_sum hu0 j X i (c := c₁) (a := c₁ * r) (p := s + 2) hc₁ le_rfl hu2
      have hS4 := dec_sum hu0 j X i (c := c₁) (a := c₁ * r) (p := s + 1) hc₁ le_rfl hu1
      rw [← hCi] at hS1
      rw [← hCd1] at hS2
      rw [← hCd2] at hS3
      rw [← hCd3] at hS4
      rw [show u - (s + 1) = θ - 1 by rw [hθ]; ring] at hS2 hS4
      rw [show u - (s + 2) = θ - 2 by rw [hθ]; ring] at hS3
      rw [← hθ] at hS1
      have hconv := far_conv (Cd1 := Cd1) (Cd2 := Cd2) (Cd3 := Cd3) hr0 hrR hc₁ hθ0.le hCi0
      have hRθ : R ^ θ ≤ M ^ (θ - δ) * R ^ δ := by
        have e : R ^ θ = R ^ (θ - δ) * R ^ δ := by
          rw [← Real.rpow_add hR0, show θ - δ + δ = θ by ring]
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hR0.le hRM (by linarith)) (Real.rpow_nonneg hR0.le _)
      set S1 := ∑ k, (if c₁ * r ≤ pairRho X i k ∧ pairRho X i k ≤ R / 2 then
          pairRho X i k ^ (-s) else 0)
      set S2 := ∑ k, (if R / 3 ≤ pairRho X i k then pairRho X i k ^ (-(s + 1)) else 0)
      set S3 := ∑ k, (if c₁ * r ≤ pairRho X i k then pairRho X i k ^ (-(s + 2)) else 0)
      set S4 := ∑ k, (if c₁ * r ≤ pairRho X i k then pairRho X i k ^ (-(s + 1)) else 0)
      have hsplit : ∑ k, χ * ((if c₁ * r ≤ pairRho X i k ∧ pairRho X i k ≤ R / 2 then
                pairRho X i k ^ (-s) else 0) +
              R * (if R / 3 ≤ pairRho X i k then pairRho X i k ^ (-(s + 1)) else 0) +
              r ^ (2 : ℝ) * (if c₁ * r ≤ pairRho X i k then pairRho X i k ^ (-(s + 2)) else 0) +
              r ^ (1 : ℝ) * (if c₁ * r ≤ pairRho X i k then pairRho X i k ^ (-(s + 1)) else 0)) =
          χ * (S1 + R * S2 + r ^ (2 : ℝ) * S3 + r ^ (1 : ℝ) * S4) := by
        simp only [S1, S2, S3, S4, mul_sum, ← sum_add_distrib]
      have hS1' : S1 ≤ Lv * N * (Ci * (R / 2) ^ θ) := by
        calc S1 ≤ Ci * Lv * N * (R / 2) ^ θ := hS1
          _ = _ := by ring
      have hS2' : R * S2 ≤ Lv * N * (R * (Cd1 * (R / 3) ^ (θ - 1))) := by
        calc R * S2 ≤ R * (Cd1 * Lv * N * (R / 3) ^ (θ - 1)) :=
              mul_le_mul_of_nonneg_left hS2 hR0.le
          _ = _ := by ring
      have hS3' : r ^ (2 : ℝ) * S3 ≤ Lv * N * (r ^ (2 : ℝ) * (Cd2 * (c₁ * r) ^ (θ - 2))) := by
        calc r ^ (2 : ℝ) * S3 ≤ r ^ (2 : ℝ) * (Cd2 * Lv * N * (c₁ * r) ^ (θ - 2)) :=
              mul_le_mul_of_nonneg_left hS3 (by positivity)
          _ = _ := by ring
      have hS4' : r ^ (1 : ℝ) * S4 ≤ Lv * N * (r ^ (1 : ℝ) * (Cd3 * (c₁ * r) ^ (θ - 1))) := by
        calc r ^ (1 : ℝ) * S4 ≤ r ^ (1 : ℝ) * (Cd3 * Lv * N * (c₁ * r) ^ (θ - 1)) :=
              mul_le_mul_of_nonneg_left hS4 (by positivity)
          _ = _ := by ring
      have hLN : 0 ≤ Lv * N := by positivity
      have htot : S1 + R * S2 + r ^ (2 : ℝ) * S3 + r ^ (1 : ℝ) * S4 ≤
          Lv * N * (Cf * (M ^ (θ - δ) * R ^ δ)) := by
        calc S1 + R * S2 + r ^ (2 : ℝ) * S3 + r ^ (1 : ℝ) * S4
            ≤ Lv * N * (Ci * (R / 2) ^ θ + R * (Cd1 * (R / 3) ^ (θ - 1)) +
                r ^ (2 : ℝ) * (Cd2 * (c₁ * r) ^ (θ - 2)) +
                r ^ (1 : ℝ) * (Cd3 * (c₁ * r) ^ (θ - 1))) := by
              rw [mul_add, mul_add, mul_add]; linarith
          _ ≤ Lv * N * (Cf * R ^ θ) := mul_le_mul_of_nonneg_left hconv hLN
          _ ≤ Lv * N * (Cf * (M ^ (θ - δ) * R ^ δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRθ hCf0) hLN
      calc _ ≤ _ := sum_le_sum fun k _ => hpt k
        _ = χ * (S1 + R * S2 + r ^ (2 : ℝ) * S3 + r ^ (1 : ℝ) * S4) := hsplit
        _ ≤ χ * (Lv * N * (Cf * (M ^ (θ - δ) * R ^ δ))) := mul_le_mul_of_nonneg_left htot hχ0
        _ = _ := by ring
    have hsum : ∑ i, ∑ k, (if c₁ * r < pairRho X i k then
          endPt j c s Kx (X i) (pairRho X i k) else 0) ≤
        (Lv * N * Cf * M ^ (θ - δ)) * (Cδ * Lv * mr N u j * r ^ δ) := by
      calc _ ≤ ∑ i, chiP d j c (X i) * RX j c (X i) ^ δ * (Lv * N * Cf * M ^ (θ - δ)) :=
            sum_le_sum fun i _ => hlab i
        _ = (Lv * N * Cf * M ^ (θ - δ)) * ∑ i, chiP d j c (X i) * RX j c (X i) ^ δ := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hshδ N j c X) (by positivity)
    have hNinv : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
    have hfin : (N : ℝ)⁻¹ * (A * ((Lv * N * Cf * M ^ (θ - δ)) * (Cδ * Lv * mr N u j * r ^ δ))) =
        Lv ^ 2 * (Kf * (mr N u j * r ^ δ)) := by
      calc _ = ((N : ℝ)⁻¹ * N) * (Lv ^ 2 * (A * Cf * M ^ (θ - δ) * Cδ * (mr N u j * r ^ δ))) := by
            ring
        _ = _ := by rw [hNinv, one_mul]
    have hmr0 := mr_nonneg N u j
    have hβ : β ≤ |B| := hβB.trans (le_abs_self B)
    calc β * ((N : ℝ)⁻¹ * farAbs j c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))
        ≤ β * ((N : ℝ)⁻¹ * (A * ((Lv * N * Cf * M ^ (θ - δ)) * (Cδ * Lv * mr N u j * r ^ δ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hfar.trans (mul_le_mul_of_nonneg_left hsum hA)) (by positivity)) hβ0
      _ = β * (Lv ^ 2 * (Kf * (mr N u j * r ^ δ))) := by rw [hfin]
      _ ≤ |B| * (Lv ^ 2 * (Kf * (mr N u j * r ^ δ))) :=
          mul_le_mul_of_nonneg_right hβ (by positivity)
      _ = _ := by ring
  have hw : ∀ κ' ∈ cellBox d j, wS d u j X κ' * (β * ((N : ℝ)⁻¹ *
      farAbs j c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))) ≤
      wS d u j X κ' * (Lv ^ 2 * (|B| * Kf * (mr N u j * r ^ δ))) :=
    fun κ' _ => mul_le_mul_of_nonneg_left (hcube κ') (wS_pos _ j X κ').le
  have hM0' : 0 ≤ |B| * Kf * (mr N u j * r ^ δ) := by
    have := mr_nonneg N u j
    positivity
  calc _ ≤ _ := sum_le_sum hw
    _ ≤ 2 * (|B| * Kf * (mr N u j * r ^ δ)) := sum_wS_mul_le j X hM0'
    _ = _ := by ring

end RieszPoincare.Providers.SmoothCase.MPBandFar
