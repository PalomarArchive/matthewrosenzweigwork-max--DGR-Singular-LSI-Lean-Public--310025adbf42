import RieszPoincare.Providers.WholeMicro.Widths

set_option autoImplicit false

/-!
# Scale asymptotics of the microscopic regime (`eq:Rmicroparam`, L3211–L3236, L3270–L3275)

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper with a distinct name).

`micro_small`: for `D/((D+1)u − s) < z < η < 1/u`, `α = z/η`, uniformly over retained
`r = 2^{-j} ≤ N^{-η}`, the three quantities
`r/ℓ`, `m_ℓ^{2s+4}/(N ℓ^s)` and `J m_ℓ ℓ` tend to zero as `N → ∞` (the last one is the
confinement cost `C_T m_ℓ ℓ (1 + log N)` of L3274–L3275, using `z(1+u) > 1`).
-/

open Real

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.WholeRmeso

lemma exists_rpow_neg_le {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (-q) ≤ ε := by
  have h := (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h).2 ε hε)
  exact ⟨N₀, fun N hN => (hN₀ N hN).le⟩

theorem micro_small {d : ℕ} {s z η : ℝ} (hd : 2 ≤ d) (hs1 : (d : ℝ) - 2 < s) (hsd : s < d)
    (hz : (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < z) (hzη : z < η)
    (hη : η < 1 / wholeU d s) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ j : ℕ, Retained s N j →
      side j ≤ (N : ℝ) ^ (-η) →
      side j / ell (z / η) j ≤ ε ∧
      mEll N (wholeU d s) (ell (z / η) j) ^ (2 * s + 4) / (N * ell (z / η) j ^ s) ≤ ε ∧
      JJ j * (mEll N (wholeU d s) (ell (z / η) j) * ell (z / η) j) ≤ ε := by
  intro ε hε
  set u := wholeU d s with hu
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hsu : s < u := by rw [hu, wholeU]; linarith
  have hud : u - s < 2 * s + 3 := by rw [hu, wholeU]; linarith
  have hden : 0 < (2 * s + 4) * u - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hden) hz
  have hη0 : 0 < η := hz0.trans hzη
  have hzu : 1 < z * (1 + u) := by
    have h1 : 2 * s + 3 < z * ((2 * s + 4) * u - s) := (div_lt_iff₀ hden).1 hz
    have h2 : (2 * s + 4) * u - s ≤ (2 * s + 3) * (1 + u) := by nlinarith
    nlinarith
  obtain ⟨⟨he1, he2⟩, Cmp, hCmp, hmp⟩ := microParam d s hd hs1 hsd z η hz hzη hη
  set q₄ := min z (z * (1 + u) - 1) / 2 with hq₄def
  have hq₄ : 0 < q₄ := by rw [hq₄def]; exact half_pos (lt_min hz0 (by linarith))
  have hq₄z : q₄ ≤ z / 2 := by rw [hq₄def]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hq₄u : q₄ ≤ (z * (1 + u) - 1) / 2 := by
    rw [hq₄def]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CJ := 1 + 1 / (q₄ * s * Real.log 2) with hCJ
  have hCJ0 : 0 < CJ := by positivity
  set K4 := CJ * (2 + 2 ^ (u + 1)) with hK4
  have hK40 : 0 < K4 := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_rpow_neg_le (show 0 < η - z by linarith) hε
  obtain ⟨N₂, hN₂⟩ := exists_rpow_neg_le (show 0 < -(z / η - 1) by linarith)
    (show 0 < ε / (2 * Cmp + 1) by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_rpow_neg_le (show 0 < -((2 * s + 3) - z * ((2 * s + 4) * u - s))
    by linarith) (show 0 < ε / (2 * Cmp + 1) by positivity)
  obtain ⟨N₄, hN₄⟩ := exists_rpow_neg_le hq₄ (show 0 < ε / K4 by positivity)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN hN1 j hret hrj => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hr, hQ⟩ := hmp N j hN1 hret hrj
  refine ⟨hr.trans (hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))),
    hQ.trans ?_, ?_⟩
  · have a2 := hN₂ N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
    have a3 := hN₃ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
    rw [neg_neg] at a2 a3
    have : Cmp * ((N : ℝ) ^ (z / η - 1) +
        (N : ℝ) ^ ((2 * s + 3) - z * ((2 * s + 4) * u - s))) ≤
        Cmp * (2 * (ε / (2 * Cmp + 1))) := by
      apply mul_le_mul_of_nonneg_left _ hCmp; linarith
    refine this.trans ?_
    rw [← mul_assoc, mul_comm Cmp 2, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · -- the confinement cost
    have a4 := hN₄ N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    set ℓ := ell (z / η) j with hℓ
    have hℓ0 : 0 < ℓ := ell_pos _ _
    have hα0 : 0 ≤ z / η := (div_pos hz0 hη0).le
    have hJ : JJ j ≤ CJ * (N : ℝ) ^ q₄ := by
      have hj := level_le_of_retained hN1 hs hret
      have hlog := Real.log_le_rpow_div (Nat.cast_nonneg N) hq₄ (x := (N : ℝ))
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ q₄ := Real.one_le_rpow hN1' hq₄.le
      have h2 : (j : ℝ) ≤ (N : ℝ) ^ q₄ / q₄ / (s * Real.log 2) :=
        hj.trans (div_le_div_of_nonneg_right hlog (by positivity))
      have e : (N : ℝ) ^ q₄ / q₄ / (s * Real.log 2) = 1 / (q₄ * s * Real.log 2) * (N : ℝ) ^ q₄ := by
        field_simp
      have e2 : CJ * (N : ℝ) ^ q₄ = (N : ℝ) ^ q₄ + 1 / (q₄ * s * Real.log 2) * (N : ℝ) ^ q₄ := by
        rw [hCJ]; ring
      rw [JJ, e2]
      rw [e] at h2
      linarith
    have hℓb : ℓ ≤ 2 * (N : ℝ) ^ (-z) := by
      have h1 := (ell_bounds hα0 j).2
      have h2 : side j ^ (z / η) ≤ ((N : ℝ) ^ (-η)) ^ (z / η) :=
        Real.rpow_le_rpow (side_pos j).le hrj hα0
      have h3 : ((N : ℝ) ^ (-η)) ^ (z / η) = (N : ℝ) ^ (-z) := by
        rw [← Real.rpow_mul hN0.le]; congr 1; field_simp
      rw [h3] at h2
      calc ℓ ≤ 2 * side j ^ (z / η) := h1
        _ ≤ 2 * (N : ℝ) ^ (-z) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hℓu : ℓ ^ (u + 1) ≤ 2 ^ (u + 1) * (N : ℝ) ^ (-(z * (u + 1))) := by
      have hu0 : 0 ≤ u + 1 := by linarith
      calc ℓ ^ (u + 1) ≤ (2 * (N : ℝ) ^ (-z)) ^ (u + 1) := Real.rpow_le_rpow hℓ0.le hℓb hu0
        _ = 2 ^ (u + 1) * (N : ℝ) ^ (-(z * (u + 1))) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
          ring_nf
    have hm : mEll N u ℓ * ℓ ≤ 2 * (N : ℝ) ^ (-z) + 2 ^ (u + 1) * (N : ℝ) ^ (1 - z * (u + 1)) := by
      have e : mEll N u ℓ * ℓ = ℓ + N * ℓ ^ (u + 1) := by
        rw [mEll, Real.rpow_add_one hℓ0.ne']; ring
      have e2 : (N : ℝ) ^ (1 - z * (u + 1)) = N * (N : ℝ) ^ (-(z * (u + 1))) := by
        rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
      rw [e, e2]
      have := mul_le_mul_of_nonneg_left hℓu hN0.le
      nlinarith
    have hfin : (N : ℝ) ^ q₄ * (2 * (N : ℝ) ^ (-z) + 2 ^ (u + 1) * (N : ℝ) ^ (1 - z * (u + 1))) ≤
        (2 + 2 ^ (u + 1)) * (N : ℝ) ^ (-q₄) := by
      have b1 : (N : ℝ) ^ q₄ * (N : ℝ) ^ (-z) ≤ (N : ℝ) ^ (-q₄) := by
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
      have b2 : (N : ℝ) ^ q₄ * (N : ℝ) ^ (1 - z * (u + 1)) ≤ (N : ℝ) ^ (-q₄) := by
        rw [← Real.rpow_add hN0]
        have : z * (u + 1) = z * (1 + u) := by ring
        exact Real.rpow_le_rpow_of_exponent_le hN1' (by rw [this]; linarith)
      have h2u : (0 : ℝ) ≤ 2 ^ (u + 1) := by positivity
      have c2 := mul_le_mul_of_nonneg_left b2 h2u
      have e1 : (N : ℝ) ^ q₄ * (2 * (N : ℝ) ^ (-z) + 2 ^ (u + 1) * (N : ℝ) ^ (1 - z * (u + 1))) =
          2 * ((N : ℝ) ^ q₄ * (N : ℝ) ^ (-z)) +
            2 ^ (u + 1) * ((N : ℝ) ^ q₄ * (N : ℝ) ^ (1 - z * (u + 1))) := by ring
      have e2 : (2 + 2 ^ (u + 1)) * (N : ℝ) ^ (-q₄) =
          2 * (N : ℝ) ^ (-q₄) + 2 ^ (u + 1) * (N : ℝ) ^ (-q₄) := by ring
      rw [e1, e2]
      linarith
    calc JJ j * (mEll N u ℓ * ℓ)
        ≤ CJ * (N : ℝ) ^ q₄ * (2 * (N : ℝ) ^ (-z) + 2 ^ (u + 1) * (N : ℝ) ^ (1 - z * (u + 1))) := by
          refine mul_le_mul hJ hm (mul_nonneg (by rw [mEll]; positivity) hℓ0.le) (by positivity)
      _ ≤ CJ * ((2 + 2 ^ (u + 1)) * (N : ℝ) ^ (-q₄)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfin hCJ0.le
      _ = K4 * (N : ℝ) ^ (-q₄) := by rw [hK4]; ring
      _ ≤ K4 * (ε / K4) := mul_le_mul_of_nonneg_left a4 hK40.le
      _ = ε := by field_simp

end RieszPoincare.Providers.WholeMicroLevel
