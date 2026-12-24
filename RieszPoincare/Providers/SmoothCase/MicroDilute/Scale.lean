module

public import RieszPoincare.Providers.SmoothCase.MicroDilute.Osc
public import RieszPoincare.Providers.SmoothCase.Micro.Steps

@[expose] public section

set_option autoImplicit false

/-!
# Scale choice for `eq:microsum#apply-dilute` (source L1418–L1441, L1478–L1490)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `scale_small`: `Γ = D^{A+1}/(N ℓ^s) ≤ ε₀` (`A = 2s+3`) uniformly over retained microscopic
  levels for all large `N` (`Micro.scale_choice_le` and negativity of both exponents).
* `gamma_consequences`: `D²/N ≤ Γ`, `(D^{s+1}+D) D/(Nℓ^s) ≤ 2Γ`, `Dℓ ≤ Γ`
  (source: "In fact `ℓ ≤ ℓ^{u-s} ≤ D/(Nℓ^s)` and `s + 2 < A + 1`").
* `osc_exponent_le`: the multiplier's log-oscillation is `≤ (2BC_kC₁² + 2BC₁C_F + 12LdC₁)Γ`.
* `dilute_cond`: `γ n^{2s+3} ≤ 1` for the rescaled coupling (`γ n^{A} ≤ CΓ`, L1488).
-/

open Filter Topology
open RieszPoincare.Providers.SmoothCase.MicroLevel

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

theorem scale_small {s u z η ε₀ : ℝ} (hs : 0 < s) (hsu : s < u)
    (hz : (2 * s + 3) / ((2 * s + 3 + 1) * u - s) < z) (hzη : z < η) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ j : ℕ, (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹ →
      ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) →
      (1 + N * ell (z / η) j ^ u) ^ (2 * s + 3 + 1) / (N * ell (z / η) j ^ s) ≤ ε₀ := by
  obtain ⟨he1, he2⟩ := Micro.scale_choice_exponents_neg hs hsu hz hzη
  have hden : 0 < (2 * s + 3 + 1) * u - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hden) hz
  have hη0 : 0 < η := hz0.trans hzη
  have hα0 : 0 < z / η := div_pos hz0 hη0
  set A : ℝ := 2 * s + 3 with hA
  set α : ℝ := z / η with hα
  set e₂ : ℝ := A - α * η * ((A + 1) * u - s) with he₂
  set K : ℝ := (2 : ℝ) ^ ((A + 1) * u - s) with hK
  have t1 : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)
  have t2 : Tendsto (fun x : ℝ => x ^ e₂) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -e₂)
  have ht : Tendsto (fun N : ℕ => (2 : ℝ) ^ (A + 1) * ((N : ℝ) ^ (α - 1) + K * (N : ℝ) ^ e₂))
      atTop (𝓝 0) := by
    have := ((t1.comp tendsto_natCast_atTop_atTop).add
      ((t2.comp tendsto_natCast_atTop_atTop).const_mul K)).const_mul ((2 : ℝ) ^ (A + 1))
    simpa using this
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε₀))
  refine ⟨N₀, fun N hN hN1 j hlo hhi => ?_⟩
  obtain ⟨hl1, hl2⟩ := ell_bounds hα0.le j
  have h := Micro.scale_choice_le hN1 hs hsu (A := A) (by positivity) hα0 hη0 hlo hhi hl1 hl2
  exact h.trans (hN₀ N hN).le

theorem gamma_consequences {s u N ℓ D : ℝ} (hs : 0 < s) (hu : u ≤ s + 1) (hN : 1 ≤ N)
    (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hD : D = 1 + N * ℓ ^ u) :
    D ^ 2 / N ≤ D ^ (2 * s + 3 + 1) / (N * ℓ ^ s) ∧
      (D ^ (s + 1) + D) / (N * ℓ ^ s) * D ≤ 2 * (D ^ (2 * s + 3 + 1) / (N * ℓ ^ s)) ∧
      D * ℓ ≤ D ^ (2 * s + 3 + 1) / (N * ℓ ^ s) := by
  have hN0 : 0 < N := by linarith
  have hD1 : 1 ≤ D := by rw [hD]; linarith [show 0 ≤ N * ℓ ^ u by positivity]
  have hD0 : 0 < D := by linarith
  have hls : 0 < ℓ ^ s := by positivity
  have hls1 : ℓ ^ s ≤ 1 := Real.rpow_le_one hℓ0.le hℓ1 hs.le
  have hp : ∀ q : ℝ, q ≤ 2 * s + 3 + 1 → D ^ q ≤ D ^ (2 * s + 3 + 1) := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le hD1 hq
  have hD2 : D ^ 2 = D ^ (2 : ℝ) := by rw [Real.rpow_two]
  have hG : D ^ (2 * s + 3 + 1) / N ≤ D ^ (2 * s + 3 + 1) / (N * ℓ ^ s) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc N * ℓ ^ s ≤ N * 1 := mul_le_mul_of_nonneg_left hls1 hN0.le
      _ = N := mul_one N
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ hG
    rw [hD2]
    exact div_le_div_of_nonneg_right (hp 2 (by linarith)) hN0.le
  · have e : (D ^ (s + 1) + D) / (N * ℓ ^ s) * D = (D ^ (s + 1 + 1) + D ^ (2 : ℝ)) / (N * ℓ ^ s) := by
      rw [Real.rpow_add_one hD0.ne' (s + 1), Real.rpow_two]; ring
    rw [e]
    calc (D ^ (s + 1 + 1) + D ^ (2 : ℝ)) / (N * ℓ ^ s)
        ≤ (D ^ (2 * s + 3 + 1) + D ^ (2 * s + 3 + 1)) / (N * ℓ ^ s) :=
          div_le_div_of_nonneg_right (add_le_add (hp _ (by linarith)) (hp 2 (by linarith)))
            (by positivity)
      _ = _ := by ring
  · -- `N ℓ^{s+1} ≤ N ℓ^u ≤ D`
    have h1 : ℓ ^ (s + 1) ≤ ℓ ^ u := Real.rpow_le_rpow_of_exponent_ge hℓ0 hℓ1 hu
    have h2 : N * ℓ ^ (s + 1) ≤ D := by
      rw [hD]; nlinarith [mul_le_mul_of_nonneg_left h1 hN0.le]
    have h3 : ℓ ≤ D / (N * ℓ ^ s) := by
      rw [le_div_iff₀ (by positivity)]
      calc ℓ * (N * ℓ ^ s) = N * ℓ ^ (s + 1) := by rw [Real.rpow_add_one hℓ0.ne']; ring
        _ ≤ D := h2
    calc D * ℓ ≤ D * (D / (N * ℓ ^ s)) := mul_le_mul_of_nonneg_left h3 hD0.le
      _ = D ^ (2 : ℝ) / (N * ℓ ^ s) := by rw [Real.rpow_two]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (hp 2 (by linarith)) (by positivity)

theorem osc_exponent_le {β B' n C₁ D N Ck CF X1 L dd w ℓ Γ : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B')
    (hn0 : 0 ≤ n) (hn : n ≤ C₁ * D) (hN : 0 < N) (hCk : 0 ≤ Ck) (hCF : 0 ≤ CF) (hL : 0 ≤ L)
    (hdd : 0 ≤ dd) (hw0 : 0 ≤ w) (hw : w ≤ 4 * ℓ) (hX1 : 0 ≤ X1) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D)
    (h1 : D ^ 2 / N ≤ Γ) (h2 : X1 * D ≤ 2 * Γ) (h3 : D * ℓ ≤ Γ) (hΓ : Γ ≤ 1) :
    2 * β * N⁻¹ * n ^ 2 * Ck + β * n * (CF * X1) + n * (3 * L * (dd * (2 * (w / 2)))) ≤
      2 * B' * Ck * C₁ ^ 2 + 2 * B' * C₁ * CF + 12 * L * dd * C₁ := by
  have hB' : 0 ≤ B' := hβ.trans hβB
  have hn2 : n ^ 2 ≤ (C₁ * D) ^ 2 := pow_le_pow_left₀ hn0 hn 2
  have t1 : 2 * β * N⁻¹ * n ^ 2 * Ck ≤ 2 * B' * Ck * C₁ ^ 2 := by
    calc 2 * β * N⁻¹ * n ^ 2 * Ck ≤ 2 * B' * N⁻¹ * (C₁ * D) ^ 2 * Ck := by gcongr
      _ = 2 * B' * Ck * C₁ ^ 2 * (D ^ 2 / N) := by ring
      _ ≤ 2 * B' * Ck * C₁ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (h1.trans hΓ) (by positivity)
      _ = _ := mul_one _
  have t2 : β * n * (CF * X1) ≤ 2 * B' * C₁ * CF := by
    calc β * n * (CF * X1) ≤ B' * (C₁ * D) * (CF * X1) := by gcongr
      _ = B' * C₁ * CF * (X1 * D) := by ring
      _ ≤ B' * C₁ * CF * (2 * 1) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)
      _ = _ := by ring
  have t3 : n * (3 * L * (dd * (2 * (w / 2)))) ≤ 12 * L * dd * C₁ := by
    calc n * (3 * L * (dd * (2 * (w / 2)))) ≤ (C₁ * D) * (3 * L * (dd * (4 * ℓ))) := by
          have e : 2 * (w / 2) = w := by ring
          rw [e]; gcongr
      _ = 12 * L * dd * C₁ * (D * ℓ) := by ring
      _ ≤ 12 * L * dd * C₁ * 1 := mul_le_mul_of_nonneg_left (h3.trans hΓ) (by positivity)
      _ = _ := mul_one _
  linarith

theorem dilute_cond {β B' n C₁ D N ℓ w s c Γ : ℝ} (hs : 0 < s) (hc : 0 < c) (hβ : 0 ≤ β)
    (hβB : β ≤ B') (hn0 : 0 ≤ n) (hn : n ≤ C₁ * D) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hN : 0 < N)
    (hℓ : 0 < ℓ) (hw : 3 * ℓ ≤ w) (hΓ : Γ = D ^ (2 * s + 3 + 1) / (N * ℓ ^ s))
    (hsmall : (1 + B' * C₁ ^ (2 * s + 3 + 1) * 3 ^ (-s)) * Γ ≤ 1) :
    β * N⁻¹ * c * w ^ (-s) * n ^ (2 * s + 3 + 1) ≤ c := by
  have hB' : 0 ≤ B' := hβ.trans hβB
  set p : ℝ := 2 * s + 3 + 1 with hp
  have hp0 : 0 ≤ p := by linarith
  have hw0 : 0 < w := by linarith
  have hnp : n ^ p ≤ C₁ ^ p * D ^ p := by
    rw [← Real.mul_rpow hC₁ hD]; exact Real.rpow_le_rpow hn0 hn hp0
  have hws : w ^ (-s) ≤ 3 ^ (-s) * ℓ ^ (-s) := by
    rw [← Real.mul_rpow (by norm_num) hℓ.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hw (by linarith)
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
  have key : β * N⁻¹ * w ^ (-s) * n ^ p ≤ B' * C₁ ^ p * 3 ^ (-s) * Γ := by
    calc β * N⁻¹ * w ^ (-s) * n ^ p ≤ B' * N⁻¹ * (3 ^ (-s) * ℓ ^ (-s)) * (C₁ ^ p * D ^ p) := by
          gcongr
      _ = B' * C₁ ^ p * 3 ^ (-s) * Γ := by
          rw [hΓ, Real.rpow_neg hℓ.le]; field_simp
  have h1 : β * N⁻¹ * w ^ (-s) * n ^ p ≤ 1 := by
    refine key.trans ?_
    have : B' * C₁ ^ p * 3 ^ (-s) * Γ ≤ (1 + B' * C₁ ^ p * 3 ^ (-s)) * Γ := by nlinarith
    exact this.trans hsmall
  calc β * N⁻¹ * c * w ^ (-s) * n ^ p = c * (β * N⁻¹ * w ^ (-s) * n ^ p) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc.le
    _ = c := mul_one c

end RieszPoincare.Providers.SmoothCase.MicroDilute
