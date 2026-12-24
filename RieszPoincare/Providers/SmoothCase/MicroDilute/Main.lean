module

public import RieszPoincare.Providers.SmoothCase.MicroDilute.Core
public import RieszPoincare.Providers.SmoothCase.DensityBounds
public import RieszPoincare.Providers.SmoothCase.MicroLevel.ViolMain

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#apply-dilute` (source L1478–L1495) and the closure of `eq:microsum`

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `applyDilute : ApplyDiluteStmt` — `eq:microsum#apply-dilute` with `#permitted-conditioning`.
  Constants: `C = e^{D₀} C_dil`, `D₀ = 2B C_k C₁² + 2B C₁ C_F + 12 L d C₁` (`B ↦ max B 0`), where
  `C_dil` is the constant of `lem:dilute` (`Micro.dilute_mult`, via `dilute_euclid`), `C_k` bounds
  `g - c_{d,s}|·|^{-s}` on short differences, and `C_F` is the constant of `exteriorField`.
  `N₀ = max N₁ N₂` with `N₁` from `exteriorField` and `N₂` from `scale_small` at
  `ε₀ = min (1/8) (1/(1 + B C₁^{2s+4} 3^{-s}))`, which forces `Γ ≤ ε₀`, hence `ℓ ≤ 1/8`
  (so `J_w` embeds in a chart), `γ n^{2s+3} ≤ 1` and log-oscillation `≤ D₀`.
* `microsum : MicrosumStmt` — via `MicroLevel.microsum_of_dilute`.
-/

open MeasureTheory Finset
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly RieszPoincare.Providers.PeriodicBulk.Assembly3
  RieszPoincare.Providers.PeriodicBulk.Assembly5 RieszPoincare.Providers.BulkCube
  RieszPoincare.Providers.SmoothCase.MicroLevel

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

/-- **`eq:microsum#apply-dilute`** (L1478–L1495). -/
theorem applyDilute : ApplyDiluteStmt := by
  intro d hd s a B L κ α K M hs hsd ha hL hK z η hz hzη hη c₀ C₁ C_U hc₀ hC₁ hCU
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hsu : s < ((d : ℝ) + s) / 2 := by linarith
  have hc := localCoeff_pos d s a hs0 hsd ha
  obtain ⟨Cd, hCd0, hCd⟩ := diluteBody_exists (by omega : 0 < d) hs0 hsd hc
  obtain ⟨Ck, hCk0, hCk⟩ := kernel_sub_local_bounded d s a hs0 hsd (δ := 1 / 2) (by norm_num)
  obtain ⟨CF, hCF0, N₁, hCF⟩ :=
    exteriorField d hd s a K M hs hsd ha hK z η hz hzη hη c₀ C₁ C_U hc₀ hC₁ hCU
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set D₀ : ℝ := 2 * B' * Ck * C₁ ^ 2 + 2 * B' * C₁ * CF + 12 * L * d * C₁ with hD₀
  set K' : ℝ := B' * C₁ ^ (2 * s + 3 + 1) * 3 ^ (-s) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set ε₀ : ℝ := min (1 / 8) (1 / (1 + K')) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨N₂, hN₂⟩ := scale_small hs0 hsu hz hzη hε₀0
  refine ⟨Real.exp D₀ * Cd, by positivity, max N₁ N₂, ?_⟩
  intro N hN hN2 β hβ hβB b b₁ b₂ b₃ c₀' href j hjh hjη x w hw S hS X hmob hperm
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hbm, -⟩ := smoothRef_bounds hL href
  obtain ⟨-, hbsum, -, -, -, hL₁, hL₂, hL₃, -⟩ := href
  -- the scale
  have hjlo : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹ := by
    have h1 := (SmoothCase.hLevel_spec hs0 hN1).1
    rw [neg_div] at h1
    refine h1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjh))
  have hΓ := hN₂ N ((le_max_right _ _).trans hN) hN1 j hjlo hjη
  set ℓ := ell (z / η) j with hℓ
  have hℓ0 : 0 < ℓ := by rw [hℓ, ell]; positivity
  have hℓ1 : ℓ ≤ 1 := by
    rw [hℓ, ell]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set D := Dpop N (((d : ℝ) + s) / 2) ℓ with hD
  have hDdef : D = 1 + N * ℓ ^ (((d : ℝ) + s) / 2) := rfl
  have hD1 : 1 ≤ D := by
    rw [hDdef]; linarith [show 0 ≤ (N : ℝ) * ℓ ^ (((d : ℝ) + s) / 2) by positivity]
  set Γ : ℝ := D ^ (2 * s + 3 + 1) / (N * ℓ ^ s) with hΓdef
  obtain ⟨g1, g2, g3⟩ := gamma_consequences (u := ((d : ℝ) + s) / 2) hs0 (by linarith)
    (by exact_mod_cast hN1 : (1 : ℝ) ≤ N) hℓ0 hℓ1 hDdef
  have hΓ8 : Γ ≤ 1 / 8 := hΓ.trans (min_le_left _ _)
  have hΓ1 : Γ ≤ 1 := by linarith
  have hℓ8 : ℓ ≤ 1 / 8 := by nlinarith
  obtain ⟨hw1, hw2⟩ := hw
  have hρ0 : 0 < w / 2 := by linarith
  have hρ1 : 2 * (w / 2) < 1 := by linarith
  have hρh : 2 * (w / 2) ≤ 1 / 2 := by linarith
  -- the mobile count
  have hn : (S.card : ℝ) ≤ C₁ * D := by rw [← hmob]; exact hperm.1
  have hn0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  -- the dilute condition
  have hsmall : (1 + K') * Γ ≤ 1 := by
    have h : Γ ≤ 1 / (1 + K') := hΓ.trans (min_le_right _ _)
    calc (1 + K') * Γ ≤ (1 + K') * (1 / (1 + K')) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by field_simp
  have hcond := dilute_cond hs0 hc hβ hβB' hn0 hn hC₁ (by linarith) hNpos hℓ0 hw1 hΓdef hsmall
  rw [show w = 2 * (w / 2) by ring] at hcond
  -- the exterior field on `J_w`
  set X1 : ℝ := (D ^ (s + 1) + D) / (N * ℓ ^ s) with hX1
  have hX10 : 0 ≤ X1 := by positivity
  have hcross : ∀ v v' : UnitAddTorus (Fin d),
      ‖v - cen (tileLevel (z / η) j) (fun a => (x a : ℕ))‖ ≤ w / 2 →
      ‖v' - cen (tileLevel (z / η) j) (fun a => (x a : ℕ))‖ ≤ w / 2 →
      (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (RieszKernel d s a 0 (v - X k) - RieszKernel d s a 0 (v' - X k)) ≤
        CF * X1 := by
    intro v v' hv hv'
    have hSc : Sᶜ = univ.filter (fun k =>
        w / 2 < ‖X k - cen (tileLevel (z / η) j) (fun a => (x a : ℕ))‖) := by
      rw [← hmob, mobileSet, Finset.compl_filter]
      exact Finset.filter_congr fun k _ => not_le
    rw [hSc, hX1, ← mul_div_assoc]
    exact hCF N ((le_max_left _ _).trans hN) hN2 j hjh hjη x w ⟨hw1, hw2⟩ X hperm v v' hv hv'
  -- the multiplier's oscillation
  have hosc : ∀ y ∈ boxConfig (n := S.card)
        (fun a => cRep (cen (tileLevel (z / η) j) (fun a => (x a : ℕ))) a - w / 2)
        (fun _ => 2 * (w / 2)),
      ∀ y' ∈ boxConfig (n := S.card)
        (fun a => cRep (cen (tileLevel (z / η) j) (fun a => (x a : ℕ))) a - w / 2)
        (fun _ => 2 * (w / 2)),
      blockMult s a β (fun x => Real.exp (b x)) S X y ≤
        Real.exp D₀ * blockMult s a β (fun x => Real.exp (b x)) S X y' := by
    intro y hy y' hy'
    have h := blockMult_osc (N := N) (by exact_mod_cast hNpos) hβ hL hbsum hL₁ hL₂ hL₃ hCk hCk0
      S X _ hρ0 hρh hcross hy hy'
    have hE := osc_exponent_le hβ hβB' hn0 hn hNpos hCk0 hCF0 hL (Nat.cast_nonneg d)
      (by linarith) hw2 hX10 hC₁ (by linarith) g1 g2 g3 hΓ1
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (blockMult_exp_pos b S X y').le)
    rw [hD₀]; exact hE
  have core := apply_dilute_core hd hs0 hsd ha hCd hβ hbm S hS X
    (cen (tileLevel (z / η) j) (fun a => (x a : ℕ))) hρ0 hρ1 hcond hosc
  rw [show 2 * (w / 2) = w by ring] at core
  exact core

/-- **`eq:microsum`** (L1415–L1545), closed through `microsum_of_dilute`. -/
theorem microsum : MicrosumStmt :=
  microsum_of_dilute applyDilute

end RieszPoincare.Providers.SmoothCase.MicroDilute
