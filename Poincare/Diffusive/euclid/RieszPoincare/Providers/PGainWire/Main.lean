import RieszPoincare.Providers.BPDrift.GainDriftHess
import RieszPoincare.Providers.BgIbp.Interfaces

set_option autoImplicit false

/-!
# `BgIbp.PDriftGainStep` from C1 under an upper Hessian bound

`eq:Rdrift` for `V₀ ∈ RlocalWell` with half the close-pair gain reserved (source L3622–L3623),
derived from `BPDrift.gainDriftHessStep` with `cc = 1 + ‖c‖` (`WholeRmesoDrift.bracket_le`),
gain constant `c₁/2`, `r₀ = 1`, `ξ = (max(s+2−d, 0) + min(2, 1+α))/2`, `m = ⌈2/ξ⌉₊ + 1`.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.PGainWire

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.BgIbp

/-- **`PDriftGainStep`** (V₀-part of `eq:Rmeso` for `V = V₀ − b`, half the gain reserved). -/
theorem pDriftGain : PDriftGainStep := by
  intro n s b B Lam α hn hs1 hs2 hb hLam hα0 hα1 hsα η hη hηu
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ D := by simp only [D]; exact_mod_cast (by omega : 2 ≤ n + 1)
    linarith
  set ξ : ℝ := (max (s + 2 - D) 0 + min 2 (1 + α)) / 2 with hξdef
  have hlo : max (s + 2 - D) 0 < min 2 (1 + α) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, by norm_num, by linarith⟩
  have hξl : s + 2 - D < ξ := by have := le_max_left (s + 2 - D) 0; linarith
  have hξ0 : 0 < ξ := by have := le_max_right (s + 2 - D) 0; linarith
  have hξ2 : ξ < 2 := by have := min_le_left 2 (1 + α); linarith
  have hξα : ξ < 1 + α := by have := min_le_right 2 (1 + α); linarith
  set mexp : ℕ := ⌈2 / ξ⌉₊ + 1 with hmdef
  have hm : 2 < (mexp : ℝ) * ξ := by
    have h1 : 2 / ξ ≤ (⌈2 / ξ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 / ξ) * ξ = 2 := div_mul_cancel₀ _ hξ0.ne'
    simp only [hmdef]; push_cast
    nlinarith
  obtain ⟨δ, c₀, c₁, hδ0, -, hc₀, hc₀1, hc₁, hG⟩ :=
    RieszPoincare.Providers.BPDrift.gainDriftHessStep n s b B Lam hn hs1 hs2 hb hLam.le
      ξ hξl hξ2 mexp
  refine ⟨ξ, mexp, δ, c₀, c₁ / 2, hξl, hξ2, hξα, hm, hδ0, hc₀, hc₀1, by positivity, ?_⟩
  intro CW hCW
  obtain ⟨b₀, hb₀, C, hC, hG'⟩ := hG CW hCW
  refine ⟨b₀, hb₀, 1, one_pos, C, hC, ?_⟩
  intro N hN β hβ0 hβB V hV j _ _ c W hW X hX
  have hgrad : ∀ x, ‖gradient V x‖ ≤ Lam * ((1 + ‖c‖) + RX j c x) := fun x =>
    (hV.2.2 x).trans (mul_le_mul_of_nonneg_left (bracket_le c x j) hLam.le)
  have h := hG' N hN β hβ0 hβB j c W hW (1 + ‖c‖) (by linarith [norm_nonneg c]) V
    (hV.1.of_le (by norm_cast)) hgrad hV.2.1 X hX
  have e : c₁ / 2 * (b * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X =
      s * b * β / N / s * (b₀ * side j ^ (2 - ξ) * (c₁ / 2) *
        RieszPoincare.Providers.BPDrift.closePairGain n s ξ c₀ (lamJ mexp j) j c X) := by
    have hr : RieszPoincare.Providers.BPDrift.closePairGain n s ξ c₀ (lamJ mexp j) j c X =
        pairGain n s ξ c₀ mexp j c X := rfl
    rw [hr]; field_simp
  rw [e]; exact h

end RieszPoincare.Providers.PGainWire
