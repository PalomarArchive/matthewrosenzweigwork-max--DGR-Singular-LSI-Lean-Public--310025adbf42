module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Core

@[expose] public section

set_option autoImplicit false

/-!
# `backgroundIBPStep : BackgroundIBPStep`

Graph nodes: `eq:middle#close-background-source`, `#band-far-background-source`,
`#background-test-derivative-terms` (the `b₂, b₃` part of `eq:full-background-ibp`,
source L1156–L1226). See `MPBgIbp/Main.lean` for the route.
-/

open MeasureTheory Finset Real
open scoped ContDiff NNReal

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

/-- **`BackgroundIBPStep`** (`eq:full-background-ibp`, L1156–L1226). -/
theorem backgroundIBPStep : BackgroundIBPStep := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm a₀ ha₀ c₁ hc₁ cg hcg
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < 2 + s - t := xi_pos_of_admT hs ht
  obtain ⟨htu, htd, ht3⟩ := ht
  have hst : s < t := by linarith
  have hu0 : (0 : ℝ) ≤ ((d : ℝ) + s) / 2 := by linarith
  have hmexp : mexp ≠ 0 := by
    rintro rfl; norm_num at hm
  -- constants
  obtain ⟨C₁, hC₁0, hC₁⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  obtain ⟨C₂, hC₂0, hC₂⟩ := b2_pair_source hd hs0 hsd ha κ L hL
  obtain ⟨C₃, hC₃0, hC₃⟩ := b3_close hd hs0 hsd ha α L hL
  obtain ⟨Ct, hCt0, hCt⟩ := aJ_bounds hd1 hξ0
  obtain ⟨Csh, hCsh0, hsh0⟩ := weightedShellSum d hd1 (((d : ℝ) + s) / 2) 0 hu0 le_rfl
    (by linarith)
  have hsh : ∀ (N j : ℕ) (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d (((d : ℝ) + s) / 2) j X * mr N (((d : ℝ) + s) / 2) j := by
    intro N j c X
    have := hsh0 N j c X
    simpa only [Real.rpow_zero, mul_one] using this
  obtain ⟨CSc, hCSc0, hshell⟩ := far_shell (d := d) hu0 (p := s + 1) (by linarith)
  have hCA0 : 0 ≤ a₀ * Ct := by positivity
  have hKc0 : 0 ≤ a₀ * Ct * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L) := by
    have := Cchi_nonneg d; positivity
  refine ⟨min ((2 : ℝ) ^ ⌈c₁⌉₊)⁻¹ (cg / (a₀ * Ct * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L) + 1)),
    lt_min (by positivity) (div_pos hcg (by linarith)),
    CPhi d s L C₁ (a₀ * Ct) Csh CSc c₁ + 4 * (a₀ * Ct * L) *
      (√Csh + 3 / 2 * MidTestCost.K1 d (((d : ℝ) + s) / 2)),
    by have := MidTestCost.K1_nonneg d (((d : ℝ) + s) / 2)
       have : 0 ≤ CPhi d s L C₁ (a₀ * Ct) Csh CSc c₁ := by unfold CPhi; positivity
       positivity, ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f j hR
  obtain ⟨hN2, hβ0, hβB, href, hf, hf1, -, -, hrr⟩ := hR
  have hN1 : 1 ≤ N := by omega
  have hB0 : 0 ≤ B := hβ0.trans hβB
  -- scale facts
  have hr0 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hr1 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hrq : ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ j = 1 := by field_simp
  have hrn : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ ⌈c₁⌉₊)⁻¹ := hrr.trans (min_le_left _ _)
  have hrc : ((2 : ℝ) ^ j)⁻¹ ≤ cg / (a₀ * Ct * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L) + 1) :=
    hrr.trans (min_le_right _ _)
  have hjn : ⌈c₁⌉₊ ≤ j := by
    have h1 : (2 : ℝ) ^ ⌈c₁⌉₊ ≤ 2 ^ j := (inv_le_inv₀ (by positivity) (by positivity)).1 hrn
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hKn1 : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ mexp := one_le_pow₀ (by linarith)
  have hc₁Kn : c₁ ≤ (1 + (j : ℝ)) ^ mexp :=
    calc c₁ ≤ (⌈c₁⌉₊ : ℝ) := Nat.le_ceil c₁
      _ ≤ j := by exact_mod_cast hjn
      _ ≤ 1 + j := by linarith
      _ ≤ (1 + (j : ℝ)) ^ mexp := le_self_pow₀ (by linarith) hmexp
  have hεr : c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp ≤ ((2 : ℝ) ^ j)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hc₁Kn hr0.le |>.trans_eq' (by ring)
  have hε0 : 0 < c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp := by positivity
  have hKr : ((2 : ℝ) ^ j)⁻¹ * (a₀ * Ct * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L)) ≤ cg := by
    set Kc := a₀ * Ct * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L)
    calc ((2 : ℝ) ^ j)⁻¹ * Kc ≤ ((2 : ℝ) ^ j)⁻¹ * (Kc + 1) := by nlinarith
      _ ≤ cg / (Kc + 1) * (Kc + 1) := mul_le_mul_of_nonneg_right hrc (by linarith)
      _ = cg := by field_simp
  -- the reference
  have hb := contDiff_b_of_smoothRef href
  obtain ⟨-, hbsum, -, hs2, hs3, hl1, hl2, hl3, -, hD2, h3alt⟩ := href
  have hLnn : ((L.toNNReal : ℝ)) = L := Real.coe_toNNReal _ hL
  have hfun : b ∘ torusProj d = fun z => (b₁ ∘ torusProj d) z + (b₂ ∘ torusProj d) z +
      (b₃ ∘ torusProj d) z + c₀ := funext fun z => hbsum _
  have hlipb : LipschitzWith (L.toNNReal + L.toNNReal + L.toNNReal + 0) (b ∘ torusProj d) := by
    rw [hfun]
    exact ((hl1.add hl2).add hl3).add (LipschitzWith.const (α := EuclideanSpace ℝ (Fin d)) c₀)
  have hbL : ∀ y, ‖fderiv ℝ (fun z => b (torusProj d z)) y‖ ≤ 3 * L := fun y => by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hlipb
    push_cast at this; rw [hLnn] at this
    exact this.trans_eq (by ring)
  have h₂L : ∀ y, ‖fderiv ℝ (fun z => b₂ (torusProj d z)) y‖ ≤ L := fun y => by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hl2
    rwa [hLnn] at this
  have h₃L : ∀ y, ‖fderiv ℝ (fun z => b₃ (torusProj d z)) y‖ ≤ L := fun y => by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hl3
    rwa [hLnn] at this
  have hC₂' := hC₂ (fun z => b₂ (torusProj d z)) hs2 h₂L (fun p u => hD2 p u)
  obtain ⟨p, hps, hpt, hC₃'⟩ := hC₃ b₃ t hst ht3 h₃L h3alt
  -- the amplitude `A = λ a_J ≤ C_A r²`
  have hR1 : (0 : ℝ) < locRad mexp j := lt_of_lt_of_le one_pos (one_le_locRad mexp j)
  obtain ⟨haJ0, haJ⟩ := hCt (locRad mexp j) hR1
  have hA0 : 0 ≤ a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j) := by
    positivity
  have hAle : a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j) ≤
      a₀ * Ct * (((2 : ℝ) ^ j)⁻¹) ^ 2 := by
    have hloc := MidTestCost.locRad_rpow_le mexp j hξ0.le
    have hrr2 : (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * (((2 : ℝ) ^ j)⁻¹) ^ (2 + s - t) =
        (((2 : ℝ) ^ j)⁻¹) ^ 2 := by
      rw [← Real.rpow_add hr0, show 2 - (2 + s - t) + (2 + s - t) = (2 : ℝ) by ring,
        Real.rpow_two]
    calc a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j)
        ≤ a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * (Ct * locRad mexp j ^ (-(2 + s - t))) :=
          mul_le_mul_of_nonneg_left haJ (by positivity)
      _ ≤ a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * (Ct * (((2 : ℝ) ^ j)⁻¹) ^ (2 + s - t)) := by
          gcongr
      _ = a₀ * Ct * ((((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * (((2 : ℝ) ^ j)⁻¹) ^ (2 + s - t)) := by
          ring
      _ = _ := by rw [hrr2]
  exact bg_core (B := B) hd hsd hs ha hs0 hst htd hps hpt hL hβ0 hβB hN1 hb hs2 hs3 hbL h₂L h₃L
    hA0 hAle hCA0 hC₁0 hC₂0 hC₃0 hC₁ hC₂' hC₃' hc₁ hεr hKr hCsh0 (hsh N j) hCSc0
    (fun X i => hshell N j X i _ hε0 hεr) hf hf1

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
