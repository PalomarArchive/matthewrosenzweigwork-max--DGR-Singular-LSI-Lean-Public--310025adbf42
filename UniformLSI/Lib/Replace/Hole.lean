module

public import Mathlib
public import UniformLSI.Lib.Replace.Split
public import UniformLSI.Lib.Replace.Site
public import UniformLSI.Lib.Replace.Far

/-!
# The hole bound for the positive Coulomb core

For the hole law `ν = condRef b (λ ∑_a S(· - x_a))` of the positive Coulomb core, the split
criterion with `G₁ = S 1_{|x| < √ε}`, `G₂ = S 1_{|x| ≥ √ε}` gives
`Ent_ν(f²) ≤ C ν|∇f|² + (b_hi / b_lo) ν(u^far (f - ν f)²)`, with `u^far` the far row of the
configuration with the hole filled.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds UniformLSI.Lib.SmallStrength UniformLSI.Lib.Reveal
  UniformLSI.Lib.Regular

noncomputable section

variable {d N : ℕ}

/-- Sums over the occupied sites of a filled configuration. -/
theorem sum_compl_eq (i : Fin N) (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
    (y : {j // j ∉ ({i}ᶜ : Finset (Fin N))} → Torus d) (F : Torus d → ℝ) :
    ∑ a, F (xA a) = ∑ j ∈ Finset.univ.erase i,
      F ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm (xA, y) j) := by
  set X' := (splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm (xA, y)
    with hX'
  calc ∑ a, F (xA a) = ∑ a : {j // j ∈ ({i}ᶜ : Finset (Fin N))}, F (X' a.1) :=
        Finset.sum_congr rfl fun a _ => by rw [hX', splitEquiv_symm_mem]
    _ = ∑ j ∈ ({i}ᶜ : Finset (Fin N)), F (X' j) := Finset.sum_coe_sort _ (fun j => F (X' j))
    _ = _ := by rw [Finset.compl_singleton]

theorem splitEquiv_symm_self (i : Fin N) (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
    (Y : Config d 1) :
    (splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
      (xA, (eB i).symm Y) i = Y 0 :=
  splitEquiv_symm_notMem _ xA _ ⟨i, by simp⟩

/-- The far potential of the pinned hole is the far row of the filled configuration. -/
theorem pointPot_far_eq (S : Torus d → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ℝ) (i : Fin N)
    (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d) (Y : Config d 1) :
    pointPot (farPart S h) (fun _ : {j // j ∈ ({i}ᶜ : Finset (Fin N))} => c.toNNReal) xA (Y 0) =
      farRow S c h ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
        (xA, (eB i).symm Y)) i := by
  rw [farRow_eq, splitEquiv_symm_self]
  unfold pointPot
  simp only [Real.coe_toNNReal _ hc]
  exact sum_compl_eq i xA _ (fun w => c * farPart S h (Y 0 - w))

/-- **The hole bound** for the positive Coulomb core. -/
theorem hole_split (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR16 : R ≤ 1 / 16) (B Qlo Qhi : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε →
      (ε : ℝ) ≤ R ^ 2 → ∀ (b : Torus d → ℝ), Measurable b → 0 < Qlo →
      (∀ z, Qlo ≤ b z ∧ b z ≤ Qhi) → ∀ (i : Fin N)
      (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
      [IsProbabilityMeasure (condRef b (pointPot (shortKernel d ((d : ℝ) - 2) a p R ε)
        (fun _ => (β / N).toNNReal) xA))]
      (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (condRef b (pointPot (shortKernel d ((d : ℝ) - 2) a p R ε)
          (fun _ => (β / N).toNNReal) xA)) (fun X => (f X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
            ∂condRef b (pointPot (shortKernel d ((d : ℝ) - 2) a p R ε)
              (fun _ => (β / N).toNNReal) xA) +
          Qhi / Qlo * ∫ Y, farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε)
              ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
                (xA, (eB i).symm Y)) i *
            (f Y - ∫ Y', f Y' ∂condRef b (pointPot (shortKernel d ((d : ℝ) - 2) a p R ε)
              (fun _ => (β / N).toNNReal) xA)) ^ 2
            ∂condRef b (pointPot (shortKernel d ((d : ℝ) - 2) a p R ε)
              (fun _ => (β / N).toNNReal) xA)) := by
  obtain ⟨Mg, Kk, Cp, -, hCp0, hker⟩ := replacement_core_bounds d hd a ha p hp hR hR16
  obtain ⟨Csp, hCsp0, hsplit⟩ := split_source_lsi d (le_max_right Kk 0) le_rfl
    (div_nonneg hCp0 ha.le) hCp0 B Mg (Qhi / Qlo)
  refine ⟨Csp, hCsp0, ?_⟩
  intro N β hβ hβB ε hε hεR b hbm hQlo0 hbb i xA hinst f hf
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  obtain ⟨hint, hL, hprof⟩ := hker ε hε hεR
  set S := shortKernel d ((d : ℝ) - 2) a p R ε with hS
  have hSs : IsSmoothTest (fun Y : Config d 1 => S (Y 0)) := isSmoothTest_short d hd a hp hR hε
  obtain ⟨hSm, hS0, -, -, -⟩ := short_facts d hd ha hp hR ε
  have hb : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  set γ : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → ℝ≥0 := fun _ => (β / N).toNNReal with hγ
  have hγr : ∀ l, (γ l : ℝ) = β / N := fun l => Real.coe_toNNReal _ hb
  have hcard : (Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) ≤ N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin N).le
  have hsum : (∑ l, (γ l : ℝ)) ≤ B := by
    simp only [hγr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) * (β / N) ≤ N * (β / N) :=
          mul_le_mul_of_nonneg_right hcard hb
      _ ≤ β := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · simp [h0, hβ]
          · rw [mul_div_cancel₀ _ (by exact_mod_cast h0.ne')]
      _ ≤ B := hβB
  have hμ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, S (X 0) * covLap φ X ∂configHaar d 1 ≤ max Kk 0 * ∫ X, φ X ∂configHaar d 1 := by
    intro φ hφ hφ0
    have h1 := hL φ hφ hφ0
    have h2 := mul_nonneg ha.le
      (heatSmooth_nonneg (G := fun w : Torus d => φ (fun _ => w)) (fun w => hφ0 _) ε 0)
    have h3 := mul_le_mul_of_nonneg_right (le_max_left Kk 0)
      (integral_nonneg hφ0 : (0 : ℝ) ≤ ∫ X, φ X ∂configHaar d 1)
    linarith
  have hF := splitForm_of_profile hSs hεr ha hCp0 hL fun x hx => (hprof x hx).1.trans (hprof x hx).2
  have hκ : Qhi ≤ Qhi / Qlo * Qlo := by rw [div_mul_cancel₀ _ hQlo0.ne']
  have h := hsplit S (nearPart S (Real.sqrt ε)) (farPart S (Real.sqrt ε)) hSs
    (measurable_nearPart hSm _) (measurable_farPart hSm _) (nearPart_nonneg hS0 _)
    (farPart_nonneg hS0 _) (near_add_far S _) hint hμ hF γ xA hsum b Qlo Qhi hbm hQlo0 hbb hκ f hf
  have hI : ∫ X, pointPot (farPart S (Real.sqrt ε)) γ xA (X 0) *
      (f X - ∫ Y, f Y ∂condRef b (pointPot S γ xA)) ^ 2 ∂condRef b (pointPot S γ xA) =
      ∫ Y, farRow S (β / N) (Real.sqrt ε)
          ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
            (xA, (eB i).symm Y)) i *
        (f Y - ∫ Y', f Y' ∂condRef b (pointPot S γ xA)) ^ 2 ∂condRef b (pointPot S γ xA) :=
    integral_congr_ae (Eventually.of_forall fun Y => by
      simp only
      rw [pointPot_far_eq S hb _ i xA Y])
  rw [hI] at h
  exact h

end

end UniformLSI.Lib.Replace

end
