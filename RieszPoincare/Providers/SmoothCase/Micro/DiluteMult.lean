module

public import RieszPoincare.Providers.SmoothCase.Micro.DiluteMain

@[expose] public section

set_option autoImplicit false

/-!
# `lem:dilute` with a bounded multiplier (part of `eq:microsum#apply-dilute`, L1491–L1495)

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper with a distinct name).

> Both bounds survive the multiplier since logarithmic oscillation `D_0` costs at most `e^{D_0}`
> by comparison of the unnormalized densities and the variational formula for variance.

`dilute_mult`: with `C` from `dilute`, for every positive measurable multiplier `m` with
`m x ≤ e^{D_0} m y` on the cube (log-oscillation `≤ D_0`), the law `∝ e^{-H_0} m` satisfies the
Poincaré inequality for symmetric tests with coefficient `e^{D_0} C` and has density
`≤ e^{D_0} C` relative to the uniform law.
-/

open MeasureTheory Set
open RieszPoincare.Providers.Chamber

namespace RieszPoincare.Providers.SmoothCase.Micro

variable {n d : ℕ}

lemma integrableOn_cube_of_bound {φ : (Fin n × Fin d → ℝ) → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x ∈ cubeSet n d, |φ x| ≤ M) : IntegrableOn φ (cubeSet n d) :=
  Measure.integrableOn_of_bounded (M := M) (by rw [volume_cubeSet]; simp)
    hφ.aestronglyMeasurable
    ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2
      (ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx))

/-- **`lem:dilute` with a multiplier of log-oscillation `≤ D_0`** (L1491–L1495). -/
theorem dilute_mult {d : ℕ} (hd : 0 < d) {s c C₀ : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ G : EuclideanSpace ℝ (Fin d) → ℝ, Measurable G →
      (∀ z, G (-z) = G z) → (∀ z, 0 ≤ G z) → (∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) →
      ∀ γ : ℝ, 0 ≤ γ → γ * (n : ℝ) ^ (2 * s + 3) ≤ 1 →
      ∀ (m : (Fin n × Fin d → ℝ) → ℝ) (D₀ : ℝ), Measurable m → (∀ x, 0 < m x) →
      (∀ x ∈ cubeSet n d, ∀ y ∈ cubeSet n d, m x ≤ Real.exp D₀ * m y) →
      (∀ f : (Fin n × Fin d → ℝ) → ℝ, ContDiff ℝ 1 f →
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ), f (permP σ x) = f x) →
        ∫ x in cubeSet n d, (f x - (∫ y in cubeSet n d, f y * (wt γ G y * m y)) /
            ∫ y in cubeSet n d, wt γ G y * m y) ^ 2 * (wt γ G x * m x) ≤
          Real.exp D₀ * C * ∫ x in cubeSet n d, gradSq f x * (wt γ G x * m x)) ∧
      ∀ x ∈ cubeSet n d, wt γ G x * m x ≤
        Real.exp D₀ * C * ∫ y in cubeSet n d, wt γ G y * m y := by
  obtain ⟨C, hC0, hC⟩ := dilute hd (C₀ := C₀) hs hsd hc
  refine ⟨C, hC0, fun n hn G hGm hGe hG0 hG γ hγ hsmall m D₀ hm hm0 hosc => ?_⟩
  obtain ⟨hP, hdens⟩ := hC n hn G hGm hGe hG0 hG γ hγ hsmall
  set Q := cubeSet n d
  set W := wt (n := n) γ G
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hWm : Measurable W := measurable_wt hGm
  have habs : ∀ x, |W x| ≤ 1 := abs_wt_le_one hγ hG0
  have hW0 : ∀ x, 0 < W x := wt_pos
  have h0Q : (0 : Fin n × Fin d → ℝ) ∈ Q := fun p _ => ⟨le_rfl, zero_le_one⟩
  -- the infimum of `m` on the cube
  set ι := sInf (m '' Q)
  have hbdd : BddBelow (m '' Q) := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact (hm0 x).le⟩
  have hι_le : ∀ x ∈ Q, ι ≤ m x := fun x hx => csInf_le hbdd ⟨x, hx, rfl⟩
  have hle_ι : ∀ x ∈ Q, m x ≤ Real.exp D₀ * ι := by
    intro x hx
    have : m x * Real.exp (-D₀) ≤ ι := by
      refine le_csInf ⟨m 0, 0, h0Q, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h := hosc x hx y hy
      have : m x * Real.exp (-D₀) ≤ Real.exp D₀ * m y * Real.exp (-D₀) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      rwa [mul_comm (Real.exp D₀), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one] at this
    have h := mul_le_mul_of_nonneg_left this (Real.exp_pos D₀).le
    rwa [mul_comm (m x), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul] at h
  have hι0 : 0 < ι := by
    have := hle_ι 0 h0Q
    have h1 : 0 < Real.exp D₀ * ι := lt_of_lt_of_le (hm0 0) this
    exact pos_of_mul_pos_right h1 (Real.exp_pos D₀).le
  have hmB : ∀ x ∈ Q, |m x| ≤ Real.exp D₀ * ι := fun x hx => by
    rw [abs_of_pos (hm0 x)]; exact hle_ι x hx
  -- integrability of `φ · W · m` on the cube for continuous `φ`
  have hint : ∀ φ : (Fin n × Fin d → ℝ) → ℝ, Continuous φ →
      IntegrableOn (fun x => φ x * (W x * m x)) Q := by
    intro φ hφ
    obtain ⟨M, hM0, hM⟩ := exists_bound_cube hφ
    refine integrableOn_cube_of_bound (hφ.measurable.mul (hWm.mul hm))
      (M := M * (Real.exp D₀ * ι)) fun x hx => ?_
    rw [abs_mul, abs_mul]
    have hx' : ∀ p, x p ∈ Icc (0 : ℝ) 1 := fun p => hx p (mem_univ _)
    calc |φ x| * (|W x| * |m x|) ≤ M * (1 * (Real.exp D₀ * ι)) := by
          gcongr
          · exact hM x hx'
          · exact habs x
          · exact hmB x hx
      _ = M * (Real.exp D₀ * ι) := by ring
  have iW : IntegrableOn W Q := integrableOn_cube_of_bound hWm (M := 1) fun x _ => habs x
  have iWm : IntegrableOn (fun y => W y * m y) Q :=
    integrableOn_cube_of_bound (hWm.mul hm) (M := Real.exp D₀ * ι) fun x hx => by
      rw [abs_mul, abs_of_pos (hW0 x)]
      calc W x * |m x| ≤ 1 * (Real.exp D₀ * ι) :=
            mul_le_mul (wt_le_one hγ hG0 x) (hmB x hx) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hintW : ∀ φ : (Fin n × Fin d → ℝ) → ℝ, Continuous φ →
      IntegrableOn (fun x => φ x * W x) Q := fun φ hφ =>
    integrableOn_cube_of_continuous hφ hWm habs
  have hZV : 0 < ∫ y in Q, W y * m y := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (mul_pos (hW0 x) (hm0 x)).le) iWm]
    have : Function.support (fun y => W y * m y) = univ :=
      Set.eq_univ_of_forall fun x => (mul_pos (hW0 x) (hm0 x)).ne'
    rw [this, Measure.restrict_apply_univ, volume_cubeSet]; simp
  constructor
  · intro f hf hsym
    have hfc := hf.continuous
    set μW := (∫ y in Q, f y * W y) / ∫ y in Q, W y
    -- the weighted mean minimizes
    have h1 := integral_sq_sub_mean_le (μ := volume.restrict Q) (f := f)
      (w := fun x => W x * m x) iWm
      (hint f hfc) (hint (fun x => f x ^ 2) (hfc.pow 2)) hZV μW
    have h2 : ∫ x in Q, (f x - μW) ^ 2 * (W x * m x) ≤
        Real.exp D₀ * ι * ∫ x in Q, (f x - μW) ^ 2 * W x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint _ ((hfc.sub continuous_const).pow 2))
        ((hintW _ ((hfc.sub continuous_const).pow 2)).const_mul _) hQ fun x hx => ?_
      have := hle_ι x hx
      have hW := (hW0 x).le
      calc (f x - μW) ^ 2 * (W x * m x) = (f x - μW) ^ 2 * W x * m x := by ring
        _ ≤ (f x - μW) ^ 2 * W x * (Real.exp D₀ * ι) :=
            mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg _) hW)
        _ = _ := by ring
    have h3 := hP f hf hsym
    have h4 : ι * ∫ x in Q, gradSq f x * W x ≤ ∫ x in Q, gradSq f x * (W x * m x) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hintW _ (continuous_gradSq hf)).const_mul _)
        (hint _ (continuous_gradSq hf)) hQ fun x hx => ?_
      have := hι_le x hx
      have h0 := mul_nonneg (gradSq_nonneg f x) (hW0 x).le
      calc ι * (gradSq f x * W x) = gradSq f x * W x * ι := by ring
        _ ≤ gradSq f x * W x * m x := mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
    have hEι : 0 ≤ Real.exp D₀ * ι := by positivity
    calc _ ≤ ∫ x in Q, (f x - μW) ^ 2 * (W x * m x) := h1
      _ ≤ Real.exp D₀ * ι * ∫ x in Q, (f x - μW) ^ 2 * W x := h2
      _ ≤ Real.exp D₀ * ι * (C * ∫ x in Q, gradSq f x * W x) :=
          mul_le_mul_of_nonneg_left h3 hEι
      _ = Real.exp D₀ * C * (ι * ∫ x in Q, gradSq f x * W x) := by ring
      _ ≤ Real.exp D₀ * C * ∫ x in Q, gradSq f x * (W x * m x) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  · intro x hx
    have hd1 := hdens x
    have hZ : ι * ∫ y in Q, W y ≤ ∫ y in Q, W y * m y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (iW.const_mul ι) iWm hQ fun y hy => ?_
      rw [mul_comm ι]
      exact mul_le_mul_of_nonneg_left (hι_le y hy) (hW0 y).le
    calc W x * m x ≤ W x * (Real.exp D₀ * ι) :=
          mul_le_mul_of_nonneg_left (hle_ι x hx) (hW0 x).le
      _ = Real.exp D₀ * ι * W x := by ring
      _ ≤ Real.exp D₀ * ι * (C * ∫ y in Q, W y) :=
          mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = Real.exp D₀ * C * (ι * ∫ y in Q, W y) := by ring
      _ ≤ Real.exp D₀ * C * ∫ y in Q, W y * m y :=
          mul_le_mul_of_nonneg_left hZ (by positivity)

end RieszPoincare.Providers.SmoothCase.Micro
