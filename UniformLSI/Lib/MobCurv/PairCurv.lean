module

public import Mathlib
public import UniformLSI.Lib.MobCurv.PairBasic
public import UniformLSI.Lib.Mobile.CoverCurv
public import UniformLSI.Lib.Mobile.BlockCurv
public import UniformLSI.Lib.Mobile.BlockBound
public import UniformLSI.Lib.Mobile.WeightBounds
public import UniformLSI.Lib.Mobile.ChartCmp
public import UniformLSI.Lib.Mobile.Newton

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem D2gt_eq (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (ρ : Eucl d) :
    fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ =
      fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z)) ρ +
        fderiv ℝ (fderiv ℝ (newtonHeat d a ε)) ρ := by
  have hN := newtonHeat_contDiff d hd a hε
  have hN1 : Differentiable ℝ (newtonHeat d a ε) := hN.differentiable (by simp)
  have hN2 : Differentiable ℝ (fderiv ℝ (newtonHeat d a ε)) :=
    (hN.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hg1 := gt_differentiable d hd a ha ε hε
  have hg2 := gt_differentiable2 d hd a ha ε hε
  have e1 : fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z) =
      fun z => fderiv ℝ (gt d hd a ha ε) z - fderiv ℝ (newtonHeat d a ε) z := by
    funext z
    exact fderiv_sub (hg1 z) (hN1 z)
  rw [e1, fderiv_fun_sub (hg2 ρ) (hN2 ρ)]
  abel

theorem contraction_formula (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (ρ : Eucl d) (hρ : ρ ≠ 0) (E : Fin d → Fin d → ℝ) :
    ∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ (EuclideanSpace.single p 1)
        (EuclideanSpace.single q 1) =
      gaussMass d ε ‖ρ‖ * (∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ (newtonPot d a)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
      a * gaussE d ε ρ * (∑ p, ∑ q, E p q * (⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫ *
        ⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫ / ‖ρ‖ ^ 2)) +
      ∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) -
        newtonHeat d a ε z)) ρ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  have e1 : ∀ p q : Fin d, E p q * fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ (EuclideanSpace.single p 1)
        (EuclideanSpace.single q 1) =
      gaussMass d ε ‖ρ‖ * (E p q * fderiv ℝ (fderiv ℝ (newtonPot d a)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
      a * gaussE d ε ρ * (E p q * (⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫ *
        ⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫ / ‖ρ‖ ^ 2)) +
      E p q * fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) -
        newtonHeat d a ε z)) ρ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
    intro p q
    rw [D2gt_eq d hd a ha ε hε ρ, add_apply, add_apply,
      newton_pair_hessian d hd a hε hρ]
    ring
  simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem sum_inner_ratio_bound (d : ℕ) (ρ : Eucl d) (hρ : ρ ≠ 0) {K : ℝ} (E : Fin d → Fin d → ℝ)
    (hE : ∀ p q, |E p q| ≤ K) :
    |∑ p, ∑ q, E p q * (⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫ *
        ⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫ / ‖ρ‖ ^ 2)| ≤ d ^ 2 * K := by
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hE ⟨0, by
    by_contra h
    push Not at h
    have : d = 0 := by omega
    subst this
    simp at hρ
    exact hρ (Subsingleton.elim _ _)⟩ ⟨0, by
    by_contra h
    push Not at h
    have : d = 0 := by omega
    subst this
    simp at hρ
    exact hρ (Subsingleton.elim _ _)⟩)
  have hp : ∀ p : Fin d, |⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫| ≤ ‖ρ‖ := fun p => by
    have := abs_real_inner_le_norm ρ (EuclideanSpace.single p (1 : ℝ) : Eucl d)
    simpa using this
  calc _ ≤ ∑ p, |∑ q, E p q * (⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫ *
        ⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫ / ‖ρ‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin d, (d : ℝ) * K := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc _ ≤ ∑ q, |E p q * (⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫ *
              ⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫ / ‖ρ‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q : Fin d, K := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ρ‖ ^ 2)]
              have h1 : |⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫| * |⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫| ≤
                  ‖ρ‖ ^ 2 := by
                rw [sq]; exact mul_le_mul (hp p) (hp q) (abs_nonneg _) hn.le
              have h2 : |⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫| * |⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫| /
                  ‖ρ‖ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
              calc |E p q| * (_ / _) ≤ K * 1 := mul_le_mul (hE p q) h2 (by positivity) hK
                _ = K := mul_one K
          _ = (d : ℝ) * K := by simp
    _ = d ^ 2 * K := by simp; ring

theorem sum_bil_bound (d : ℕ) {K : ℝ} (hK : 0 ≤ K) (E : Fin d → Fin d → ℝ) (hE : ∀ p q, |E p q| ≤ K)
    (T : Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ) :
    |∑ p, ∑ q, E p q * T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ d ^ 2 * K * ‖T‖ := by
  calc _ ≤ ∑ p, |∑ q, E p q * T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin d, (d : ℝ) * (K * ‖T‖) := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc _ ≤ ∑ q, |E p q * T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q : Fin d, K * ‖T‖ := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul]
              have := bil_le T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
              rw [norm_single_one, norm_single_one, mul_one, mul_one] at this
              exact mul_le_mul (hE p q) this (abs_nonneg _) hK
          _ = (d : ℝ) * (K * ‖T‖) := by simp
    _ = d ^ 2 * K * ‖T‖ := by simp; ring


theorem sum_bil_bound' (d : ℕ) {K B : ℝ} (hK : 0 ≤ K) (E : Fin d → Fin d → ℝ)
    (hE : ∀ p q, |E p q| ≤ K) (T : Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ)
    (hT : ∀ p q, |T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ B) :
    |∑ p, ∑ q, E p q * T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ d ^ 2 * K * B := by
  calc _ ≤ ∑ p, |∑ q, E p q * T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin d, (d : ℝ) * (K * B) := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc _ ≤ ∑ q, |E p q * T (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q : Fin d, K * B := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hE p q) (hT p q) (abs_nonneg _) hK
          _ = (d : ℝ) * (K * B) := by simp
    _ = d ^ 2 * K * B := by simp; ring

theorem pair_gt_strong (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {C1 Cch : ℝ} (hC1 : 0 ≤ C1)
    (hch : ∀ ε : ℝ≥0, (ε : ℝ) ≤ 1 → ∀ y : Eucl d, ‖y‖ ≤ 1 / 4 → (ε ≠ 0 ∨ y ≠ 0) →
      ‖fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z)) y‖ ≤ Cch)
    (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) ≤ 1) (E : Fin d → Fin d → ℝ)
    (hE : ∀ p q, |E p q| ≤ C1) (ρ : Eucl d) (hρ0 : ρ ≠ 0) (hρ : ‖ρ‖ ≤ 1 / 4) :
    gaussMass d ε ‖ρ‖ * (∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ (newtonPot d a)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) -
      a * d ^ 2 * C1 * gaussE d ε ρ - d ^ 2 * C1 * Cch ≤
      ∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  rw [contraction_formula d hd a ha ε hε ρ hρ0 E]
  have hγ : 0 ≤ gaussE d ε ρ := gaussE_nonneg d hε ρ
  have hR := sum_inner_ratio_bound d ρ hρ0 E hE
  have hT := sum_bil_bound' d hC1 E hE
    (fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z)) ρ)
    (fun p q => by
      have := bil_le (fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) -
        newtonHeat d a ε z)) ρ) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
      rw [norm_single_one, norm_single_one, mul_one, mul_one] at this
      exact this.trans (hch ε hε1 ρ hρ (Or.inl (by
        intro h0; rw [h0] at hε; simp at hε))))
  set R := ∑ p, ∑ q, E p q * (⟪ρ, (EuclideanSpace.single p 1 : Eucl d)⟫ *
        ⟪ρ, (EuclideanSpace.single q 1 : Eucl d)⟫ / ‖ρ‖ ^ 2) with hRdef
  set T2 := ∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) -
        newtonHeat d a ε z)) ρ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) with hT2
  have h1 : R ≤ d ^ 2 * C1 := (abs_le.1 hR).2
  have h2 : -(d ^ 2 * C1 * Cch) ≤ T2 := (abs_le.1 hT).1
  have h3 : a * gaussE d ε ρ * R ≤ a * gaussE d ε ρ * (d ^ 2 * C1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

theorem pair_gt_weak (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {C1 Cch : ℝ} (hC1 : 0 ≤ C1)
    (hch : ∀ ε : ℝ≥0, (ε : ℝ) ≤ 1 → ∀ y : Eucl d, ‖y‖ ≤ 1 / 4 → (ε ≠ 0 ∨ y ≠ 0) →
      ‖fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z)) y‖ ≤ Cch)
    (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) ≤ 1) (Ef : Eucl d → Fin d → Fin d → ℝ)
    (hEc : ∀ p q, Continuous fun ρ => Ef ρ p q)
    (hE : ∀ ρ p q, |Ef ρ p q| ≤ C1)
    (hS : ∀ ρ : Eucl d, ρ ≠ 0 → ‖ρ‖ ≤ 1 / 4 →
      0 ≤ ∑ p, ∑ q, Ef ρ p q * fderiv ℝ (fderiv ℝ (newtonPot d a)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
    (ρ : Eucl d) (hρ : ‖ρ‖ ≤ 1 / 4) :
    -(a * d ^ 2 * C1) * gaussE d ε ρ - d ^ 2 * C1 * Cch ≤
      ∑ p, ∑ q, Ef ρ p q * fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  set g : Eucl d → ℝ := fun ρ => ∑ p, ∑ q, Ef ρ p q * fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) with hg
  set h : Eucl d → ℝ := fun ρ => -(a * d ^ 2 * C1) * gaussE d ε ρ - d ^ 2 * C1 * Cch with hh
  have hne : ∀ ρ : Eucl d, ρ ≠ 0 → ‖ρ‖ ≤ 1 / 4 → h ρ ≤ g ρ := by
    intro ρ hρ0 hρ1
    have hs := pair_gt_strong d hd a ha hC1 hch ε hε hε1 (Ef ρ) (hE ρ) ρ hρ0 hρ1
    have hM : 0 ≤ gaussMass d ε ‖ρ‖ := by
      unfold gaussMass
      exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun z _ => gaussE_nonneg d hε z
    have := mul_nonneg hM (hS ρ hρ0 hρ1)
    simp only [hg, hh]
    nlinarith
  by_cases hρ0 : ρ = 0
  · subst hρ0
    -- continuity at `0`
    have hgc : Continuous g := by
      refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
      exact (hEc p q).mul (continuous_gt_hess d hd a ha ε hε _ _)
    have hhc : Continuous h := by
      have : Continuous (gaussE d ε : Eucl d → ℝ) := continuous_gaussE d ε
      simp only [hh]; fun_prop
    have hd1 : 0 < d := by omega
    set e : Eucl d := EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ) with he
    have hcont : Continuous fun t : ℝ => g (t • e) - h (t • e) :=
      (hgc.comp (continuous_id.smul continuous_const)).sub (hhc.comp (continuous_id.smul continuous_const))
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g (t • e) - h (t • e) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
      have hne0 : t • e ≠ 0 := by
        intro h0
        have : t = 0 ∨ e = 0 := smul_eq_zero.1 h0
        rcases this with h | h
        · exact absurd h ht.1.ne'
        · simp [he] at h
      have hnorm : ‖t • e‖ ≤ 1 / 4 := by
        rw [norm_smul, he, PiLp.norm_single]; simp [abs_of_pos ht.1]; have := ht.2.le; norm_num at this ⊢; exact this
      exact sub_nonneg.2 (hne _ hne0 hnorm)
    have := ge_of_tendsto (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds) hev
    have h0 : h 0 ≤ g 0 := by simpa using this
    simpa only [hg, hh] using h0
  · exact hne ρ hρ0 hρ

end
end UniformLSI.Lib.MobCurv
