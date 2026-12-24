module

public import RieszPoincare.Providers.TorusPair.Continuum.SliceFubini
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Scalar integrals of the homogeneous increment covariance (`prop:whole-tail#increment-tensor-form`)

With `d = n+1`, `0 < ξ < 2`, `p = (d+ξ)/2`, `D_ξ = ∫_ℝ (1−cos t)|t|^{-1-ξ} dt > 0`:
* `∫_{ℝ^d} |k|^{-d-ξ}(1−cos k₀) dk = cq n p · D_ξ`;
* `∫_{ℝ^d} |k|^{-d-ξ}(1−cos k₀) k₀²/|k|² dk = (ξ+1)/(d+ξ) · cq n p · D_ξ`
  (written with `(|k|²)^{-p}` and `(|k|²)^{-(p+1)} k₀²`).
-/

open MeasureTheory Set Filter Topology

namespace RieszPoincare.WholeTail.Kraichnan

/-- The 1D integrand `(1 − cos t)|t|^{-1-ξ}`. -/
noncomputable def dIntegrand (ξ t : ℝ) : ℝ := (1 - Real.cos t) * |t| ^ (-1 - ξ)

/-- `D_ξ = ∫_ℝ (1−cos t)|t|^{-1-ξ} dt`. -/
noncomputable def Dxi (ξ : ℝ) : ℝ := ∫ t, dIntegrand ξ t

lemma dIntegrand_nonneg (ξ t : ℝ) : 0 ≤ dIntegrand ξ t :=
  mul_nonneg (by linarith [Real.cos_le_one t]) (by positivity)

lemma measurable_dIntegrand (ξ : ℝ) : Measurable (dIntegrand ξ) := by
  unfold dIntegrand; fun_prop

lemma integrableOn_dIntegrand_Ioi {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    IntegrableOn (dIntegrand ξ) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  have hmeas : ∀ s, AEStronglyMeasurable (dIntegrand ξ) (volume.restrict s) := fun s =>
    (measurable_dIntegrand ξ).aestronglyMeasurable
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun t : ℝ => t ^ (1 - ξ)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 1 - ξ)
        (by linarith)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    refine hint.mono' (hmeas _) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (dIntegrand_nonneg ξ t)]
    unfold dIntegrand
    rw [abs_of_pos ht0]
    have hc : 1 - Real.cos t ≤ t ^ 2 / 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := t); linarith
    have e : t ^ (1 - ξ) = t ^ 2 * t ^ (-1 - ξ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num; ring_nf
    rw [e]
    have hp : 0 ≤ t ^ (-1 - ξ) := by positivity
    nlinarith
  · have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-1 - ξ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2
    refine hint.mono' (hmeas _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs, abs_of_nonneg (dIntegrand_nonneg ξ t)]
    unfold dIntegrand
    rw [abs_of_pos ht0]
    have hc : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma dIntegrand_neg (ξ t : ℝ) : dIntegrand ξ (-t) = dIntegrand ξ t := by
  simp [dIntegrand, abs_neg]

theorem integrable_dIntegrand {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    Integrable (dIntegrand ξ) := by
  set g := (Ioi (0 : ℝ)).indicator (dIntegrand ξ) with hg
  have hgi : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_dIntegrand_Ioi hξ0 hξ2)
  have hsum : dIntegrand ξ = fun t => g t + g (-t) := by
    funext t
    rcases lt_trichotomy t 0 with h | h | h
    · simp [hg, indicator, h, not_lt.mpr h.le, neg_pos.mpr h, dIntegrand_neg]
    · subst h; simp [hg, dIntegrand]
    · simp [hg, indicator, h, not_lt.mpr (neg_nonpos.mpr h.le)]
  rw [hsum]
  exact hgi.add hgi.comp_neg

theorem Dxi_pos {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) : 0 < Dxi ξ := by
  unfold Dxi
  rw [integral_pos_iff_support_of_nonneg (dIntegrand_nonneg ξ) (integrable_dIntegrand hξ0 hξ2)]
  have hsub : Ioo (0 : ℝ) (2 * Real.pi) ⊆ Function.support (dIntegrand ξ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    simp only [Function.mem_support, dIntegrand]
    refine mul_ne_zero ?_ (by positivity)
    have hne : Real.cos t ≠ 1 := fun h =>
      ht0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) ht.2).mp h)
    intro h; exact hne (by linarith)
  exact lt_of_lt_of_le (by simp [Real.pi_pos]) (measure_mono hsub)

/-- `∫_{ℝ^{n+1}} (|k|²)^{-p}(1−cos k₀) dk = cq n p · D_ξ`, `p = (n+1+ξ)/2`. -/
theorem scalarA {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    Integrable (fun k : EuclideanSpace ℝ (Fin (n + 1)) =>
        (‖k‖ ^ 2) ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2) * (1 - Real.cos (k 0))) ∧
    ∫ k : EuclideanSpace ℝ (Fin (n + 1)),
        (‖k‖ ^ 2) ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2) * (1 - Real.cos (k 0))
      = cq n ((((n + 1 : ℕ) : ℝ) + ξ) / 2) * Dxi ξ := by
  have hq : (n : ℝ) < 2 * ((((n + 1 : ℕ) : ℝ) + ξ) / 2) := by push_cast; linarith
  have hexp : (n : ℝ) - 2 * ((((n + 1 : ℕ) : ℝ) + ξ) / 2) = -1 - ξ := by push_cast; ring
  have hg : (fun t : ℝ => (1 - Real.cos t) * |t| ^ ((n : ℝ) - 2 * ((((n + 1 : ℕ) : ℝ) + ξ) / 2)))
      = dIntegrand ξ := by funext t; rw [hexp]; rfl
  have h := integral_slice hn hq (fun t => 1 - Real.cos t)
    (fun t => by linarith [Real.cos_le_one t]) (by fun_prop)
    (by rw [hg]; exact integrable_dIntegrand hξ0 hξ2)
  rw [hg] at h
  have e : -(((n + 1 : ℕ) : ℝ) + ξ) / 2 = -((((n + 1 : ℕ) : ℝ) + ξ) / 2) := by ring
  rw [e]
  exact h

/-- `∫_{ℝ^{n+1}} (|k|²)^{-(p+1)} k₀²(1−cos k₀) dk = (ξ+1)/(n+1+ξ) · cq n p · D_ξ`. -/
theorem scalarC {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    Integrable (fun k : EuclideanSpace ℝ (Fin (n + 1)) =>
        (‖k‖ ^ 2) ^ (-((((n + 1 : ℕ) : ℝ) + ξ) / 2 + 1)) * (k 0 ^ 2 * (1 - Real.cos (k 0)))) ∧
    ∫ k : EuclideanSpace ℝ (Fin (n + 1)),
        (‖k‖ ^ 2) ^ (-((((n + 1 : ℕ) : ℝ) + ξ) / 2 + 1)) * (k 0 ^ 2 * (1 - Real.cos (k 0)))
      = (ξ + 1) / (((n + 1 : ℕ) : ℝ) + ξ) * (cq n ((((n + 1 : ℕ) : ℝ) + ξ) / 2) * Dxi ξ) := by
  set p := (((n + 1 : ℕ) : ℝ) + ξ) / 2 with hp
  have hq : (n : ℝ) < 2 * (p + 1) := by rw [hp]; push_cast; linarith
  have hq' : (n : ℝ) < 2 * p := by rw [hp]; push_cast; linarith
  have hg : (fun t : ℝ => t ^ 2 * (1 - Real.cos t) * |t| ^ ((n : ℝ) - 2 * (p + 1)))
      = dIntegrand ξ := by
    funext t
    unfold dIntegrand
    rcases eq_or_ne t 0 with h0 | h0
    · subst h0; simp
    · have hat : 0 < |t| := abs_pos.mpr h0
      have e1 : t ^ 2 * |t| ^ ((n : ℝ) - 2 * (p + 1)) = |t| ^ (-1 - ξ) := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add hat, hp]; push_cast; ring_nf
      calc t ^ 2 * (1 - Real.cos t) * |t| ^ ((n : ℝ) - 2 * (p + 1))
          = (1 - Real.cos t) * (t ^ 2 * |t| ^ ((n : ℝ) - 2 * (p + 1))) := by ring
        _ = _ := by rw [e1]
  have h := integral_slice hn hq (fun t => t ^ 2 * (1 - Real.cos t))
    (fun t => mul_nonneg (sq_nonneg t) (by linarith [Real.cos_le_one t])) (by fun_prop)
    (by rw [hg]; exact integrable_dIntegrand hξ0 hξ2)
  rw [hg] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, cq_succ hn hq']
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ := by positivity
  have e : (2 * p - n) / (2 * p) = (ξ + 1) / (((n + 1 : ℕ) : ℝ) + ξ) := by
    rw [hp]; push_cast; field_simp; ring
  rw [e, mul_assoc]; rfl

end RieszPoincare.WholeTail.Kraichnan
