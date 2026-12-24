module

public import RieszPoincare.Providers.TorusPair.Riemann

@[expose] public section

/-!
# Preparation for `lem:pair#lattice-limit`: cutoff, majorant bound, continuity, sum identity
-/

open MeasureTheory Real Finset Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Continuous annular plateau cutoff: `1` on `a ≤ |p| ≤ A`, `0` on `|p| ≤ a/2` and `|p| ≥ 2A`. -/
noncomputable def annCut (a A : ℝ) (p : E d) : ℝ :=
  min 1 (max 0 (2 * ‖p‖ / a - 1)) * min 1 (max 0 (2 - ‖p‖ / A))

lemma annCut_nonneg (a A : ℝ) (p : E d) : 0 ≤ annCut a A p :=
  mul_nonneg (le_min zero_le_one (le_max_left _ _)) (le_min zero_le_one (le_max_left _ _))

lemma annCut_le_one (a A : ℝ) (p : E d) : annCut a A p ≤ 1 :=
  mul_le_one₀ (min_le_left _ _) (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

lemma continuous_annCut (a A : ℝ) : Continuous (annCut (d := d) a A) := by
  unfold annCut; fun_prop

lemma annCut_small {a A : ℝ} (ha : 0 < a) {p : E d} (hp : ‖p‖ ≤ a / 2) : annCut a A p = 0 := by
  unfold annCut
  have : 2 * ‖p‖ / a - 1 ≤ 0 := by rw [sub_nonpos, div_le_one ha]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one, zero_mul]

lemma annCut_large {a A : ℝ} (hA : 0 < A) {p : E d} (hp : 2 * A ≤ ‖p‖) : annCut a A p = 0 := by
  unfold annCut
  have : 2 - ‖p‖ / A ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hA]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one, mul_zero]

lemma annCut_one {a A : ℝ} (ha : 0 < a) (hA : 0 < A) {p : E d} (h1 : a ≤ ‖p‖) (h2 : ‖p‖ ≤ A) :
    annCut a A p = 1 := by
  unfold annCut
  have e1 : 1 ≤ 2 * ‖p‖ / a - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith
  have e2 : 1 ≤ 2 - ‖p‖ / A := by
    have : ‖p‖ / A ≤ 1 := by rw [div_le_one hA]; exact h2
    linarith
  rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left e1, min_eq_left e2,
    one_mul]

/-- `0 ≤ 1 - χ ≤ 1_{|p|<a ∨ A<|p|}`. -/
lemma one_sub_annCut_le {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (p : E d) :
    1 - annCut a A p ≤ if ‖p‖ < a ∨ A < ‖p‖ then 1 else 0 := by
  split_ifs with h
  · linarith [annCut_nonneg a A p]
  · push_neg at h
    rw [annCut_one ha hA h.1 h.2, sub_self]

lemma one_sub_cos_le_min' (x : ℝ) {y : ℝ} (hy : |x| ≤ 2 * π * y) :
    1 - Real.cos x ≤ (2 + 2 * π ^ 2) * min 1 (y ^ 2) := by
  rcases le_total 1 (y ^ 2) with h | h
  · rw [min_eq_left h]; nlinarith [Real.neg_one_le_cos x, Real.pi_pos]
  · rw [min_eq_right h]
    have h1 : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    have h2 : x ^ 2 ≤ (2 * π * y) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith [sq_nonneg y, Real.pi_pos]

/-- Majorant bound for the continuum integrand on the parameter set. -/
lemma abs_contIntegrand_le (ξ : ℝ) {e u v : E d} (he : ‖e‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (p : E d) : |contIntegrand d ξ e u v p| ≤ 4 * (1 + π ^ 2) * majorant d ξ p := by
  unfold contIntegrand majorant
  have hw0 : 0 ≤ ‖p‖ ^ (-((d : ℝ) + ξ)) := Real.rpow_nonneg (norm_nonneg _) _
  have hc0 : 0 ≤ 1 - Real.cos (2 * π * ⟪p, e⟫) := by linarith [Real.cos_le_one (2 * π * ⟪p, e⟫)]
  have hc1 : 1 - Real.cos (2 * π * ⟪p, e⟫) ≤ (2 + 2 * π ^ 2) * min 1 (‖p‖ ^ 2) := by
    refine one_sub_cos_le_min' _ ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    gcongr
    exact (abs_real_inner_le_norm p e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hP : |⟪u, v⟫ - ⟪p, u⟫ * ⟪p, v⟫ / ‖p‖ ^ 2| ≤ 2 := by
    have h1 : |⟪u, v⟫| ≤ 1 := (abs_real_inner_le_norm u v).trans
      (mul_le_one₀ hu (norm_nonneg _) hv)
    have h2 : |⟪p, u⟫ * ⟪p, v⟫ / ‖p‖ ^ 2| ≤ 1 := by
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      have hp2 : 0 < ‖p‖ ^ 2 := by positivity
      rw [abs_div, abs_mul, abs_of_pos hp2, div_le_one hp2]
      have a1 := (abs_real_inner_le_norm p u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
      have a2 := (abs_real_inner_le_norm p v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
      calc |⟪p, u⟫| * |⟪p, v⟫| ≤ ‖p‖ * ‖p‖ := mul_le_mul a1 a2 (abs_nonneg _) (norm_nonneg _)
        _ = ‖p‖ ^ 2 := by ring
    calc _ ≤ |⟪u, v⟫| + |⟪p, u⟫ * ⟪p, v⟫ / ‖p‖ ^ 2| := abs_sub _ _
      _ ≤ 2 := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hc0]
  calc ‖p‖ ^ (-((d : ℝ) + ξ)) * (1 - Real.cos (2 * π * ⟪p, e⟫)) *
        |⟪u, v⟫ - ⟪p, u⟫ * ⟪p, v⟫ / ‖p‖ ^ 2|
      ≤ ‖p‖ ^ (-((d : ℝ) + ξ)) * ((2 + 2 * π ^ 2) * min 1 (‖p‖ ^ 2)) * 2 := by gcongr
    _ = _ := by ring

/-- Joint continuity of the cut-off integrand in `((e,u,v), p)`. -/
lemma continuous_cutIntegrand (ξ : ℝ) {a A : ℝ} (ha : 0 < a) :
    Continuous (fun x : ((E d) × (E d) × (E d)) × (E d) =>
      contIntegrand d ξ x.1.1 x.1.2.1 x.1.2.2 x.2 * annCut a A x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ, p⟩
  rcases eq_or_ne p 0 with rfl | hp
  · -- locally zero
    have hev : (fun x : ((E d) × (E d) × (E d)) × (E d) =>
        contIntegrand d ξ x.1.1 x.1.2.1 x.1.2.2 x.2 * annCut a A x.2) =ᶠ[𝓝 (θ, 0)]
        fun _ => 0 := by
      have : {x : ((E d) × (E d) × (E d)) × (E d) | ‖x.2‖ < a / 2} ∈ 𝓝 (θ, 0) := by
        refine (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds ?_
        show ‖(0 : E d)‖ < a / 2
        rw [norm_zero]; positivity
      filter_upwards [this] with x hx
      rw [annCut_small ha hx.le, mul_zero]
    exact continuousAt_const.congr hev.symm
  · have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    unfold contIntegrand
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
      ((continuous_annCut a A).continuousAt.comp continuous_snd.continuousAt)
    · exact (continuous_norm.comp continuous_snd).continuousAt.rpow_const (Or.inl hpn)
    · fun_prop
    · refine ContinuousAt.sub (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      simpa using hpn

/-- The paired covariance as a lattice sum of rescaled continuum integrands:
`r^{-ξ}⟨u, S_w(re)v⟩ = ∑_k r^d · 2·contIntegrand(e,u,v; rk)`. -/
lemma pair_covS_eq_tsum (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) {r : ℝ} (hr : 0 < r)
    (e u v : E d) :
    HasSum (fun k : Fin d → ℤ => r ^ d * (2 * contIntegrand d ξ e u v (r • freqVec k)))
      (r ^ (-ξ) * ⟪u, covS (rieszWeight d ξ) (r • e) v⟫) := by
  obtain ⟨C, -, hC⟩ := covariance_norm hd hξ0 hξ2
  have hs := (hC (r • e)).2.1
  set L : ((E d) →L[ℝ] (E d)) →L[ℝ] ℝ :=
    (r ^ (-ξ)) • (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (E d) v)
  have hsum := (hs.of_norm.hasSum).mapL L
  have hL : ∀ T : (E d) →L[ℝ] (E d), L T = r ^ (-ξ) * ⟪u, T v⟫ := fun T => by
    simp [L]
  unfold covS
  rw [← hL]
  convert hsum using 1
  funext k
  simp only [Function.comp_apply, hL, covTerm, ContinuousLinearMap.smul_apply, inner_smul_right,
    projPerp_apply, inner_sub_right, rieszWeight, contIntegrand]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, inner_smul_left, conj_trivial]
  rcases eq_or_ne (freqVec k) 0 with hk | hk
  · simp [hk]
  have hkn : 0 < ‖freqVec k‖ := norm_pos_iff.mpr hk
  rw [Real.mul_rpow hr.le hkn.le]
  have hrr : r ^ d * r ^ (-((d : ℝ) + ξ)) = r ^ (-ξ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; ring
  have hk2 : ‖freqVec k‖ ^ 2 ≠ 0 := by positivity
  have hr2 : r ^ 2 ≠ 0 := by positivity
  rw [real_inner_comm (freqVec k) u]
  field_simp
  rw [hrr]
  ring

end RieszPoincare.Providers.TorusPair
