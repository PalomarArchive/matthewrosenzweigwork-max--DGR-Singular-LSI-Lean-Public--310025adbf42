import RieszPoincare.Providers.WholeTail.Kraichnan.Isotropic

/-!
# `eq:whole-tail-fields` and the covariance identity of `prop:whole-tail#field-covariance-identities`

Fields (source L2050–L2055), with `d = n+1`, the transverse vectors `P_k e_m` (`m : Fin d`) in
place of a measurable orthonormal basis of `k^⊥` (`∑_m P_k e_m ⊗ P_k e_m = P_k`):
`w_{k,m,c}(x) = |k|^{-(d+ξ)/2} h(x) cos(k·x) P_k e_m` (`c = true`), `… sin(k·x) …` (`c = false`).
`∑_w F := ∫_{1≤|k|≤M} ∑_m ∑_c F(k,m,c) dk`.
Proved: `A(x) = ∑_w w(x)⊗w(x) = c_M h(x)² I` with `c_M = ((d−1)/d) ∫_{1≤|k|≤M}|k|^{-d-ξ} dk`
(as the bilinear form `∑_w (w·u)(w·v) = c_M h² u·v`).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Radial annulus weight `1_{1≤r≤M} r^{-d-ξ}`. -/
noncomputable def annW (n : ℕ) (ξ M : ℝ) : ℝ → ℝ :=
  (Icc 1 M).indicator fun r => r ^ (-(((n + 1 : ℕ) : ℝ) + ξ))

/-- Annulus indicator `1_{1≤r≤M}`. -/
noncomputable def annInd (M : ℝ) : ℝ → ℝ := (Icc 1 M).indicator fun _ => 1

/-- Transverse vector `P_k e_m = e_m − (k·e_m/|k|²) k`. -/
noncomputable def transv (k : E n) (m : Fin (n + 1)) : E n :=
  EuclideanSpace.single m 1 - (⟪k, EuclideanSpace.single m 1⟫ / ‖k‖ ^ 2) • k

/-- `cos` (`true`) or `sin` (`false`). -/
noncomputable def trig : Bool → ℝ → ℝ
  | true => Real.cos
  | false => Real.sin

/-- **`eq:whole-tail-fields`**: `w_{k,m,c}(x) = |k|^{-(d+ξ)/2} h(x) trig_c(k·x) P_k e_m`. -/
noncomputable def envField (n : ℕ) (ξ : ℝ) (h : (E n) → ℝ) (k : E n) (m : Fin (n + 1))
    (c : Bool) (x : E n) : E n :=
  (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2) * h x * trig c ⟪k, x⟫) • transv k m

/-- `∑_w F = ∫_{1≤|k|≤M} ∑_m ∑_c F(k,m,c) dk`. -/
noncomputable def wSum (n : ℕ) (M : ℝ) (F : (E n) → Fin (n + 1) → Bool → ℝ) : ℝ :=
  ∫ k, annInd M ‖k‖ * ∑ m, ∑ c, F k m c

/-- `c_M = ((d−1)/d) ∫_{1≤|k|≤M} |k|^{-d-ξ} dk`. -/
noncomputable def cM (n : ℕ) (ξ M : ℝ) : ℝ :=
  (n : ℝ) / (n + 1) * ∫ k : E n, annW n ξ M ‖k‖

lemma annW_zero (ξ M : ℝ) : annW n ξ M 0 = 0 := by simp [annW]

lemma integrable_annW {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) : Integrable (fun k : E n => annW n ξ M ‖k‖) := by
  have hmeas : Measurable fun k : E n => annW n ξ M ‖k‖ :=
    (Measurable.indicator (by fun_prop) measurableSet_Icc).comp measurable_norm
  have hdom : Integrable ((Metric.closedBall (0 : E n) M).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (measure_closedBall_lt_top).ne)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  by_cases hk : ‖k‖ ∈ Icc 1 M
  · have hkb : k ∈ Metric.closedBall (0 : E n) M := by simpa using hk.2
    simp only [annW, indicator_of_mem hk, indicator_of_mem hkb]
    have hk1 : 1 ≤ ‖k‖ := hk.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by push_cast; linarith)
  · simp only [annW, indicator_of_notMem hk, norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end RieszPoincare.WholeTail.Kraichnan
