module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.LSI.CircleSup

/-!
# `L¹` oscillation bound on the circle

For `a : 𝕋 → ℝ` whose lift `s ↦ a ↑s` has bounded measurable derivative `s ↦ a' ↑s`:
`|a t - ∫ a| ≤ ∫ |a'|` for every `t` (integrals against `haarAddCircle`).
Namespace `UniformLSI.Lib.Sobolev`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Sobolev

open UniformLSI.Lib.LSI

theorem circle_osc_bound (a a' : UnitAddCircle → ℝ) (ha'm : Measurable a') {B : ℝ}
    (ha'b : ∀ t, |a' t| ≤ B)
    (hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => a (s : UnitAddCircle)) (a' (τ : UnitAddCircle)) τ)
    (t : UnitAddCircle) :
    |a t - ∫ y, a y ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)| ≤
      ∫ y, |a' y| ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  set Φ : ℝ → ℝ := fun r => a (r : UnitAddCircle) with hΦ
  set Φ' : ℝ → ℝ := fun r => a' (r : UnitAddCircle) with hΦ'
  have hcoe : Measurable fun r : ℝ => (r : UnitAddCircle) := (AddCircle.continuous_mk' 1).measurable
  have hΦ'm : Measurable Φ' := ha'm.comp hcoe
  have hΦ'b : ∀ r, |Φ' r| ≤ B := fun r => ha'b _
  have hii : ∀ x y, IntervalIntegrable Φ' volume x y := intervalIntegrable_of_bdd hΦ'm hΦ'b
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
  have hm : ∫ y, a y ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      ∫ r in s..s + 1, Φ r := by
    rw [← Poincare.volume_unitAddCircle]
    exact (UnitAddCircle.intervalIntegral_preimage s a).symm
  have hD : ∫ y, |a' y| ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      ∫ r in s..s + 1, |Φ' r| := by
    rw [← Poincare.volume_unitAddCircle]
    exact (UnitAddCircle.intervalIntegral_preimage s (fun b => |a' b|)).symm
  rw [hm, hD]
  have hs1 : s ≤ s + 1 := by linarith
  have habs_i : IntervalIntegrable (fun r => |Φ' r|) volume s (s + 1) := (hii s (s + 1)).abs
  have hosc : ∀ r ∈ Set.Ioc s (s + 1), |Φ r - Φ s| ≤ ∫ r in s..s + 1, |Φ' r| := by
    intro r hr
    have hftc : ∫ u in s..r, Φ' u = Φ r - Φ s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hii s r)
    rw [← hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs hr.1.le).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hr.1.le hr.2
      (Filter.Eventually.of_forall fun u => abs_nonneg _) habs_i
  have hΦi : IntervalIntegrable Φ volume s (s + 1) := hΦc.intervalIntegrable _ _
  have hdiff : Φ s - ∫ r in s..s + 1, Φ r = ∫ r in s..s + 1, (Φ s - Φ r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hΦi]
    simp
  show |Φ s - ∫ r in s..s + 1, Φ r| ≤ _
  rw [hdiff]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + 1)
    (f := fun r => Φ s - Φ r) (C := ∫ r in s..s + 1, |Φ' r|) (fun r hr => by
      rw [Set.uIoc_of_le hs1] at hr
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hosc r hr)
  simpa [Real.norm_eq_abs] using this

end UniformLSI.Lib.Sobolev
