module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.LSI.Entropy

/-!
# Sup bound on the circle

For `a : 𝕋 → ℝ` whose lift `s ↦ a ↑s` has bounded measurable derivative `s ↦ a' ↑s`:
`(a t - ∫ a)² ≤ ∫ a'²` for every `t`, all integrals with respect to `haarAddCircle`.
Namespace `UniformLSI.Lib.LSI`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.LSI

theorem intervalIntegrable_of_bdd {g : ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (x y : ℝ) : IntervalIntegrable g volume x y := by
  have : ∀ u v : ℝ, IntegrableOn g (Set.Ioc u v) volume := fun u v =>
    Measure.integrableOn_of_bounded (M := B) (by simp) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hB r)
  exact ⟨this x y, this y x⟩

theorem circle_sup_bound (a a' : UnitAddCircle → ℝ) (ha'm : Measurable a') {B : ℝ}
    (ha'b : ∀ t, |a' t| ≤ B)
    (hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => a (s : UnitAddCircle)) (a' (τ : UnitAddCircle)) τ)
    (t : UnitAddCircle) :
    (a t - ∫ y, a y ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)) ^ 2 ≤
      ∫ y, a' y ^ 2 ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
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
  have hD : ∫ y, a' y ^ 2 ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      ∫ r in s..s + 1, Φ' r ^ 2 := by
    rw [← Poincare.volume_unitAddCircle]
    exact (UnitAddCircle.intervalIntegral_preimage s (fun b => a' b ^ 2)).symm
  rw [hm, hD]
  set L := ∫ r in s..s + 1, |Φ' r| with hL
  have hs1 : s ≤ s + 1 := by linarith
  have habs_i : IntervalIntegrable (fun r => |Φ' r|) volume s (s + 1) := (hii s (s + 1)).abs
  -- (i) pointwise oscillation bound
  have hosc : ∀ r ∈ Set.Ioc s (s + 1), |Φ r - Φ s| ≤ L := by
    intro r hr
    have hftc : ∫ u in s..r, Φ' u = Φ r - Φ s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hii s r)
    rw [← hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs hr.1.le).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hr.1.le hr.2
      (Filter.Eventually.of_forall fun u => abs_nonneg _) habs_i
  -- (ii) the mean
  have hΦi : IntervalIntegrable Φ volume s (s + 1) := hΦc.intervalIntegrable _ _
  have hdiff : Φ s - ∫ r in s..s + 1, Φ r = ∫ r in s..s + 1, (Φ s - Φ r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hΦi]
    simp
  have hLb : |Φ s - ∫ r in s..s + 1, Φ r| ≤ L := by
    rw [hdiff]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + 1)
      (f := fun r => Φ s - Φ r) (C := L) (fun r hr => by
        rw [Set.uIoc_of_le hs1] at hr
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hosc r hr)
    simpa [Real.norm_eq_abs] using this
  -- (iii) Cauchy-Schwarz on the unit interval
  have hg2i : IntervalIntegrable (fun r => Φ' r ^ 2) volume s (s + 1) :=
    intervalIntegrable_of_bdd (hΦ'm.pow_const 2) (B := B ^ 2) (fun r => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΦ'b r) 2) s (s + 1)
  have hCS : L ^ 2 ≤ ∫ r in s..s + 1, Φ' r ^ 2 := by
    have hnn : 0 ≤ ∫ r in s..s + 1, (|Φ' r| - L) ^ 2 :=
      intervalIntegral.integral_nonneg hs1 fun r _ => sq_nonneg _
    have hexp : (fun r => (|Φ' r| - L) ^ 2) = fun r => Φ' r ^ 2 - 2 * L * |Φ' r| + L ^ 2 := by
      funext r; rw [sub_sq, sq_abs]; ring
    rw [hexp] at hnn
    have i1 : IntervalIntegrable (fun r => Φ' r ^ 2 - 2 * L * |Φ' r|) volume s (s + 1) :=
      hg2i.sub (habs_i.const_mul _)
    rw [intervalIntegral.integral_add i1 intervalIntegrable_const,
      intervalIntegral.integral_sub hg2i (habs_i.const_mul _),
      intervalIntegral.integral_const_mul] at hnn
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hnn
    rw [← hL] at hnn
    nlinarith
  calc (Φ s - ∫ r in s..s + 1, Φ r) ^ 2 = |Φ s - ∫ r in s..s + 1, Φ r| ^ 2 := (sq_abs _).symm
    _ ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hLb 2
    _ ≤ _ := hCS

end UniformLSI.Lib.LSI
