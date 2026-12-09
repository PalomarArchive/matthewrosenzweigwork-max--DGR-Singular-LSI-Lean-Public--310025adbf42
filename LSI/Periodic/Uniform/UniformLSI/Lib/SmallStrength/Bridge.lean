module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Cov2

/-!
# Bridge between the frozen pinned law and the general Gibbs law, and `covariance_bound`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ}

theorem pairEnergy_eq_peS {k : ℕ} {v : Torus d → ℝ} (hve : ∀ x, v (-x) = v x) (X : Config d k) :
    pairEnergy v X = peS v Finset.univ X := by
  unfold peS pairEnergy
  have h1 : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, v (X i - X j) =
      ∑ j, (if i < j then v (X i - X j) else 0) + ∑ j, (if j < i then v (X i - X j) else 0) := by
    intro i
    rw [← Finset.sum_add_distrib, ← Finset.filter_ne' Finset.univ i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne, not_lt.mpr h.le]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin k, ∑ j, (if j < i then v (X i - X j) else 0) =
      ∑ i : Fin k, ∑ j, (if i < j then v (X i - X j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [h, ite_true]; rw [← hve, neg_sub]
    · simp [h]
  rw [h2]; ring

/-- the Gibbs data of a pinned law -/
def pinData {k J : ℕ} (v : Torus d → ℝ) (γ : Fin J → ℝ) (pin : Fin J → Torus d)
    (q : Fin k → Torus d → ℝ) : Data d (Fin k) :=
  ⟨v, fun u => ∑ l, γ l * v (u - pin l), q, Finset.univ⟩

theorem pinnedWeight_eq_wt {k J : ℕ} {v : Torus d → ℝ} (hve : ∀ x, v (-x) = v x) (γ : Fin J → ℝ)
    (pin : Fin J → Torus d) (q : Fin k → Torus d → ℝ) (X : Config d k) :
    pinnedWeight v γ pin q X = wt (pinData v γ pin q) X := by
  unfold pinnedWeight wt pinData pinEnergy
  rw [pairEnergy_eq_peS hve]

theorem pinnedLaw_eq_Qm {k J : ℕ} {v : Torus d → ℝ} (hve : ∀ x, v (-x) = v x) (γ : Fin J → ℝ)
    (pin : Fin J → Torus d) (q : Fin k → Torus d → ℝ) :
    pinnedLaw v γ pin q = Qm (pinData v γ pin q) := by
  have : pinnedMeasure v γ pin q =
      (μι d (Fin k)).withDensity (fun Z => ENNReal.ofReal (wt (pinData v γ pin q) Z)) := by
    unfold pinnedMeasure configHaar
    simp only [pinnedWeight_eq_wt hve]
  unfold pinnedLaw Qm
  rw [this]

theorem pinData_ok {k J : ℕ} {v : Torus d → ℝ} (hv : VOk v) {M : ℝ} (γ : Fin J → ℝ)
    (hγ : ∀ l, 0 ≤ γ l) (pin : Fin J → Torus d) (q : Fin k → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x) (hqM : ∀ i x, q i x ≤ M)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) : (pinData v γ pin q).Ok M where
  vm := hv.vm
  v0 := hv.v0
  ve := hv.ve
  vi := hv.vi
  φm := by
    show Measurable fun u => ∑ l, γ l * v (u - pin l)
    exact Finset.measurable_sum _ fun l _ =>
      (hv.vm.comp (measurable_id.sub measurable_const)).const_mul _
  φ0 := fun x => by
    show 0 ≤ ∑ l, γ l * v (x - pin l)
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hγ l) (hv.v0 _)
  φi := by
    show Integrable (fun u => ∑ l, γ l * v (u - pin l)) _
    exact integrable_finsetSum _ fun l _ => (hv.vi.comp_sub_right (pin l)).const_mul _
  qm := hqm
  q0 := hq0
  qM := hqM
  q1 := hq1

theorem integral_pinData_φ {k J : ℕ} {v : Torus d → ℝ} (hv : VOk v) (γ : Fin J → ℝ)
    (pin : Fin J → Torus d) (q : Fin k → Torus d → ℝ) :
    ∫ x, (pinData v γ pin q).φ x ∂torusHaar d = (∑ l, γ l) * a₁ v := by
  show ∫ x, ∑ l, γ l * v (x - pin l) ∂torusHaar d = _
  rw [integral_finsetSum _ fun l _ => (hv.vi.comp_sub_right (pin l)).const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_sub_right_eq_self v (pin l)]; rfl

theorem pinnedLaw_isProbabilityMeasure {k J : ℕ} (v : Torus d → ℝ) (γ : Fin J → ℝ)
    (pin : Fin J → Torus d) (q : Fin k → Torus d → ℝ) (hvm : Measurable v) (hv0 : ∀ x, 0 ≤ v x)
    (hve : ∀ x, v (-x) = v x) (hvi : Integrable v (torusHaar d))
    (hγ : ∀ l, 0 ≤ γ l) (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (hqb : ∀ i, ∃ M, ∀ x, q i x ≤ M) :
    IsProbabilityMeasure (pinnedLaw v γ pin q) := by
  rw [pinnedLaw_eq_Qm hve]
  choose Mf hMf using hqb
  have hok := pinData_ok ⟨hvm, hv0, hve, hvi⟩ (M := ∑ i, |Mf i|) γ hγ pin q hqm hq0
    (fun i x => (hMf i x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Mf i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))))
    hq1
  exact Qm_isProb hok

end

end UniformLSI.Lib.SmallStrength
