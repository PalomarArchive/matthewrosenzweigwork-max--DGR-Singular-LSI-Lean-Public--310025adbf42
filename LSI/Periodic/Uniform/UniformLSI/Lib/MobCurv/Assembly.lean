module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.MobCurv.Scales
public import UniformLSI.Lib.MobCurv.PairHess
public import UniformLSI.Lib.Mobile.CoverNorm
public import UniformLSI.Lib.Mobile.CoverBlock
public import UniformLSI.Lib.Calculus.CoverProj

/-!
# Quadratic-form properties of the mobile matrix
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel
open Matrix

noncomputable section

open Classical in
/-- diagonal part of the matrix -/
def diagMat (d m : ℕ) (M : ℝ) (q : Fin m → Torus d → ℝ) (X : Config d m) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  fun I J => if I = J then M / q I.1 (X I.1) else 0

/-- off-diagonal part of the matrix (finite sum over the scales in use) -/
def offMat (d m : ℕ) (b : Torus d → ℝ) (L α : ℝ) (ε : ℝ≥0) (q : Fin m → Torus d → ℝ)
    (X : Config d m) : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  fun I J => (q I.1 (X I.1) * q J.1 (X J.1))⁻¹ *
    ∑ k ∈ scaleSet d m ε, wk d m α k * Eell d m b (mcScale k) L (coverRep X) I J

open Classical in
theorem mcBq_eq (d m : ℕ) (b : Torus d → ℝ) (L M α : ℝ) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (q : Fin m → Torus d → ℝ) (X : Config d m) :
    mcBq d m b L M α ε q X = diagMat d m M q X + offMat d m b L α ε q X := by
  funext I J
  simp only [mcBq, Matrix.add_apply, diagMat, offMat]
  have e := tsum_scale (d := d) (m := m) hε
    (fun k => ((m : ℝ) ^ (1 / (d : ℝ)) * mcScale k) ^ α * Eell d m b (mcScale k) L (coverRep X) I J)
  by_cases h1 : I.1 = J.1
  · have h0 : ∀ k, Eell d m b (mcScale k) L (coverRep X) I J = 0 := fun k => by simp [Eell, h1]
    by_cases h2 : I.2 = J.2
    · have hIJ : I = J := Prod.ext h1 h2
      subst hIJ
      simp [h0]
    · have hIJ : I ≠ J := fun h => h2 (congrArg Prod.snd h)
      simp [h1, h2, hIJ, h0]
  · have hIJ : I ≠ J := fun h => h1 (congrArg Prod.fst h)
    simp only [h1, hIJ, ite_false, zero_add]
    rw [e]
    rfl

theorem quad_diag (d m : ℕ) (M : ℝ) (q : Fin m → Torus d → ℝ) (X : Config d m)
    (ξ : Fin m × Fin d → ℝ) :
    ξ ⬝ᵥ (diagMat d m M q X) *ᵥ ξ = ∑ I, M / q I.1 (X I.1) * ξ I ^ 2 := by
  classical
  simp only [dotProduct, mulVec, diagMat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  exact Finset.sum_congr rfl fun I _ => by ring

theorem quad_off (d m : ℕ) (b : Torus d → ℝ) (L α : ℝ) (ε : ℝ≥0) (q : Fin m → Torus d → ℝ)
    (X : Config d m) (hq : ∀ i, q i (X i) ≠ 0) (ξ : Fin m × Fin d → ℝ) :
    ξ ⬝ᵥ (offMat d m b L α ε q X) *ᵥ ξ = ∑ k ∈ scaleSet d m ε, wk d m α k *
      ((fun I => ξ I / q I.1 (X I.1)) ⬝ᵥ (Eell d m b (mcScale k) L (coverRep X)) *ᵥ
        (fun I => ξ I / q I.1 (X I.1))) := by
  have e1 : ∀ I J : Fin m × Fin d, ξ I * (offMat d m b L α ε q X I J * ξ J) =
      ∑ k ∈ scaleSet d m ε, wk d m α k * ((ξ I / q I.1 (X I.1)) *
        (Eell d m b (mcScale k) L (coverRep X) I J * (ξ J / q J.1 (X J.1)))) := by
    intro I J
    unfold offMat
    have hI := hq I.1
    have hJ := hq J.1
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have e2 : ξ ⬝ᵥ (offMat d m b L α ε q X) *ᵥ ξ = ∑ I, ∑ J, ξ I * (offMat d m b L α ε q X I J * ξ J) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [e2]
  simp_rw [e1]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [sum_comm3]

theorem off_quad_bound {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {α : ℝ}
    (hα : 0 < α) {qlo : ℝ} (hqlo : 0 < qlo) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ (L : ℝ), 1 ≤ L → ∀ (m : ℕ) (ε : ℝ≥0), 0 < (ε : ℝ) →
      ∀ (q : Fin m → Torus d → ℝ) (X : Config d m), (∀ i, qlo ≤ q i (X i)) →
        ∀ ξ : Fin m × Fin d → ℝ,
          |ξ ⬝ᵥ (offMat d m b L α ε q X) *ᵥ ξ| ≤ K0 * (ξ ⬝ᵥ ξ) := by
  obtain ⟨CE, hCE0, hCE⟩ := Eell_norm_bound d hb
  have hr1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hCα : 0 ≤ (1 - (1 / 2 : ℝ) ^ α)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨(1 - (1 / 2 : ℝ) ^ α)⁻¹ * CE / qlo ^ 2, div_nonneg (mul_nonneg hCα hCE0) (by positivity), fun L hL m ε hε q X hq ξ => ?_⟩
  have hq0 : ∀ i, q i (X i) ≠ 0 := fun i => (lt_of_lt_of_le hqlo (hq i)).ne'
  rw [quad_off d m b L α ε q X hq0 ξ]
  set ζ : Fin m × Fin d → ℝ := fun I => ξ I / q I.1 (X I.1) with hζ
  have hζζ : ζ ⬝ᵥ ζ ≤ (ξ ⬝ᵥ ξ) / qlo ^ 2 := by
    simp only [dotProduct]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun I _ => ?_
    simp only [hζ]
    have h1 : qlo ≤ q I.1 (X I.1) := hq I.1
    have hq' : 0 < q I.1 (X I.1) := lt_of_lt_of_le hqlo h1
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hq' hq') (by positivity)]
    have : qlo ^ 2 ≤ q I.1 (X I.1) * q I.1 (X I.1) := by nlinarith
    nlinarith [mul_self_nonneg (ξ I)]
  have hζ0 : 0 ≤ ζ ⬝ᵥ ζ := Finset.sum_nonneg fun I _ => mul_self_nonneg _
  calc |∑ k ∈ scaleSet d m ε, wk d m α k * (ζ ⬝ᵥ (Eell d m b (mcScale k) L (coverRep X)) *ᵥ ζ)|
      ≤ ∑ k ∈ scaleSet d m ε, |wk d m α k * (ζ ⬝ᵥ (Eell d m b (mcScale k) L (coverRep X)) *ᵥ ζ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ scaleSet d m ε, wk d m α k * (CE * (ζ ⬝ᵥ ζ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_of_nonneg (wk_nonneg d m α k)]
        exact mul_le_mul_of_nonneg_left (hCE m (mcScale k) L (mcScale_pos k) (mcScale_le_quarter k)
          hL (coverRep X) ζ) (wk_nonneg d m α k)
    _ = (∑ k ∈ scaleSet d m ε, wk d m α k) * (CE * (ζ ⬝ᵥ ζ)) := by rw [Finset.sum_mul]
    _ ≤ (1 - (1 / 2 : ℝ) ^ α)⁻¹ * (CE * (ζ ⬝ᵥ ζ)) :=
        mul_le_mul_of_nonneg_right (sum_wk_le hα d m _ fun k hk => mx_le_one ((mem_scaleSet hε).1 hk))
          (mul_nonneg hCE0 hζ0)
    _ ≤ (1 - (1 / 2 : ℝ) ^ α)⁻¹ * (CE * ((ξ ⬝ᵥ ξ) / qlo ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hζζ hCE0) hCα
    _ = (1 - (1 / 2 : ℝ) ^ α)⁻¹ * CE / qlo ^ 2 * (ξ ⬝ᵥ ξ) := by ring

theorem diag_quad_bounds (d m : ℕ) {M qlo qhi : ℝ} (hM : 0 ≤ M) (hqlo : 0 < qlo)
    (q : Fin m → Torus d → ℝ) (X : Config d m)
    (hq : ∀ i, qlo ≤ q i (X i) ∧ q i (X i) ≤ qhi) (ξ : Fin m × Fin d → ℝ) :
    M / qhi * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (diagMat d m M q X) *ᵥ ξ ∧
      ξ ⬝ᵥ (diagMat d m M q X) *ᵥ ξ ≤ M / qlo * (ξ ⬝ᵥ ξ) := by
  rw [quad_diag]
  have hpos : ∀ I : Fin m × Fin d, 0 < q I.1 (X I.1) := fun I => lt_of_lt_of_le hqlo (hq I.1).1
  simp only [dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun I _ => ?_, Finset.sum_le_sum fun I _ => ?_⟩
  · have : M / qhi ≤ M / q I.1 (X I.1) :=
      div_le_div_of_nonneg_left hM (hpos I) (hq I.1).2
    nlinarith [mul_self_nonneg (ξ I)]
  · have : M / q I.1 (X I.1) ≤ M / qlo :=
      div_le_div_of_nonneg_left hM hqlo (hq I.1).1
    nlinarith [mul_self_nonneg (ξ I)]

theorem mcBq_symm {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ) (L M α : ℝ)
    (hL : 1 ≤ L) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (q : Fin m → Torus d → ℝ) (X : Config d m) :
    (mcBq d m b L M α ε q X).transpose = mcBq d m b L M α ε q X := by
  classical
  rw [mcBq_eq d m b L M α ε hε q X]
  funext I J
  simp only [Matrix.transpose_apply, Matrix.add_apply, diagMat, offMat]
  have h1 : (if J = I then M / q J.1 (X J.1) else 0) = (if I = J then M / q I.1 (X I.1) else 0) := by
    by_cases h : I = J
    · subst h; rfl
    · have h' : J ≠ I := fun e => h e.symm
      simp [h, h']
  rw [h1]
  congr 1
  rw [mul_comm (q J.1 (X J.1)) (q I.1 (X I.1))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := Eell_symm hb m (mcScale_pos k) (mcScale_le_quarter k) hL (coverRep X)
  have := congrFun (congrFun hs I) J
  simp only [Matrix.transpose_apply] at this
  rw [this]

theorem mcBq_diag_block (d m : ℕ) (b : Torus d → ℝ) (L M α : ℝ) (ε : ℝ≥0)
    (q : Fin m → Torus d → ℝ) (X : Config d m) (i : Fin m) (p p' : Fin d) :
    mcBq d m b L M α ε q X (i, p) (i, p') = if p = p' then M / q i (X i) else 0 := by
  simp [mcBq]

theorem mcBq_quad {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {α : ℝ}
    (hα : 0 < α) {qlo qhi : ℝ} (hqlo : 0 < qlo) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ (L M : ℝ), 1 ≤ L → M0 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (ε : ℝ≥0), 0 < (ε : ℝ) → ∀ q : Fin m → Torus d → ℝ,
        MeasRef m qlo qhi q → ∀ X (ξ : Fin m × Fin d → ℝ),
          0 ≤ ξ ⬝ᵥ (mcBq d m b L M α ε q X) *ᵥ ξ ∧
          ξ ⬝ᵥ (mcBq d m b L M α ε q X) *ᵥ ξ ≤ C * (ξ ⬝ᵥ ξ) := by
  obtain ⟨K0, hK0, hK⟩ := off_quad_bound hb hα hqlo
  by_cases hqhi : 0 < qhi
  swap
  · -- vacuous: the references cannot exist when `m ≥ 1`; the case `m = 0` is trivial
    refine ⟨0, le_rfl, fun L M hL hM => ⟨0, le_rfl, fun m ε hε q hq X ξ => ?_⟩⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have : ξ ⬝ᵥ (mcBq d 0 b L M α ε q X) *ᵥ ξ = 0 := by
        simp [dotProduct]
      rw [this]; simp [dotProduct]
    · exfalso
      have := (hq.2 ⟨0, hm⟩ (X ⟨0, hm⟩))
      linarith [this.1, this.2]
  refine ⟨qhi * K0, mul_nonneg hqhi.le hK0, fun L M hL hM => ?_⟩
  have hM0 : 0 ≤ M := le_trans (mul_nonneg hqhi.le hK0) hM
  refine ⟨M / qlo + K0, add_nonneg (div_nonneg hM0 hqlo.le) hK0, fun m ε hε q hq X ξ => ?_⟩
  have hqX : ∀ i, qlo ≤ q i (X i) ∧ q i (X i) ≤ qhi := fun i => hq.2 i (X i)
  rw [mcBq_eq d m b L M α ε hε q X, Matrix.add_mulVec, dotProduct_add]
  obtain ⟨hd1, hd2⟩ := diag_quad_bounds d m hM0 hqlo q X hqX ξ
  have ho := hK L hL m ε hε q X (fun i => (hqX i).1) ξ
  have hξ0 : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun I _ => mul_self_nonneg _
  rw [abs_le] at ho
  refine ⟨?_, ?_⟩
  · have : K0 ≤ M / qhi := by
      rw [le_div_iff₀ hqhi]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this hξ0]
  · nlinarith

theorem Eell_coverRep_measurable {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hL : 1 ≤ L) (I J : Fin m × Fin d) :
    Measurable fun X : Config d m => Eell d m b ℓ L (coverRep X) I J := by
  have hc : Continuous fun y : Cover d m => Eell d m b ℓ L y I J :=
    (continuous_apply J).comp ((continuous_apply I).comp (Eell_continuous hb m hℓ hℓ1 hL))
  exact hc.measurable.comp UniformLSI.Lib.Calculus.measurable_coverRep

theorem mcBq_measurable {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    (L M α : ℝ) (hL : 1 ≤ L) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (q : Fin m → Torus d → ℝ)
    (hq : ∀ i, Measurable (q i)) (I J : Fin m × Fin d) :
    Measurable fun X : Config d m => mcBq d m b L M α ε q X I J := by
  classical
  have e : (fun X : Config d m => mcBq d m b L M α ε q X I J) = fun X =>
      (if I = J then M / q I.1 (X I.1) else 0) +
        (q I.1 (X I.1) * q J.1 (X J.1))⁻¹ *
          ∑ k ∈ scaleSet d m ε, wk d m α k * Eell d m b (mcScale k) L (coverRep X) I J := by
    funext X
    rw [mcBq_eq d m b L M α ε hε q X]
    rfl
  rw [e]
  have hqI : Measurable fun X : Config d m => q I.1 (X I.1) := (hq I.1).comp (measurable_pi_apply _)
  have hqJ : Measurable fun X : Config d m => q J.1 (X J.1) := (hq J.1).comp (measurable_pi_apply _)
  refine Measurable.add ?_ (Measurable.mul (hqI.mul hqJ).inv
    (Finset.measurable_sum _ fun k _ => measurable_const.mul
      (Eell_coverRep_measurable hb m (mcScale_pos k) (mcScale_le_quarter k) hL I J)))
  by_cases h : I = J
  · subst h
    simp only [ite_true]
    exact measurable_const.div hqI
  · simp only [h, ite_false]
    exact measurable_const

end

end UniformLSI.Lib.MobCurv
