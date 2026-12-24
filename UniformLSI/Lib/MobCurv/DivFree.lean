module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.MobCurv.Scales
public import UniformLSI.Lib.MobCurv.Assembly
public import UniformLSI.Lib.MobCurv.IBPShift

/-!
# Weak divergence-free property of the weighted mobile matrix
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile
  UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.Kernel
open Matrix

noncomputable section

theorem gradEntry_mul_C1 {d m : ℕ} {f g : Config d m → ℝ} (hf : ContDiff ℝ 1 (f ∘ coverProj))
    (hg : ContDiff ℝ 1 (g ∘ coverProj)) (X : Config d m) (c : Fin m × Fin d) :
    gradEntry (fun X => f X * g X) X c = f X * gradEntry g X c + gradEntry f X c * g X := by
  have hfd : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X) :=
    (hf.differentiable one_ne_zero) _
  have hgd : DifferentiableAt ℝ (g ∘ coverProj) (coverRep X) :=
    (hg.differentiable one_ne_zero) _
  have e : (fun X => f X * g X) ∘ coverProj = fun z => (f ∘ coverProj) z * (g ∘ coverProj) z := rfl
  unfold gradEntry
  rw [e, fderiv_fun_mul hfd hgd]
  simp [Function.comp_apply, coverProj_coverRep, mul_comm]

theorem cont_gradEntry_C1 {d m : ℕ} {f : Config d m → ℝ} (hf : ContDiff ℝ 1 (f ∘ coverProj))
    (c : Fin m × Fin d) : Continuous ((fun X => gradEntry f X c) ∘ coverProj) := by
  rw [comp_coverProj_gradEntry]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem ibp_C1 {d m : ℕ} (i : Fin m) (p : Fin d) (W : Config d m → ℝ) (hWm : Measurable W) (C : ℝ)
    (hWb : ∀ X, |W X| ≤ C)
    (hWi : ∀ X X' : Config d m, (∀ k, k ≠ i → X k = X' k) → W X = W X')
    (f : Config d m → ℝ) (hf : ContDiff ℝ 1 (f ∘ coverProj)) (φ : Config d m → ℝ)
    (hφ : IsSmoothTest φ) :
    ∫ X, W X * (f X * gradEntry φ X (i, p)) ∂configHaar d m =
      -∫ X, W X * (gradEntry f X (i, p) * φ X) ∂configHaar d m := by
  have hφ1 : ContDiff ℝ 1 (φ ∘ coverProj) := hφ.of_le (by simp)
  have hΨ : ContDiff ℝ 1 ((fun X => f X * φ X) ∘ coverProj) := hf.mul hφ1
  have h0 := weighted_ibp i p W hWm C hWb hWi (fun X => f X * φ X) hΨ
  simp_rw [gradEntry_mul_C1 hf hφ1, mul_add] at h0
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hWb fun _ => 0)
  obtain ⟨Kf, hKf⟩ := bound_of_cont (F := f) hf.continuous
  obtain ⟨Kg, hKg⟩ := bound_of_cont (F := fun X => gradEntry f X (i, p)) (cont_gradEntry_C1 hf _)
  obtain ⟨Kp, hKp⟩ := exists_bound_of_isSmoothTest hφ
  obtain ⟨Kd, hKd⟩ := exists_bound_of_isSmoothTest (isSmoothTest_gradEntry hφ (i, p))
  have mf := meas_of_cont (F := f) hf.continuous
  have mg := meas_of_cont (cont_gradEntry_C1 hf (i, p))
  have mp := measurable_of_isSmoothTest hφ
  have md := measurable_of_isSmoothTest (isSmoothTest_gradEntry hφ (i, p))
  have hKf0 : 0 ≤ Kf := le_trans (abs_nonneg _) (hKf fun _ => 0)
  have hKg0 : 0 ≤ Kg := le_trans (abs_nonneg _) (hKg fun _ => 0)
  have hKp0 : 0 ≤ Kp := le_trans (abs_nonneg _) (hKp fun _ => 0)
  have hKd0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hKd fun _ => 0)
  have i1 : Integrable (fun X => W X * (f X * gradEntry φ X (i, p))) (configHaar d m) :=
    integrable_of_bound (hWm.mul (mf.mul md)) (C := C * (Kf * Kd)) fun X => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hWb X) (mul_le_mul (hKf X) (hKd X) (abs_nonneg _) hKf0) (by positivity) hC0
  have i2 : Integrable (fun X => W X * (gradEntry f X (i, p) * φ X)) (configHaar d m) :=
    integrable_of_bound (hWm.mul (mg.mul mp)) (C := C * (Kg * Kp)) fun X => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hWb X) (mul_le_mul (hKg X) (hKp X) (abs_nonneg _) hKg0) (by positivity) hC0
  rw [integral_add i1 i2] at h0
  linarith

theorem integrable_dterm {d m : ℕ} (i : Fin m) (p : Fin d) (W : Config d m → ℝ)
    (hWm : Measurable W) (C : ℝ) (hWb : ∀ X, |W X| ≤ C) (f : Config d m → ℝ)
    (hf : ContDiff ℝ 1 (f ∘ coverProj)) (φ : Config d m → ℝ) (hφ : IsSmoothTest φ) :
    Integrable (fun X => W X * (gradEntry f X (i, p) * φ X)) (configHaar d m) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hWb fun _ => 0)
  obtain ⟨Kg, hKg⟩ := bound_of_cont (F := fun X => gradEntry f X (i, p)) (cont_gradEntry_C1 hf _)
  obtain ⟨Kp, hKp⟩ := exists_bound_of_isSmoothTest hφ
  have mg := meas_of_cont (cont_gradEntry_C1 hf (i, p))
  have mp := measurable_of_isSmoothTest hφ
  have hKg0 : 0 ≤ Kg := le_trans (abs_nonneg _) (hKg fun _ => 0)
  exact integrable_of_bound (hWm.mul (mg.mul mp)) (C := C * (Kg * Kp)) fun X => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hWb X) (mul_le_mul (hKg X) (hKp X) (abs_nonneg _) hKg0)
      (by positivity) hC0

theorem prodq_props {d m : ℕ} {qlo qhi : ℝ} (hqlo : 0 < qlo) (q : Fin m → Torus d → ℝ)
    (hq : MeasRef m qlo qhi q) (s : Finset (Fin m)) :
    Measurable (fun X : Config d m => ∏ k ∈ s, q k (X k)) ∧
      (∀ X : Config d m, |∏ k ∈ s, q k (X k)| ≤ qhi ^ s.card) ∧
      ∀ X X' : Config d m, ∀ i, i ∉ s → (∀ k, k ≠ i → X k = X' k) →
        ∏ k ∈ s, q k (X k) = ∏ k ∈ s, q k (X' k) := by
  refine ⟨Finset.measurable_prod _ fun k _ => (hq.1 k).comp (measurable_pi_apply k), fun X => ?_,
    fun X X' i hi h => Finset.prod_congr rfl fun k hk => by rw [h k (fun e => hi (e ▸ hk))]⟩
  rw [Finset.abs_prod]
  calc ∏ k ∈ s, |q k (X k)| ≤ ∏ k ∈ s, qhi :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => by
          have := hq.2 k (X k)
          rw [abs_of_pos (lt_of_lt_of_le hqlo this.1)]; exact this.2
    _ = qhi ^ s.card := by simp

open Classical in
theorem mcBq_off_entry (d m : ℕ) (b : Torus d → ℝ) (L M α : ℝ) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (q : Fin m → Torus d → ℝ) (X : Config d m) (I J : Fin m × Fin d) (h : I.1 ≠ J.1) :
    mcBq d m b L M α ε q X I J = (q I.1 (X I.1) * q J.1 (X J.1))⁻¹ *
      ∑ k ∈ scaleSet d m ε, wk d m α k * Eell d m b (mcScale k) L (coverRep X) I J := by
  have hIJ : I ≠ J := fun e => h (congrArg Prod.fst e)
  rw [mcBq_eq d m b L M α ε hε q X]
  simp [Matrix.add_apply, diagMat, offMat, hIJ]

theorem prod_div_two {d m : ℕ} (q : Fin m → Torus d → ℝ) (X : Config d m) (i j : Fin m)
    (hij : i ≠ j) (hi : q i (X i) ≠ 0) (hj : q j (X j) ≠ 0) :
    (∏ k, q k (X k)) * (q i (X i) * q j (X j))⁻¹ =
      ∏ k ∈ (Finset.univ.erase i).erase j, q k (X k) := by
  have h1 := Finset.mul_prod_erase Finset.univ (fun k => q k (X k)) (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k => q k (X k))
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
  rw [← h1, ← h2]
  field_simp

theorem mcBq_div_free {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    (L M α : ℝ) (hL : 1 ≤ L) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) {qlo qhi : ℝ} (hqlo : 0 < qlo)
    (q : Fin m → Torus d → ℝ) (hq : MeasRef m qlo qhi q) (φ : Config d m → ℝ)
    (hφ : IsSmoothTest φ) (c' : Fin m × Fin d) :
    ∑ c, ∫ X, (∏ i, q i (X i)) * mcBq d m b L M α ε q X c c' * gradEntry φ X c
      ∂configHaar d m = 0 := by
  classical
  obtain ⟨j, q'⟩ := c'
  have hqpos : ∀ k x, q k x ≠ 0 := fun k x => (lt_of_lt_of_le hqlo (hq.2 k x).1).ne'
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    obtain ⟨hm, hb', hi'⟩ := prodq_props hqlo q hq (Finset.univ.erase i)
    rw [Finset.sum_eq_single q']
    · have e : ∀ X : Config d m, (∏ k, q k (X k)) * mcBq d m b L M α ε q X (i, q') (i, q') *
          gradEntry φ X (i, q') =
          (M * ∏ k ∈ Finset.univ.erase i, q k (X k)) * gradEntry φ X (i, q') := by
        intro X
        rw [mcBq_diag_block]
        simp only [ite_true]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => q k (X k)) (Finset.mem_univ i)]
        field_simp [hqpos i (X i)]
      simp_rw [e]
      refine weighted_ibp i q' _ (measurable_const.mul hm) (|M| * qhi ^ (Finset.univ.erase i).card)
        (fun X => ?_) (fun X X' h => ?_) φ (hφ.of_le (by simp))
      · simp only [Pi.mul_apply]
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb' X) (abs_nonneg _)
      · simp only [Pi.mul_apply]
        rw [hi' X X' i (by simp) h]
    · intro p _ hp
      have : ∀ X : Config d m, (∏ k, q k (X k)) * mcBq d m b L M α ε q X (i, p) (i, q') *
          gradEntry φ X (i, p) = 0 := by
        intro X
        simp [mcBq_diag_block, hp]
      simp [this]
    · simp
  · -- off-diagonal rows
    obtain ⟨hm, hb', hi'⟩ := prodq_props hqlo q hq ((Finset.univ.erase i).erase j)
    set S := scaleSet d m ε with hS
    set f : Fin d → Config d m → ℝ := fun p X =>
      ∑ k ∈ S, wk d m α k * Eell d m b (mcScale k) L (coverRep X) (i, p) (j, q') with hf
    have hfc : ∀ p, (f p ∘ coverProj) = fun y : Cover d m =>
        ∑ k ∈ S, wk d m α k * Eell d m b (mcScale k) L y (i, p) (j, q') := by
      intro p
      funext y
      simp only [hf, Function.comp_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Eell_periodic b (mcScale k) L (y := coverRep (coverProj y)) (y' := y)
        (by rw [coverProj_coverRep])]
    have hEc : ∀ p k, ContDiff ℝ 1 (fun y : Cover d m =>
        Eell d m b (mcScale k) L y (i, p) (j, q')) := by
      intro p k
      have := Eblock_contDiff hb m (mcScale_pos k) (mcScale_le_quarter k) L i j p q'
      simpa [Eell, hij] using this
    have hfd : ∀ p, ContDiff ℝ 1 (f p ∘ coverProj) := by
      intro p
      rw [hfc]
      exact ContDiff.sum fun k _ => contDiff_const.mul (hEc p k)
    have e : ∀ p (X : Config d m), (∏ k, q k (X k)) * mcBq d m b L M α ε q X (i, p) (j, q') *
        gradEntry φ X (i, p) =
        (∏ k ∈ (Finset.univ.erase i).erase j, q k (X k)) * (f p X * gradEntry φ X (i, p)) := by
      intro p X
      rw [mcBq_off_entry d m b L M α ε hε q X (i, p) (j, q') hij, ← prod_div_two q X i j hij
        (hqpos i _) (hqpos j _)]
      simp only [hf]
      ring
    have h1 : ∀ p, ∫ X, (∏ k, q k (X k)) * mcBq d m b L M α ε q X (i, p) (j, q') *
        gradEntry φ X (i, p) ∂configHaar d m =
        -∫ X, (∏ k ∈ (Finset.univ.erase i).erase j, q k (X k)) *
          (gradEntry (f p) X (i, p) * φ X) ∂configHaar d m := by
      intro p
      simp_rw [e]
      exact ibp_C1 i p _ hm _ hb' (fun X X' h => hi' X X' i (by simp) h) (f p) (hfd p) φ hφ
    simp_rw [h1]
    rw [Finset.sum_neg_distrib, neg_eq_zero, ← integral_finsetSum]
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun X => ?_)
      simp only [Pi.zero_apply]
      have hdk : ∀ k ∈ S, ∑ p, fderiv ℝ (fun y : Cover d m =>
          Eell d m b (mcScale k) L y (i, p) (j, q')) (coverRep X) (EuclideanSpace.single (i, p) 1)
          = 0 := by
        intro k _
        have hdiv := Eell_div_free hb m (mcScale_pos k) (mcScale_le_quarter k) hL (coverRep X) j i
          (Ne.symm hij) q'
        rw [← hdiv]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 2
        funext y'
        have := congrFun (congrFun (Eell_symm hb m (mcScale_pos k) (mcScale_le_quarter k) hL y')
          (i, p)) (j, q')
        simpa [Matrix.transpose_apply] using this.symm
      have hL1 : ∀ p, gradEntry (f p) X (i, p) = ∑ k ∈ S, wk d m α k * fderiv ℝ
          (fun y : Cover d m => Eell d m b (mcScale k) L y (i, p) (j, q')) (coverRep X)
          (EuclideanSpace.single (i, p) 1) := by
        intro p
        unfold gradEntry
        rw [hfc p, fderiv_fun_sum fun k _ => (contDiff_const.mul (hEc p k)).differentiable
          one_ne_zero _]
        simp only [_root_.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fderiv_const_mul ((hEc p k).differentiable one_ne_zero _)]
        simp
      have hd : ∑ p, gradEntry (f p) X (i, p) = 0 := by
        simp_rw [hL1]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [← Finset.mul_sum, hdk k hk, mul_zero]
      calc ∑ p, (∏ k ∈ (Finset.univ.erase i).erase j, q k (X k)) * (gradEntry (f p) X (i, p) * φ X)
          = (∏ k ∈ (Finset.univ.erase i).erase j, q k (X k)) * φ X *
              ∑ p, gradEntry (f p) X (i, p) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by ring
        _ = 0 := by rw [hd, mul_zero]
    · intro p _
      exact integrable_dterm i p _ hm _ hb' (f p) (hfd p) φ hφ

end

end UniformLSI.Lib.MobCurv
