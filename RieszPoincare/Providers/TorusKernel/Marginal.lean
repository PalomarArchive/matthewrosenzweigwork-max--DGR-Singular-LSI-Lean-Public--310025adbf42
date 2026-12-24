module

public import RieszPoincare.Providers.TorusKernel.Insertion

@[expose] public section

/-!
# Marginal bounds for the tagged particle (source `pr:tag`, L1612–L1661)
-/

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.TorusKernel

section Marginal

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
  (F : α → α → ℝ) (hFm : Measurable (Function.uncurry F)) (hF0 : ∀ x y, 0 ≤ F x y)
  (hFs : ∀ x y, F x y = F y x)
  (q : α → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
  (hq1 : ∫⁻ x, ENNReal.ofReal (q x) ∂μ = 1)
  (θ : ℝ) (hθ : 0 ≤ θ) (K : ℝ) (hK0 : 0 ≤ K)
  (hK : ∀ᵐ y ∂μ, ∫⁻ x, ENNReal.ofReal (F y x) * ENNReal.ofReal (q x) ∂μ ≤ ENNReal.ofReal K)

/-- The `n`-particle partition function (as a lower integral). -/
noncomputable def iL (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (iW F q θ X) ∂(Measure.pi fun _ : Fin n => μ)

include hFm hFs hqm hq0 in
/-- Insertion identity, exterior positions outside. -/
theorem lintegral_label_Y {n : ℕ} (i : Fin (n + 1)) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (X i) * ENNReal.ofReal (iW F q θ X) ∂(Measure.pi fun _ => μ) =
      ∫⁻ Y, ENNReal.ofReal (iW F q θ Y) *
        ∫⁻ x, f x * ENNReal.ofReal (q x * Real.exp (-θ * ∑ k, F x (Y k))) ∂μ
        ∂(Measure.pi fun _ : Fin n => μ) := by
  have hmeas : Measurable (fun X : Fin (n + 1) → α => f (X i) * ENNReal.ofReal (iW F q θ X)) :=
    (hf.comp (measurable_pi_apply i)).mul (iW_measurable F hFm q hqm θ).ennreal_ofReal
  rw [(lintegral_insertNth μ i hmeas).2]
  refine lintegral_congr fun Y => ?_
  simp only [Fin.insertNth_apply_same, iW_insertNth F hFs]
  rw [← lintegral_const_mul]
  · refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (iW_nonneg F q hq0 θ Y)]
    ring
  · exact hf.mul (hqm.mul ((measurable_const.mul
      ((measurable_sumF F hFm).comp (measurable_id.prodMk measurable_const))).exp)).ennreal_ofReal

include hFm hF0 hFs hqm hq0 hq1 hθ in
/-- Removing the insertion factor can only increase the integral. -/
theorem label_upper_raw {n : ℕ} (i : Fin (n + 1)) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (X i) * ENNReal.ofReal (iW F q θ X) ∂(Measure.pi fun _ => μ) ≤
      (∫⁻ x, f x * ENNReal.ofReal (q x) ∂μ) * iL μ F q θ n := by
  rw [lintegral_label_Y μ F hFm hFs q hqm hq0 θ i hf, iL,
    ← lintegral_const_mul _ (iW_measurable F hFm q hqm θ).ennreal_ofReal]
  refine lintegral_mono fun Y => ?_
  rw [mul_comm]
  gcongr with x
  exact mul_le_of_le_one_right (hq0 x)
    (exp_neg_mul_le_one hθ (Finset.sum_nonneg fun k _ => hF0 _ _))

include hFm hF0 hFs hqm hq0 hθ in
/-- The `K`-bound summed over finitely many exterior particles. -/
theorem sum_K_bound {n : ℕ} (Y : Fin n → α)
    (hY : ∀ k, ∫⁻ x, ENNReal.ofReal (F (Y k) x) * ENNReal.ofReal (q x) ∂μ ≤ ENNReal.ofReal K) :
    ∫⁻ x, ENNReal.ofReal (q x) * ENNReal.ofReal (θ * ∑ k, F x (Y k)) ∂μ ≤
      ENNReal.ofReal (θ * n * K) := by
  have hF0' : ∀ x k, 0 ≤ F x (Y k) := fun x k => hF0 _ _
  have h1 : ∀ x, ENNReal.ofReal (q x) * ENNReal.ofReal (θ * ∑ k, F x (Y k)) =
      ENNReal.ofReal θ * ∑ k, ENNReal.ofReal (F (Y k) x) * ENNReal.ofReal (q x) := by
    intro x
    rw [ENNReal.ofReal_mul hθ, ENNReal.ofReal_sum_of_nonneg (fun k _ => hF0' x k),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hFs x (Y k)]
    ring
  simp_rw [h1]
  have hmk : ∀ k : Fin n,
      Measurable (fun x => ENNReal.ofReal (F (Y k) x) * ENNReal.ofReal (q x)) := fun k =>
    (measurable_F_left F hFm (Y k)).ennreal_ofReal.mul hqm.ennreal_ofReal
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ => hmk k),
    lintegral_finset_sum _ fun k _ => hmk k]
  calc ENNReal.ofReal θ * ∑ k, ∫⁻ x, ENNReal.ofReal (F (Y k) x) * ENNReal.ofReal (q x) ∂μ
      ≤ ENNReal.ofReal θ * ∑ _k : Fin n, ENNReal.ofReal K := by
        gcongr with k
        exact hY k
    _ = ENNReal.ofReal (θ * n * K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (mul_nonneg hθ (Nat.cast_nonneg n)), ENNReal.ofReal_mul hθ,
          ENNReal.ofReal_natCast]
        ring

include hFm hF0 hFs hqm hq0 hq1 hθ hK0 hK in
/-- Partition-function Jensen step (`pr:tag#partition-jensen`). -/
theorem iL_step (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(θ * n * K))) * iL μ F q θ n ≤ iL μ F q θ (n + 1) := by
  have hrw : iL μ F q θ (n + 1) =
      ∫⁻ X : Fin (n + 1) → α, (fun _ => (1 : ℝ≥0∞)) (X 0) * ENNReal.ofReal (iW F q θ X)
        ∂(Measure.pi fun _ => μ) := by
    simp [iL]
  rw [hrw, lintegral_label_Y μ F hFm hFs q hqm hq0 θ 0 measurable_const, iL,
    ← lintegral_const_mul _ (iW_measurable F hFm q hqm θ).ennreal_ofReal]
  have hgood : ∀ᵐ Y ∂(Measure.pi fun _ : Fin n => μ), ∀ k,
      ∫⁻ x, ENNReal.ofReal (F (Y k) x) * ENNReal.ofReal (q x) ∂μ ≤ ENNReal.ofReal K :=
    ae_all_iff.mpr fun k =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := k)).eventually
        (p := fun y => ∫⁻ x, ENNReal.ofReal (F y x) * ENNReal.ofReal (q x) ∂μ ≤ ENNReal.ofReal K)
        hK
  refine lintegral_mono_ae (hgood.mono fun Y hY => ?_)
  rw [mul_comm]
  gcongr
  -- Jensen against the probability measure `q dμ`
  set ρ := μ.withDensity (fun x => ENNReal.ofReal (q x)) with hρ
  haveI : IsProbabilityMeasure ρ := ⟨by
    rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hq1]⟩
  have hSm : Measurable (fun x => θ * ∑ k, F x (Y k)) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_F_right F hFm (Y k))
  have hJ := jensen_exp_neg ρ hSm
    (fun x => mul_nonneg hθ (Finset.sum_nonneg fun k _ => hF0 _ _))
    (mul_nonneg (mul_nonneg hθ (Nat.cast_nonneg n)) hK0) (by
      rw [hρ, lintegral_withDensity_eq_lintegral_mul _ hqm.ennreal_ofReal hSm.ennreal_ofReal]
      exact sum_K_bound μ F hFm hF0 hFs q hqm hq0 θ hθ K Y hY)
  have hEm : Measurable (fun x => ENNReal.ofReal (Real.exp (-(θ * ∑ k, F x (Y k))))) :=
    hSm.neg.exp.ennreal_ofReal
  rw [hρ, lintegral_withDensity_eq_lintegral_mul _ hqm.ennreal_ofReal hEm] at hJ
  refine hJ.trans (le_of_eq (lintegral_congr fun x => ?_))
  simp only [Pi.mul_apply, one_mul]
  rw [ENNReal.ofReal_mul (hq0 x), neg_mul]

include hFm hF0 hFs hqm hq0 hq1 hθ in
theorem iL_succ_le (n : ℕ) : iL μ F q θ (n + 1) ≤ iL μ F q θ n := by
  have h := label_upper_raw μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ (n := n) 0
    (f := fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa [iL, hq1] using h

theorem iL_zero : iL μ F q θ 0 = 1 := by
  simp [iL, iW, ipairSum]

include hFm hF0 hFs hqm hq0 hq1 hθ in
theorem iL_le_one (n : ℕ) : iL μ F q θ n ≤ 1 := by
  induction n with
  | zero => rw [iL_zero]
  | succ n ih => exact (iL_succ_le μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ n).trans ih

include hFm hF0 hFs hqm hq0 hq1 hθ hK0 hK in
theorem iL_pos (n : ℕ) : 0 < iL μ F q θ n := by
  induction n with
  | zero => rw [iL_zero]; exact one_pos
  | succ n ih =>
    refine lt_of_lt_of_le ?_ (iL_step μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK n)
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ih.ne'

include hFm hF0 hFs hqm hq0 hq1 hθ hK0 hK in
/-- Conditional/marginal upper bound (`eq:conditional-tag-upper`), unnormalized form. -/
theorem label_upper {n : ℕ} (i : Fin (n + 1)) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (X i) * ENNReal.ofReal (iW F q θ X) ∂(Measure.pi fun _ => μ) ≤
      ENNReal.ofReal (Real.exp (θ * n * K)) * (∫⁻ x, f x * ENNReal.ofReal (q x) ∂μ) *
        iL μ F q θ (n + 1) := by
  refine (label_upper_raw μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ i hf).trans ?_
  have hs := iL_step μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK n
  have hone : ENNReal.ofReal (Real.exp (θ * n * K)) * ENNReal.ofReal (Real.exp (-(θ * n * K)))
      = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc (∫⁻ x, f x * ENNReal.ofReal (q x) ∂μ) * iL μ F q θ n
      = ENNReal.ofReal (Real.exp (θ * n * K)) * (∫⁻ x, f x * ENNReal.ofReal (q x) ∂μ) *
          (ENNReal.ofReal (Real.exp (-(θ * n * K))) * iL μ F q θ n) := by
        rw [mul_comm (ENNReal.ofReal (Real.exp (θ * n * K))), mul_assoc, ← mul_assoc
          (ENNReal.ofReal (Real.exp (θ * n * K))), hone, one_mul]
    _ ≤ _ := by gcongr

include hFm hFs hqm hq0 in
/-- Insertion identity, inserted position outside. -/
theorem lintegral_label_x {n : ℕ} (i : Fin (n + 1)) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (X i) * ENNReal.ofReal (iW F q θ X) ∂(Measure.pi fun _ => μ) =
      ∫⁻ x, f x * ENNReal.ofReal (q x) *
        ∫⁻ Y, ENNReal.ofReal (iW F q θ Y) *
          ENNReal.ofReal (Real.exp (-θ * ∑ k, F x (Y k))) ∂(Measure.pi fun _ : Fin n => μ)
        ∂μ := by
  have hmeas : Measurable (fun X : Fin (n + 1) → α => f (X i) * ENNReal.ofReal (iW F q θ X)) :=
    (hf.comp (measurable_pi_apply i)).mul (iW_measurable F hFm q hqm θ).ennreal_ofReal
  rw [(lintegral_insertNth μ i hmeas).1]
  refine lintegral_congr fun x => ?_
  simp only [Fin.insertNth_apply_same, iW_insertNth F hFs]
  rw [← lintegral_const_mul]
  · refine lintegral_congr fun Y => ?_
    rw [ENNReal.ofReal_mul (iW_nonneg F q hq0 θ Y),
      ENNReal.ofReal_mul (hq0 x)]
    ring
  · exact (iW_measurable F hFm q hqm θ).ennreal_ofReal.mul (measurable_const.mul
      ((measurable_sumF F hFm).comp (measurable_const.prodMk measurable_id))).exp.ennreal_ofReal

include hFm hF0 hFs hqm hq0 hq1 hθ hK0 hK in
/-- Jensen lower bound for the insertion factor averaged over the exterior gas. -/
theorem insertion_average_lower (n : ℕ) (x : α)
    (hx : ∫⁻ y, ENNReal.ofReal (F x y) * ENNReal.ofReal (q y) ∂μ ≤ ENNReal.ofReal K) :
    ENNReal.ofReal (Real.exp (-(θ * (n + 1) * Real.exp (θ * n * K) * K))) *
        iL μ F q θ (n + 1) ≤
      ∫⁻ Y, ENNReal.ofReal (iW F q θ Y) *
        ENNReal.ofReal (Real.exp (-θ * ∑ k, F x (Y k))) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  set L := iL μ F q θ (n + 1) with hLdef
  have hL0 : L ≠ 0 := (iL_pos μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK (n + 1)).ne'
  have hLt : L ≠ ⊤ :=
    ((iL_le_one μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ (n + 1)).trans_lt ENNReal.one_lt_top).ne
  have hWm : Measurable (fun Y : Fin (n + 1) → α => ENNReal.ofReal (iW F q θ Y)) :=
    (iW_measurable F hFm q hqm θ).ennreal_ofReal
  set ρ : Measure (Fin (n + 1) → α) :=
    L⁻¹ • (Measure.pi fun _ : Fin (n + 1) => μ).withDensity
      (fun Y => ENNReal.ofReal (iW F q θ Y)) with hρ
  haveI : IsProbabilityMeasure ρ := ⟨by
    rw [hρ, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hL0 hLt⟩
  have hUm : Measurable (fun Y : Fin (n + 1) → α => θ * ∑ k, F x (Y k)) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
      (measurable_F_left F hFm x).comp (measurable_pi_apply k))
  have hUm' : Measurable (fun Y : Fin (n + 1) → α => ENNReal.ofReal (θ * ∑ k, F x (Y k))) :=
    hUm.ennreal_ofReal
  have hEm : Measurable
      (fun Y : Fin (n + 1) → α => ENNReal.ofReal (Real.exp (-(θ * ∑ k, F x (Y k))))) :=
    hUm.neg.exp.ennreal_ofReal
  have hmk : ∀ k : Fin (n + 1), Measurable
      (fun Y : Fin (n + 1) → α => ENNReal.ofReal (F x (Y k)) * ENNReal.ofReal (iW F q θ Y)) :=
    fun k => ((measurable_F_left F hFm x).comp (measurable_pi_apply k)).ennreal_ofReal.mul hWm
  have hbound : ∫⁻ Y, ENNReal.ofReal (θ * ∑ k, F x (Y k)) ∂ρ ≤
      ENNReal.ofReal (θ * (n + 1) * Real.exp (θ * n * K) * K) := by
    rw [hρ, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hWm hUm']
    have h1 : ∀ Y : Fin (n + 1) → α,
        ENNReal.ofReal (iW F q θ Y) * ENNReal.ofReal (θ * ∑ k, F x (Y k))
          = ENNReal.ofReal θ *
            ∑ k, ENNReal.ofReal (F x (Y k)) * ENNReal.ofReal (iW F q θ Y) := by
      intro Y
      rw [ENNReal.ofReal_mul hθ, ENNReal.ofReal_sum_of_nonneg (fun k _ => hF0 _ _),
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [Pi.mul_apply]
    simp_rw [h1]
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ => hmk k),
      lintegral_finset_sum _ fun k _ => hmk k, smul_eq_mul]
    have hk : ∀ k : Fin (n + 1),
        ∫⁻ Y, ENNReal.ofReal (F x (Y k)) * ENNReal.ofReal (iW F q θ Y)
            ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
          ENNReal.ofReal (Real.exp (θ * n * K)) * ENNReal.ofReal K * L := by
      intro k
      refine (label_upper μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK k
        (f := fun y => ENNReal.ofReal (F x y)) (measurable_F_left F hFm x).ennreal_ofReal).trans ?_
      gcongr
    calc L⁻¹ * (ENNReal.ofReal θ * ∑ k, ∫⁻ Y, ENNReal.ofReal (F x (Y k)) *
            ENNReal.ofReal (iW F q θ Y) ∂(Measure.pi fun _ : Fin (n + 1) => μ))
        ≤ L⁻¹ * (ENNReal.ofReal θ * ∑ _k : Fin (n + 1),
            ENNReal.ofReal (Real.exp (θ * n * K)) * ENNReal.ofReal K * L) := by
          gcongr with k
          exact hk k
      _ = L⁻¹ * ((ENNReal.ofReal θ * ((n + 1 : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (θ * n * K)) * ENNReal.ofReal K) * L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = ENNReal.ofReal (θ * (n + 1) * Real.exp (θ * n * K) * K) := by
          rw [inv_mul_cancel_aux hL0 hLt, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hθ]
          norm_cast
  have hJ := jensen_exp_neg ρ hUm
    (fun Y => mul_nonneg hθ (Finset.sum_nonneg fun k _ => hF0 _ _))
    (by positivity) hbound
  rw [hρ, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hWm hEm,
    smul_eq_mul] at hJ
  have hJ' := mul_le_mul_of_nonneg_right hJ (zero_le : (0:ℝ≥0∞) ≤ L)
  have hcan : ∀ A : ℝ≥0∞, L⁻¹ * A * L = A := fun A => by
    rw [mul_comm L⁻¹ A, mul_assoc, ENNReal.inv_mul_cancel hL0 hLt, mul_one]
  rw [hcan] at hJ'
  refine hJ'.trans (le_of_eq (lintegral_congr fun Y => ?_))
  simp only [Pi.mul_apply, neg_mul]

include hFm hF0 hFs hqm hq0 hq1 hθ hK0 hK in
/-- Marginal lower bound (`pr:tag#marginal-lower`), unnormalized form. -/
theorem label_lower {n : ℕ} (i : Fin (n + 2)) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (Real.exp (-(θ * (n + 1) * Real.exp (θ * n * K) * K))) *
        (∫⁻ x, f x * ENNReal.ofReal (q x) ∂μ) * iL μ F q θ (n + 2) ≤
      ∫⁻ X, f (X i) * ENNReal.ofReal (iW F q θ X) ∂(Measure.pi fun _ => μ) := by
  set c := ENNReal.ofReal (Real.exp (-(θ * (n + 1) * Real.exp (θ * n * K) * K)))
  set L := iL μ F q θ (n + 1)
  have hA_le : ∀ x, ∫⁻ Y, ENNReal.ofReal (iW F q θ Y) *
      ENNReal.ofReal (Real.exp (-θ * ∑ k, F x (Y k))) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
        ≤ L := by
    intro x
    refine lintegral_mono fun Y => ?_
    calc ENNReal.ofReal (iW F q θ Y) * ENNReal.ofReal (Real.exp (-θ * ∑ k, F x (Y k)))
        ≤ ENNReal.ofReal (iW F q θ Y) * 1 := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (exp_neg_mul_le_one hθ (Finset.sum_nonneg fun k _ => hF0 _ _))
      _ = _ := mul_one _
  have hZ : iL μ F q θ (n + 2) ≤ L := by
    have h := lintegral_label_x μ F hFm hFs q hqm hq0 θ (n := n + 1) 0
      (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [one_mul] at h
    rw [iL, h]
    calc ∫⁻ x, ENNReal.ofReal (q x) * ∫⁻ Y, ENNReal.ofReal (iW F q θ Y) *
          ENNReal.ofReal (Real.exp (-θ * ∑ k, F x (Y k))) ∂(Measure.pi fun _ : Fin (n + 1) => μ) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (q x) * L ∂μ := lintegral_mono fun x => by gcongr; exact hA_le x
      _ = L := by rw [lintegral_mul_const _ hqm.ennreal_ofReal, hq1, one_mul]
  rw [lintegral_label_x μ F hFm hFs q hqm hq0 θ i hf]
  calc c * (∫⁻ x, f x * ENNReal.ofReal (q x) ∂μ) * iL μ F q θ (n + 2)
      ≤ c * (∫⁻ x, f x * ENNReal.ofReal (q x) ∂μ) * L := by gcongr
    _ = ∫⁻ x, f x * ENNReal.ofReal (q x) * (c * L) ∂μ := by
        have hfq : Measurable (fun x => f x * ENNReal.ofReal (q x)) := hf.mul hqm.ennreal_ofReal
        rw [lintegral_mul_const _ hfq]
        ring
    _ ≤ _ := by
        refine lintegral_mono_ae (hK.mono fun x hx => ?_)
        gcongr
        exact insertion_average_lower μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK n x hx

include hFm hF0 hFs hqm hq0 hq1 hθ hK0 hK in
/-- Normalized form: the tilted `(n+2)`-particle law is a probability measure, and each one-label
marginal is squeezed between multiples of `q dμ` (`pr:tag#marginal-lower`,
`eq:conditional-tag-upper`). -/
theorem tilt_marginal_bounds (n : ℕ) (i : Fin (n + 2)) :
    IsProbabilityMeasure (NormalizedTilt (Measure.pi fun _ : Fin (n + 2) => μ) (iW F q θ)) ∧
    ENNReal.ofReal (Real.exp (-(θ * (n + 1) * Real.exp (θ * n * K) * K))) •
        μ.withDensity (fun x => ENNReal.ofReal (q x)) ≤
      (NormalizedTilt (Measure.pi fun _ : Fin (n + 2) => μ) (iW F q θ)).map (fun X => X i) ∧
    (NormalizedTilt (Measure.pi fun _ : Fin (n + 2) => μ) (iW F q θ)).map (fun X => X i) ≤
      ENNReal.ofReal (Real.exp (θ * (n + 1) * K)) •
        μ.withDensity (fun x => ENNReal.ofReal (q x)) := by
  set L := iL μ F q θ (n + 2) with hLdef
  have hL0 : L ≠ 0 := (iL_pos μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK (n + 2)).ne'
  have hLt : L ≠ ⊤ :=
    ((iL_le_one μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ (n + 2)).trans_lt ENNReal.one_lt_top).ne
  have hWmr : Measurable (iW (n := n + 2) F q θ) := iW_measurable F hFm q hqm θ
  have hWint : Integrable (iW (n := n + 2) F q θ) (Measure.pi fun _ : Fin (n + 2) => μ) := by
    refine ⟨hWmr.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (iW_nonneg F q hq0 θ))]
    exact lt_top_iff_ne_top.mpr hLt
  have hZL : ENNReal.ofReal (∫ X, iW F q θ X ∂(Measure.pi fun _ : Fin (n + 2) => μ)) = L :=
    ofReal_integral_eq_lintegral_ofReal hWint (Filter.Eventually.of_forall (iW_nonneg F q hq0 θ))
  have hZ : 0 < ∫ X, iW F q θ X ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
    by_contra h
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp h)] at hZL
    exact hL0 hZL.symm
  have hdens : ∀ X : Fin (n + 2) → α,
      ENNReal.ofReal (iW F q θ X / ∫ X, iW F q θ X ∂(Measure.pi fun _ : Fin (n + 2) => μ)) =
        ENNReal.ofReal (iW F q θ X) * L⁻¹ := by
    intro X
    rw [ENNReal.ofReal_div_of_pos hZ, hZL, div_eq_mul_inv]
  have hWm : Measurable (fun X : Fin (n + 2) → α => ENNReal.ofReal (iW F q θ X)) :=
    hWmr.ennreal_ofReal
  -- the marginal of a measurable set
  have hmarg : ∀ S : Set α, MeasurableSet S →
      (NormalizedTilt (Measure.pi fun _ : Fin (n + 2) => μ) (iW F q θ)).map (fun X => X i) S =
        (∫⁻ X, S.indicator 1 (X i) * ENNReal.ofReal (iW F q θ X)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)) * L⁻¹ := by
    intro S hS
    have hm : Measurable (fun X : Fin (n + 2) → α =>
        S.indicator (1 : α → ℝ≥0∞) (X i) * ENNReal.ofReal (iW F q θ X)) :=
      ((measurable_const.indicator hS).comp (measurable_pi_apply i)).mul hWm
    rw [Measure.map_apply (measurable_pi_apply i) hS, NormalizedTilt,
      withDensity_apply _ ((measurable_pi_apply i) hS), ← lintegral_indicator
        ((measurable_pi_apply i) hS), ← lintegral_mul_const _ hm]
    refine lintegral_congr fun X => ?_
    by_cases hX : X i ∈ S
    · simp [Set.indicator, hX, hdens X]
    · simp [Set.indicator, hX]
  have hν : ∀ S : Set α, MeasurableSet S →
      μ.withDensity (fun x => ENNReal.ofReal (q x)) S =
        ∫⁻ x, S.indicator 1 x * ENNReal.ofReal (q x) ∂μ := by
    intro S hS
    rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  have hcan : ∀ A : ℝ≥0∞, A * L * L⁻¹ = A := fun A => by
    rw [mul_assoc, ENNReal.mul_inv_cancel hL0 hLt, mul_one]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [NormalizedTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hdens]
    rw [lintegral_mul_const _ hWm]
    exact ENNReal.mul_inv_cancel hL0 hLt
  · rw [Measure.le_iff]
    intro S hS
    rw [Measure.smul_apply, smul_eq_mul, hmarg S hS, hν S hS]
    have h := label_lower μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK i
      (measurable_const.indicator hS : Measurable (S.indicator (1 : α → ℝ≥0∞)))
    calc _ = (ENNReal.ofReal (Real.exp (-(θ * (n + 1) * Real.exp (θ * n * K) * K))) *
          (∫⁻ x, S.indicator 1 x * ENNReal.ofReal (q x) ∂μ) * L) * L⁻¹ := (hcan _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h zero_le
  · rw [Measure.le_iff]
    intro S hS
    rw [Measure.smul_apply, smul_eq_mul, hmarg S hS, hν S hS]
    have h := label_upper μ F hFm hF0 hFs q hqm hq0 hq1 θ hθ K hK0 hK (n := n + 1) i
      (measurable_const.indicator hS : Measurable (S.indicator (1 : α → ℝ≥0∞)))
    push_cast at h
    calc _ ≤ (ENNReal.ofReal (Real.exp (θ * (n + 1) * K)) *
          (∫⁻ x, S.indicator 1 x * ENNReal.ofReal (q x) ∂μ) * L) * L⁻¹ :=
            mul_le_mul_of_nonneg_right h zero_le
      _ = _ := hcan _

end Marginal

end RieszPoincare.Providers.TorusKernel
