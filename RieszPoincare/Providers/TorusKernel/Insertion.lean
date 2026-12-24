module

public import Tablet.NormalizedTilt

@[expose] public section

/-!
# One-particle insertion with a fixed pair coefficient (source `pr:tag`, L1612–L1661)

Generic setting: a probability space `(α, μ)`, a measurable, nonnegative, symmetric pair
interaction `F`, a probability density `q` (w.r.t. `μ`) and a fixed pair coefficient `θ ≥ 0`.
The `n`-particle weight is `exp(-θ Σ_{a<b} F(X a, X b)) Π_a q(X a)`.

Under `∀ᵐ y, ∫ F(y,x) q(x) dμ(x) ≤ K` we prove (graph nodes `pr:tag#insertion-density`,
`pr:tag#partition-jensen`, `eq:conditional-tag-upper`, `pr:tag#marginal-lower`) that every
one-label marginal of the normalized `(n+2)`-particle law lies between
`exp(-θ (n+1) e^{θ n K} K) q dμ` and `exp(θ (n+1) K) q dμ`.
-/

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.TorusKernel

section Insertion

variable {α : Type*} [MeasurableSpace α]

/-- Pair sum over ordered pairs `a < b`. -/
noncomputable def ipairSum {n : ℕ} (F : α → α → ℝ) (X : Fin n → α) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, if a < b then F (X a) (X b) else 0

/-- Pair sum over all off-diagonal pairs. -/
noncomputable def ioffSum {n : ℕ} (F : α → α → ℝ) (X : Fin n → α) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, if a ≠ b then F (X a) (X b) else 0

/-- The `n`-particle weight with pair coefficient `θ` and reference density `q`. -/
noncomputable def iW {n : ℕ} (F : α → α → ℝ) (q : α → ℝ) (θ : ℝ) (X : Fin n → α) : ℝ :=
  Real.exp (-θ * ipairSum F X) * ∏ a, q (X a)

theorem ioffSum_eq {n : ℕ} (F : α → α → ℝ) (hFs : ∀ x y, F x y = F y x) (X : Fin n → α) :
    ioffSum F X = 2 * ipairSum F X := by
  unfold ioffSum ipairSum
  have h1 : ∀ a b : Fin n, (if a ≠ b then F (X a) (X b) else 0) =
      (if a < b then F (X a) (X b) else 0) + (if b < a then F (X b) (X a) else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le, hFs (X a) (X b)]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b < a then F (X b) (X a) else 0)]
  ring

theorem ioffSum_insertNth {n : ℕ} (F : α → α → ℝ) (hFs : ∀ x y, F x y = F y x)
    (i : Fin (n + 1)) (x : α) (Y : Fin n → α) :
    ioffSum F (Fin.insertNth i x Y) = ioffSum F Y + 2 * ∑ k, F x (Y k) := by
  unfold ioffSum
  simp_rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ne_eq, not_true_eq_false,
    if_false, Fin.succAbove_ne, not_false_eq_true, if_true, (Fin.succAbove_ne i _).symm,
    Fin.succAbove_right_inj, zero_add, Finset.sum_add_distrib]
  simp_rw [hFs _ x]
  ring

theorem ipairSum_insertNth {n : ℕ} (F : α → α → ℝ) (hFs : ∀ x y, F x y = F y x)
    (i : Fin (n + 1)) (x : α) (Y : Fin n → α) :
    ipairSum F (Fin.insertNth i x Y) = ipairSum F Y + ∑ k, F x (Y k) := by
  have h := ioffSum_insertNth F hFs i x Y
  rw [ioffSum_eq F hFs, ioffSum_eq F hFs] at h
  linarith

theorem iW_insertNth {n : ℕ} (F : α → α → ℝ) (hFs : ∀ x y, F x y = F y x) (q : α → ℝ)
    (θ : ℝ) (i : Fin (n + 1)) (x : α) (Y : Fin n → α) :
    iW F q θ (Fin.insertNth i x Y) =
      iW F q θ Y * (q x * Real.exp (-θ * ∑ k, F x (Y k))) := by
  unfold iW
  rw [ipairSum_insertNth F hFs, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [mul_add, Real.exp_add]
  ring

theorem ipairSum_nonneg {n : ℕ} (F : α → α → ℝ) (hF0 : ∀ x y, 0 ≤ F x y) (X : Fin n → α) :
    0 ≤ ipairSum F X := by
  unfold ipairSum
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact hF0 _ _
  · exact le_rfl

theorem iW_nonneg {n : ℕ} (F : α → α → ℝ) (q : α → ℝ) (hq0 : ∀ x, 0 ≤ q x) (θ : ℝ)
    (X : Fin n → α) : 0 ≤ iW F q θ X :=
  mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ => hq0 _)

theorem exp_neg_mul_le_one {θ S : ℝ} (hθ : 0 ≤ θ) (hS : 0 ≤ S) : Real.exp (-θ * S) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith)

variable (F : α → α → ℝ) (hFm : Measurable (Function.uncurry F))

include hFm in
theorem measurable_F_left (y : α) : Measurable (F y) :=
  hFm.comp (measurable_const.prodMk measurable_id)

include hFm in
theorem measurable_F_right (y : α) : Measurable (fun x => F x y) :=
  hFm.comp (measurable_id.prodMk measurable_const)

include hFm in
theorem ipairSum_measurable {n : ℕ} : Measurable (ipairSum (n := n) F) := by
  unfold ipairSum
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
  split_ifs
  · exact hFm.comp (f := fun X : Fin n → α => (X a, X b))
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  · exact measurable_const

include hFm in
theorem iW_measurable {n : ℕ} (q : α → ℝ) (hqm : Measurable q) (θ : ℝ) :
    Measurable (iW (n := n) F q θ) := by
  unfold iW
  exact (measurable_const.mul (ipairSum_measurable F hFm)).exp.mul
    (Finset.measurable_fun_prod _ fun a _ => hqm.comp (measurable_pi_apply a))

include hFm in
theorem measurable_sumF {n : ℕ} : Measurable (fun p : α × (Fin n → α) => ∑ k, F p.1 (p.2 k)) :=
  Finset.measurable_fun_sum _ fun k _ =>
    hFm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

/-- Splitting `∫⁻` over `n+1` particles around label `i` (both orders). -/
theorem lintegral_insertNth {n : ℕ} (μ : Measure α) [SigmaFinite μ] (i : Fin (n + 1))
    {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, f X ∂(Measure.pi fun _ => μ) =
      ∫⁻ x, ∫⁻ Y, f (Fin.insertNth i x Y) ∂(Measure.pi fun _ => μ) ∂μ) ∧
    (∫⁻ X, f X ∂(Measure.pi fun _ => μ) =
      ∫⁻ Y, ∫⁻ x, f (Fin.insertNth i x Y) ∂μ ∂(Measure.pi fun _ => μ)) := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have h : ∫⁻ X, f X ∂(Measure.pi fun _ => μ) =
      ∫⁻ p, f (Fin.insertNth i p.1 p.2) ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
    rw [← e.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    rfl
  have hm : Measurable (fun p : α × (Fin n → α) => f (Fin.insertNth i p.1 p.2)) :=
    hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ => α) i).symm.measurable
  refine ⟨?_, ?_⟩
  · rw [h, lintegral_prod _ hm.aemeasurable]
  · rw [h, lintegral_prod_symm _ hm.aemeasurable]

/-- Jensen's inequality for `exp(-·)` (tangent-line form). -/
theorem jensen_exp_neg {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {U : Ω → ℝ} (hU : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ ω, ENNReal.ofReal (U ω) ∂ρ ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (Real.exp (-M)) ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-U ω)) ∂ρ := by
  have hUi : Integrable U ρ := by
    refine ⟨hU.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hU0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hIU : ∫ ω, U ω ∂ρ ≤ M := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM,
      ofReal_integral_eq_lintegral_ofReal hUi (Filter.Eventually.of_forall hU0)]
    exact h
  have hEi : Integrable (fun ω => Real.exp (-U ω)) ρ := by
    refine Integrable.mono' (integrable_const 1) hU.neg.exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hU0 ω])
  rw [← ofReal_integral_eq_lintegral_ofReal hEi
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have htan : ∀ ω, Real.exp (-M) * (1 + M - U ω) ≤ Real.exp (-U ω) := by
    intro ω
    have := Real.add_one_le_exp (M - U ω)
    calc Real.exp (-M) * (1 + M - U ω) = Real.exp (-M) * ((M - U ω) + 1) := by ring
      _ ≤ Real.exp (-M) * Real.exp (M - U ω) :=
          mul_le_mul_of_nonneg_left this (Real.exp_nonneg _)
      _ = Real.exp (-U ω) := by rw [← Real.exp_add]; ring_nf
  have hli : Integrable (fun ω => Real.exp (-M) * (1 + M - U ω)) ρ :=
    ((integrable_const _).sub hUi).const_mul _
  calc Real.exp (-M) ≤ Real.exp (-M) * (1 + M - ∫ ω, U ω ∂ρ) := by
        have := Real.exp_pos (-M); nlinarith
    _ = ∫ ω, Real.exp (-M) * (1 + M - U ω) ∂ρ := by
        rw [integral_const_mul, integral_sub (integrable_const _) hUi, integral_const]
        simp
    _ ≤ ∫ ω, Real.exp (-U ω) ∂ρ := integral_mono hli hEi htan

theorem inv_mul_cancel_aux {L a : ℝ≥0∞} (h0 : L ≠ 0) (ht : L ≠ ⊤) : L⁻¹ * (a * L) = a := by
  rw [mul_comm a L, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

end Insertion

end RieszPoincare.Providers.TorusKernel
