module

public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Gluing local Poincaré inequalities over a finite cover (App. A, L4757–L4766)

Source (`prop:periodic-bulk#fixed-N`, L4755–L4766):

> All these domains contain a common product `D` … Thus `P(D)` is bounded below … For the means
> `c_Q, c_D` of `f` on `Q^n, D` under `P`, Jensen gives `P(D)|c_Q - c_D|² ≤ ∫_{Q^n}|f - c_Q|² dP`.
> Apply the conditional cube inequality to the right and sum over the finite cover, using `c_D`
> as a comparison constant.

`cover_poincare`: if finitely many measurable sets `T_k` cover a probability space, all contain a
set `D` with `P(D) ≥ p₀ > 0`, and on each `T_k` the local inequality
`∫_{T_k} (f - c_k)² dP ≤ K ∫_{T_k} e dP` holds (`c_k` the `P`-mean of `f` on `T_k`), then
`Var_P f ≤ #k · (2 + 2/p₀) · K · ∫ e dP`.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace RieszPoincare.Providers.PeriodicBulk.Assembly

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Cauchy–Schwarz on a set: `(∫_S g)² ≤ P(S) ∫_S g²`. -/
lemma sq_setIntegral_le [IsFiniteMeasure P] (S : Set Ω) (g : Ω → ℝ)
    (hg : Integrable g (P.restrict S)) (hg2 : Integrable (fun x => g x ^ 2) (P.restrict S)) :
    (∫ x in S, g x ∂P) ^ 2 ≤ P.real S * ∫ x in S, g x ^ 2 ∂P := by
  set m := P.real S with hm
  set I := ∫ x in S, g x ∂P with hI
  set J := ∫ x in S, g x ^ 2 ∂P with hJ
  rcases (measureReal_nonneg (μ := P) (s := S)).eq_or_lt with h0 | hpos
  · have hS0 : P S = 0 := by
      rw [← ofReal_measureReal (measure_ne_top P S), ← h0, ENNReal.ofReal_zero]
    have : P.restrict S = 0 := Measure.restrict_eq_zero.2 hS0
    simp [I, this]
    rw [hm, ← h0, zero_mul]
  · have key : 0 ≤ ∫ x in S, (g x - I / m) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (g x - I / m) ^ 2) =
        fun x => g x ^ 2 - (2 * (I / m) * g x - (I / m) ^ 2) := by
      funext x; ring
    have hval : ∫ x in S, (g x ^ 2 - (2 * (I / m) * g x - (I / m) ^ 2)) ∂P =
        J - (2 * (I / m) * I - m * (I / m) ^ 2) := by
      rw [integral_sub hg2 ?_, integral_sub ?_ ?_, integral_const_mul, setIntegral_const,
        smul_eq_mul]
      · exact hg.const_mul _
      · exact integrable_const _
      · exact (hg.const_mul _).sub (integrable_const _)
    rw [hexp, hval] at key
    have h1 : I ^ 2 / m ≤ J := by
      have : J - (2 * (I / m) * I - m * (I / m) ^ 2) = J - I ^ 2 / m := by
        field_simp; ring
      linarith
    rwa [div_le_iff₀ hpos, mul_comm] at h1

/-- `Var_P f ≤ ∫ (f - c)² dP` for every constant `c`. -/
lemma variance_le_integral_sq_sub [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (c : ℝ) :
    variance f P ≤ ∫ x, (f x - c) ^ 2 ∂P := by
  calc variance f P = variance (fun x => f x - c) P := (variance_sub_const hf c).symm
    _ ≤ P[(fun x => f x - c) ^ 2] := variance_le_expectation_sq (hf.sub aestronglyMeasurable_const)
    _ = ∫ x, (f x - c) ^ 2 ∂P := rfl

/-- **Gluing over a finite cover** (L4755–L4766). -/
theorem cover_poincare [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (T : ι → Set Ω)
    (hT : ∀ k, MeasurableSet (T k)) (hcov : ∀ x, ∃ k, x ∈ T k) (D : Set Ω)
    (hD : MeasurableSet D) (hDT : ∀ k, D ⊆ T k) {p₀ : ℝ} (hp₀ : 0 < p₀) (hPD : p₀ ≤ P.real D)
    {f e : Ω → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M) (he : Integrable e P)
    (he0 : ∀ x, 0 ≤ e x) {K : ℝ} (hK : 0 ≤ K)
    (hloc : ∀ k, ∫ x in T k, (f x - (∫ y in T k, f y ∂P) / P.real (T k)) ^ 2 ∂P ≤
      K * ∫ x in T k, e x ∂P) :
    variance f P ≤ (Fintype.card ι : ℝ) * (2 + 2 / p₀) * K * ∫ x, e x ∂P := by
  obtain ⟨M, hM⟩ := hfb
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hsqi : ∀ c : ℝ, Integrable (fun x => (f x - c) ^ 2) P := fun c =>
    Integrable.of_bound ((hf.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((M + |c|) ^ 2) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |f x - c| ≤ M + |c| := (abs_sub _ _).trans (by linarith [hM x])
        calc (f x - c) ^ 2 = |f x - c| ^ 2 := (sq_abs _).symm
          _ ≤ (M + |c|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2)
  set cD := (∫ y in D, f y ∂P) / P.real D with hcD
  set ck : ι → ℝ := fun k => (∫ y in T k, f y ∂P) / P.real (T k) with hck
  have hDpos : 0 < P.real D := hp₀.trans_le hPD
  -- Step 1: the variance is at most the deviation from `c_D`.
  have step1 := variance_le_integral_sq_sub P hf.aestronglyMeasurable cD
  -- Step 2: the cover.
  have step2 : ∫ x, (f x - cD) ^ 2 ∂P ≤ ∑ k, ∫ x in T k, (f x - cD) ^ 2 ∂P := by
    have hpt : ∀ x, (f x - cD) ^ 2 ≤ ∑ k, (T k).indicator (fun x => (f x - cD) ^ 2) x := by
      intro x
      obtain ⟨k, hk⟩ := hcov x
      calc (f x - cD) ^ 2 = (T k).indicator (fun x => (f x - cD) ^ 2) x := by
            rw [indicator_of_mem hk]
        _ ≤ ∑ k, (T k).indicator (fun x => (f x - cD) ^ 2) x :=
            Finset.single_le_sum (f := fun k => (T k).indicator (fun x => (f x - cD) ^ 2) x)
              (fun k _ => indicator_nonneg (fun x _ => sq_nonneg _) x) (Finset.mem_univ k)
    calc ∫ x, (f x - cD) ^ 2 ∂P
        ≤ ∫ x, ∑ k, (T k).indicator (fun x => (f x - cD) ^ 2) x ∂P :=
          integral_mono (hsqi cD) (integrable_finset_sum _ fun k _ =>
            (hsqi cD).indicator (hT k)) hpt
      _ = ∑ k, ∫ x in T k, (f x - cD) ^ 2 ∂P := by
          rw [integral_finset_sum _ fun k _ => (hsqi cD).indicator (hT k)]
          exact Finset.sum_congr rfl fun k _ => integral_indicator (hT k)
  -- Step 3: on each `T k`.
  have step3 : ∀ k, ∫ x in T k, (f x - cD) ^ 2 ∂P ≤
      (2 + 2 / p₀) * ∫ x in T k, (f x - ck k) ^ 2 ∂P := by
    intro k
    set Ik := ∫ x in T k, (f x - ck k) ^ 2 ∂P with hIk
    have hIk0 : 0 ≤ Ik := setIntegral_nonneg (hT k) fun x _ => sq_nonneg _
    -- `P(D) (c_D - c_k)² ≤ ∫_{T_k} (f - c_k)²`
    have hjen : P.real D * (cD - ck k) ^ 2 ≤ Ik := by
      have hint : ∫ x in D, (f x - ck k) ∂P = P.real D * (cD - ck k) := by
        rw [integral_sub hfi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
          hcD]
        field_simp
      have hcs := sq_setIntegral_le P D (fun x => f x - ck k)
        (hfi.integrableOn.sub (integrable_const _)) (hsqi (ck k)).integrableOn
      rw [hint] at hcs
      have hmono : ∫ x in D, (f x - ck k) ^ 2 ∂P ≤ Ik :=
        setIntegral_mono_set (hsqi (ck k)).integrableOn
          (Filter.Eventually.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall (hDT k))
      have : P.real D * (P.real D * (cD - ck k) ^ 2) ≤ P.real D * Ik := by
        calc P.real D * (P.real D * (cD - ck k) ^ 2) = (P.real D * (cD - ck k)) ^ 2 := by ring
          _ ≤ _ := hcs
          _ ≤ P.real D * Ik := mul_le_mul_of_nonneg_left hmono hDpos.le
      exact le_of_mul_le_mul_left this hDpos
    have hpt : ∀ x, (f x - cD) ^ 2 ≤ 2 * (f x - ck k) ^ 2 + 2 * (ck k - cD) ^ 2 := by
      intro x; nlinarith [sq_nonneg (f x - ck k - (ck k - cD))]
    have hTk1 : P.real (T k) ≤ 1 := measureReal_le_one
    calc ∫ x in T k, (f x - cD) ^ 2 ∂P
        ≤ ∫ x in T k, (2 * (f x - ck k) ^ 2 + 2 * (ck k - cD) ^ 2) ∂P :=
          setIntegral_mono_on (hsqi cD).integrableOn
            (((hsqi (ck k)).const_mul 2).add (integrable_const _)).integrableOn (hT k)
            fun x _ => hpt x
      _ = 2 * Ik + P.real (T k) * (2 * (ck k - cD) ^ 2) := by
          rw [integral_add ((hsqi (ck k)).const_mul 2).integrableOn (integrable_const _),
            integral_const_mul, setIntegral_const, smul_eq_mul]
      _ ≤ 2 * Ik + 1 * (2 * (ck k - cD) ^ 2) := by gcongr
      _ ≤ (2 + 2 / p₀) * Ik := by
          have h1 : p₀ * (cD - ck k) ^ 2 ≤ Ik :=
            (mul_le_mul_of_nonneg_right hPD (sq_nonneg _)).trans hjen
          have h2 : (ck k - cD) ^ 2 ≤ Ik / p₀ := by
            rw [le_div_iff₀ hp₀]; nlinarith [h1]
          have h3 : 2 / p₀ * Ik = 2 * (Ik / p₀) := by ring
          nlinarith [h2, h3]
  -- Step 4: local inequalities and summation.
  have heT : ∀ k, ∫ x in T k, e x ∂P ≤ ∫ x, e x ∂P := fun k =>
    setIntegral_le_integral he (Filter.Eventually.of_forall he0)
  have hc0 : 0 ≤ 2 + 2 / p₀ := by positivity
  calc variance f P ≤ ∑ k, ∫ x in T k, (f x - cD) ^ 2 ∂P := step1.trans step2
    _ ≤ ∑ k : ι, (2 + 2 / p₀) * K * ∫ x, e x ∂P := by
        refine Finset.sum_le_sum fun k _ => (step3 k).trans ?_
        calc (2 + 2 / p₀) * ∫ x in T k, (f x - ck k) ^ 2 ∂P
            ≤ (2 + 2 / p₀) * (K * ∫ x in T k, e x ∂P) := mul_le_mul_of_nonneg_left (hloc k) hc0
          _ ≤ (2 + 2 / p₀) * (K * ∫ x, e x ∂P) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (heT k) hK) hc0
          _ = (2 + 2 / p₀) * K * ∫ x, e x ∂P := by ring
    _ = (Fintype.card ι : ℝ) * (2 + 2 / p₀) * K * ∫ x, e x ∂P := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end RieszPoincare.Providers.PeriodicBulk.Assembly
