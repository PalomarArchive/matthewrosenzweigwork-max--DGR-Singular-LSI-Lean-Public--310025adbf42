import RieszPoincare.Providers.PLimLog.Steps
import RieszPoincare.Providers.EuclidLimFirst.BetaZero

set_option autoImplicit false

/-!
# Generic standing data for the limit passage of lane (c)

`LimData` bundles exactly what the audited `EuclidLimFirst` limit passage (`limit_ineq`,
`expected_pairEnergy_lt_top`) consumes about the sequence: kernel range, `N` strictly
increasing, `β_k ∈ [0,B]` with `β_k → β`, smooth wells with probability laws, the test
functions, and the sequence moment bound `(β_k/N_k²) E[f_k² ∑_{i≠j}|z|^{-t₀}] ≤ C(E f_k² + ℰ)` at
some `s < t₀ < d`.  It is a hypothesis bundle of internal helper lemmas only (distinct names);
`limData_of_pMacroSetting` discharges it from `PMacroSetting` and the moment premise of
`PLimitLogEquationStmt` along any subsequence, with well `V₀,k − w_k`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PLimLog

open RieszPoincare.Providers.PFixedScale RieszPoincare.Providers.Rperturb
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.WholeTail
open RieszPoincare.EuclidLimFirst RieszPoincare.Providers.WholeMain

variable {d : ℕ}

/-- Standing data of the limit passage (internal hypothesis bundle). -/
def LimData (d : ℕ) (s b B : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (f : ∀ k, ParticleConfig d (N k) → ℝ) (t₀ C : ℝ) : Prop :=
  KernelRange d s b ∧ StrictMono N ∧ (∀ k, 0 ≤ βs k ∧ βs k ≤ B) ∧
    Tendsto βs atTop (𝓝 β) ∧ (∀ k, ContDiff ℝ ∞ (Vs k)) ∧
    (∀ k, IsProbabilityMeasure (macroLaw d (N k) s b (βs k) (Vs k))) ∧
    (∀ k, ContDiff ℝ ∞ (f k)) ∧ (∀ k, HasCompactSupport (f k)) ∧
    (∀ k, ∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (Vs k)) = 1) ∧
    Tendsto (fun k => PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k)) atTop (𝓝 0) ∧
    s < t₀ ∧ t₀ < d ∧
    ∀ k, ENNReal.ofReal (βs k / (N k : ℝ) ^ 2) *
        ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X)
          ∂(macroLaw d (N k) s b (βs k) (Vs k))
      ≤ ENNReal.ofReal (C * (∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (Vs k))
          + PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k)))

section LimData

variable {s b B : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ} {Vs : ℕ → OneParticle d → ℝ}
  {f : ∀ k, ParticleConfig d (N k) → ℝ} {t₀ C : ℝ}

lemma LimData.s_pos (h : LimData d s b B N βs β Vs f t₀ C) : 0 < s := by
  obtain ⟨⟨hd, hs, -, -⟩, -⟩ := h
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

lemma LimData.b_pos (h : LimData d s b B N βs β Vs f t₀ C) : 0 < b := h.1.2.2.2

lemma LimData.beta_nonneg (h : LimData d s b B N βs β Vs f t₀ C) : 0 ≤ β :=
  ge_of_tendsto' h.2.2.2.1 fun k => (h.2.2.1 k).1

lemma LimData.B_nonneg (h : LimData d s b B N βs β Vs f t₀ C) : 0 ≤ B :=
  (h.2.2.1 0).1.trans (h.2.2.1 0).2

lemma LimData.isProb_P (h : LimData d s b B N βs β Vs f t₀ C) (k : ℕ) :
    IsProbabilityMeasure (macroLaw d (N k) s b (βs k) (Vs k)) := h.2.2.2.2.2.1 k

lemma LimData.isProb_ν (h : LimData d s b B N βs β Vs f t₀ C) (k : ℕ) :
    IsProbabilityMeasure (testLaw d (N k) s b (βs k) (Vs k) (f k)) :=
  isProbabilityMeasure_testLaw (h.2.2.2.2.2.2.2.2.1 k)

lemma LimData.energy_nonneg (_h : LimData d s b B N βs β Vs f t₀ C) (k : ℕ) :
    0 ≤ PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k) :=
  integral_nonneg fun X => sq_nonneg _

end LimData

/-- `|w(y)| ≤ L|y|` for a smooth background with `w(0) = 0`. -/
lemma abs_background_le {L α : ℝ} {w : OneParticle d → ℝ} (hw : SmoothBackground d L α w)
    (hw0 : w 0 = 0) (y : OneParticle d) : |w y| ≤ L * ‖y‖ := by
  have hd : ∀ z ∈ (univ : Set (OneParticle d)), DifferentiableAt ℝ w z :=
    fun z _ => hw.1.differentiable (by simp) z
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le hd (fun z _ => hw.2.1 z)
    (mem_univ 0) (mem_univ y)
  simpa [hw0] using this

/-- The gradient of the perturbed well. -/
lemma gradient_pertWell {V₀ w : OneParticle d → ℝ} {x : OneParticle d}
    (h₀ : DifferentiableAt ℝ V₀ x) (hw : DifferentiableAt ℝ w x) :
    gradient (pertWell V₀ w) x = gradient V₀ x - gradient w x := by
  have : pertWell V₀ w = fun y => V₀ y - w y := rfl
  rw [this, gradient, fderiv_fun_sub h₀ hw, map_sub]
  rfl

/-- The background part of the drift is bounded by `L|v|`. -/
lemma abs_inner_gradient_background_le {L α : ℝ} {w : OneParticle d → ℝ}
    (hw : SmoothBackground d L α w) (v x : OneParticle d) :
    |⟪v, gradient w x⟫| ≤ L * ‖v‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [← norm_fderiv_eq_norm_gradient, mul_comm]
  exact mul_le_mul_of_nonneg_right (hw.2.1 x) (norm_nonneg _)

/-- The perturbed laws are probability measures. -/
lemma isProb_pertLaw {s b β lam Lam C₀ L α : ℝ} (hd : 0 < d) (hs : 0 < s) (hb : 0 < b)
    (hβ : 0 ≤ β) (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀) {n : ℕ}
    {V₀ w : OneParticle d → ℝ} (hV₀ : SmoothWellClass d lam Lam C₀ V₀) (h0 : V₀ 0 = 0)
    (hw : SmoothBackground d L α w) (hw0 : w 0 = 0) :
    IsProbabilityMeasure (macroLaw d n s b β (pertWell V₀ w)) := by
  have hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam + L) * ‖y‖ ≤ pertWell V₀ w y := fun y => by
    have h1 := ray_lower_bound hV₀.1 hlam.le hLam.le hC₀ hV₀.2.1 hV₀.2.2 y
    have h2 := (abs_le.1 (abs_background_le hw hw0 y)).2
    rw [h0] at h1
    simp only [pertWell]
    nlinarith [norm_nonneg y]
  have hint := integrable_exp_neg (hV₀.1.continuous.sub hw.1.continuous) hlam hlow
  exact (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (N := n) hd hs
    (mul_nonneg (mul_nonneg hβ hb.le) hs.le) (pertWell V₀ w) hint).1

/-- The extracted `V₀`-wells of `PMacroSetting` form a `WellSeq`. -/
lemma wellSeq_of_pMacroSetting {s b B lam Lam C₀ L α : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
    {V₀s ws : ℕ → OneParticle d → ℝ} {V₀ : OneParticle d → ℝ}
    {f : ∀ k, ParticleConfig d (N k) → ℝ}
    (hset : PMacroSetting d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f) :
    WellSeq lam Lam C₀ V₀s V₀ := by
  obtain ⟨⟨⟨-, -, -, -, hlam, hLam, hC₀⟩, -⟩, -, -, -, ⟨hV₀, -, hlim⟩, -⟩ := hset
  exact ⟨hlam, hLam, hC₀, fun k => (hV₀ k).1.1, fun k => (hV₀ k).1.2.1,
    fun k => (hV₀ k).1.2.2, fun k => (hV₀ k).2, hlim⟩

/-- **`LimData` from the standing data of lane (c)** along any subsequence. -/
lemma limData_of_pMacroSetting {s b B lam Lam C₀ L α : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
    {V₀s ws : ℕ → OneParticle d → ℝ} {V₀ : OneParticle d → ℝ}
    {f : ∀ k, ParticleConfig d (N k) → ℝ}
    (hset : PMacroSetting d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f) {t₀ C : ℝ}
    (ht₀ : max s (s + 1 - α) < t₀) (htd : t₀ < d)
    (hmom : SeqShearMoment d s b N βs V₀s ws f t₀ C) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    LimData d s b B (fun k => N (σ k)) (fun k => βs (σ k)) β
      (fun k => pertWell (V₀s (σ k)) (ws (σ k))) (fun k => f (σ k)) t₀ C := by
  obtain ⟨⟨⟨hd, hs, hsd, hb, hlam, hLam, hC₀⟩, -⟩, hN, hβs, hβlim, ⟨hV₀, hw, -⟩, hf, hfc,
    hf1, hE⟩ := hset
  have hd0 : 0 < d := by omega
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨⟨hd, hs, hsd, hb⟩, hN.comp hσ, fun k => hβs (σ k), hβlim.comp hσ.tendsto_atTop,
    fun k => (hV₀ (σ k)).1.1.sub (hw (σ k)).1.1, fun k => ?_, fun k => hf _, fun k => hfc _,
    fun k => hf1 _, hE.comp hσ.tendsto_atTop, (le_max_left _ _).trans_lt ht₀, htd,
    fun k => hmom (σ k)⟩
  exact isProb_pertLaw hd0 hs0 hb (hβs (σ k)).1 hlam hLam hC₀ (hV₀ (σ k)).1 (hV₀ (σ k)).2
    (hw (σ k)).1 (hw (σ k)).2

end RieszPoincare.Providers.PLimLog
