import RieszPoincare.Providers.EuclidLimFirst.Extend

/-!
# `pr:macroeu#beta-zero-density`, step 1: `|∫ div v dμ| ≤ K_R ∫ |v| dμ` (source L2794–L2800)

At `β = 0` the sandwich reads `∫ loF_t dμ ≤ ∫ div v dμ ≤ ∫ hiF_t dμ`; the local Lipschitz bound
of the limit well gives `|loF_t|, |hiF_t| ≤ L⟨R+M⟩ |v| + O(t)`, hence
`|∫ div v dμ| ≤ L⟨R+M⟩ ∫ |v| dμ` (the source's "`∇μ = −F_μ μ` with `|F_μ| ≤ C⟨x⟩`").
Route deviation: no conditional mark is used.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

/-- Lipschitz constant of the limit well on the ball of radius `ρ`. -/
noncomputable def lipW (lam Lam C₀ ρ : ℝ) : ℝ := wellGradConst lam Lam C₀ * Real.sqrt (1 + ρ ^ 2)

lemma lipW_nonneg (lam Lam C₀ ρ : ℝ) : 0 ≤ lipW lam Lam C₀ ρ :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma abs_quot_le' {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hW : WellSeq lam Lam C₀ Vs V) {v : OneParticle d → OneParticle d} {R M : ℝ}
    (hR : ∀ x ∈ tsupport v, ‖x‖ ≤ R) (hM : ∀ x, ‖v x‖ ≤ M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (c : ℝ) (hc : c = 1 ∨ c = -1) (x : OneParticle d) :
    |(V (x + (c * t) • v x) - V x) / t| ≤ lipW lam Lam C₀ (R + M) * ‖v x‖ := by
  by_cases hx : x ∈ tsupport v
  · have hxR := hR x hx
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hcabs : |c| = 1 := by rcases hc with rfl | rfl <;> simp
    have hct : |c * t| = t := by rw [abs_mul, hcabs, one_mul, abs_of_pos ht]
    have h1 : ‖x‖ ≤ R + M := by linarith
    have h2 : ‖x + (c * t) • v x‖ ≤ R + M := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hct]
      have := mul_le_mul ht1 (hM x) (norm_nonneg _) zero_le_one
      linarith
    have hl := limitWell_lipschitz hW h2 h1
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |V (x + (c * t) • v x) - V x|
        ≤ lipW lam Lam C₀ (R + M) * ‖x + (c * t) • v x - x‖ := hl
      _ = lipW lam Lam C₀ (R + M) * ‖v x‖ * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hct]; ring
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- From the `β = 0` sandwich: `|∫ div u dμ| ≤ L⟨R+M⟩ ∫ |u| dμ`. -/
lemma abs_integral_div_le_of_sandwich {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {μ : Measure (OneParticle d)}
    [IsProbabilityMeasure μ] {u : OneParticle d → OneParticle d} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R M : ℝ} (hR : ∀ x ∈ tsupport u, ‖x‖ ≤ R)
    (hM : ∀ x, ‖u x‖ ≤ M)
    (h : ∀ m : ℕ, ∫ x, loF Lam V u (1 / ((m : ℝ) + 1)) x ∂μ ≤ ∫ x, divergence u x ∂μ ∧
      ∫ x, divergence u x ∂μ ≤ ∫ x, hiF Lam V u (1 / ((m : ℝ) + 1)) x ∂μ) :
    |∫ x, divergence u x ∂μ| ≤ lipW lam Lam C₀ (R + M) * ∫ x, ‖u x‖ ∂μ := by
  have hVc : Continuous V :=
    hW.2.2.2.2.2.2.2.continuous
      (Eventually.of_forall fun k => (hW.2.2.2.1 k).continuous).frequently
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set L := lipW lam Lam C₀ (R + M)
  set t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have ht : ∀ m, 0 < t m := fun m => by positivity
  have ht1 : ∀ m, t m ≤ 1 := fun m => by
    simp only [t]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hr0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : ∀ m x, |Lam * t m * ‖u x‖ ^ 2 / 2| ≤ |Lam| * M ^ 2 / 2 * t m := by
    intro m x
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (ht m), abs_two, abs_of_nonneg (sq_nonneg ‖u x‖)]
    have h1 : ‖u x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
    have h2 : |Lam| * t m * ‖u x‖ ^ 2 ≤ |Lam| * t m * M ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by have := ht m; positivity)
    linarith
  have hnorm : Integrable (fun x => ‖u x‖) μ :=
    Integrable.of_bound hu.continuous.norm.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hM x)
  have hloI : ∀ m, Integrable (loF Lam V u (t m)) μ := fun m => by
    obtain ⟨C, hC⟩ := (continuous_loF (Lam := Lam) hVc hu.continuous (t m)).bounded_above_of_compact_support
      (hasCompactSupport_loF huc (t m))
    exact Integrable.of_bound (continuous_loF hVc hu.continuous (t m)).aestronglyMeasurable C
      (Eventually.of_forall hC)
  have hhiI : ∀ m, Integrable (hiF Lam V u (t m)) μ := fun m => by
    obtain ⟨C, hC⟩ := (continuous_hiF (Lam := Lam) hVc hu.continuous (t m)).bounded_above_of_compact_support
      (hasCompactSupport_hiF huc (t m))
    exact Integrable.of_bound (continuous_hiF hVc hu.continuous (t m)).aestronglyMeasurable C
      (Eventually.of_forall hC)
  have hup : ∀ m, ∫ x, divergence u x ∂μ ≤ L * ∫ x, ‖u x‖ ∂μ + |Lam| * M ^ 2 / 2 * t m := by
    intro m
    have hcomp : ∫ x, (L * ‖u x‖ + |Lam| * M ^ 2 / 2 * t m) ∂μ =
        L * ∫ x, ‖u x‖ ∂μ + |Lam| * M ^ 2 / 2 * t m := by
      rw [integral_add (hnorm.const_mul L) (integrable_const _), integral_const_mul,
        integral_const]
      simp
    refine (h m).2.trans (le_trans ?_ (le_of_eq hcomp))
    refine integral_mono (hhiI m) ((hnorm.const_mul L).add (integrable_const _))
      fun x => ?_
    have h1 := abs_quot_le' hW (fun x hx => hR x hx) hM (ht m) (ht1 m) (-1) (Or.inr rfl) x
    have e : hiF Lam V u (t m) x = -((V (x + (-1 * t m) • u x) - V x) / t m) +
        Lam * t m * ‖u x‖ ^ 2 / 2 := by
      simp only [hiF, neg_one_mul, neg_smul, ← sub_eq_add_neg]; ring
    rw [e]
    have := neg_le_abs ((V (x + (-1 * t m) • u x) - V x) / t m)
    have := le_abs_self (Lam * t m * ‖u x‖ ^ 2 / 2)
    have := hsq m x
    linarith
  have hlow : ∀ m, -(L * ∫ x, ‖u x‖ ∂μ) - |Lam| * M ^ 2 / 2 * t m ≤ ∫ x, divergence u x ∂μ := by
    intro m
    have hcomp : ∫ x, (-(L * ‖u x‖) - |Lam| * M ^ 2 / 2 * t m) ∂μ =
        -(L * ∫ x, ‖u x‖ ∂μ) - |Lam| * M ^ 2 / 2 * t m := by
      have i1 : Integrable (fun x => -(L * ‖u x‖)) μ := (hnorm.const_mul L).neg
      rw [integral_sub i1 (integrable_const _), integral_neg,
        integral_const_mul, integral_const]
      simp
    refine le_trans (le_of_eq hcomp.symm) (le_trans ?_ (h m).1)
    refine integral_mono ((hnorm.const_mul L).neg.sub (integrable_const
      (|Lam| * M ^ 2 / 2 * t m))) (hloI m) fun x => ?_
    show -(L * ‖u x‖) - |Lam| * M ^ 2 / 2 * t m ≤ loF Lam V u (t m) x
    have h1 := abs_quot_le' hW (fun x hx => hR x hx) hM (ht m) (ht1 m) 1 (Or.inl rfl) x
    rw [one_mul] at h1
    have := neg_abs_le ((V (x + t m • u x) - V x) / t m)
    have := le_abs_self (Lam * t m * ‖u x‖ ^ 2 / 2)
    have := hsq m x
    simp only [loF]
    linarith
  have hlim : Tendsto (fun m => |Lam| * M ^ 2 / 2 * t m) atTop (𝓝 0) := by
    simpa using hr0.const_mul (|Lam| * M ^ 2 / 2)
  rw [abs_le]
  constructor
  · have := le_of_tendsto' ((tendsto_const_nhds (x := -(L * ∫ x, ‖u x‖ ∂μ))).sub hlim) hlow
    simpa using this
  · have := ge_of_tendsto' ((tendsto_const_nhds (x := L * ∫ x, ‖u x‖ ∂μ)).add hlim) hup
    simpa using this

/-- Extension to all fields supported in `closedBall 0 R` with `|v| ≤ 1`. -/
lemma abs_integral_div_le {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {μ : Measure (OneParticle d)}
    [IsProbabilityMeasure μ] {𝒱 : Set (OneParticle d → OneParticle d)}
    (h𝒱 : ∀ u ∈ 𝒱, ContDiff ℝ ∞ u ∧ HasCompactSupport u)
    (h𝒱d : ∀ (R : ℕ) (v : OneParticle d → OneParticle d), ContDiff ℝ ∞ v →
      tsupport v ⊆ closedBall (0 : OneParticle d) R →
        ∃ u : ℕ → OneParticle d → OneParticle d, (∀ m, u m ∈ 𝒱) ∧
          (∀ m, tsupport (u m) ⊆ closedBall (0 : OneParticle d) R) ∧
          ∀ ε > 0, ∀ᶠ m in atTop, ∀ x, ‖u m x - v x‖ ≤ ε ∧
            ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε)
    (hsand : ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, loF Lam V u (1 / ((m : ℝ) + 1)) x ∂μ ≤ ∫ x, divergence u x ∂μ ∧
        ∫ x, divergence u x ∂μ ≤ ∫ x, hiF Lam V u (1 / ((m : ℝ) + 1)) x ∂μ)
    (R : ℕ) {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v)
    (hvR : tsupport v ⊆ closedBall (0 : OneParticle d) R) (hv1 : ∀ x, ‖v x‖ ≤ 1) :
    |∫ x, divergence v x ∂μ| ≤ lipW lam Lam C₀ ((R : ℝ) + 2) * ∫ x, ‖v x‖ ∂μ := by
  obtain ⟨u, hu𝒱, huR, hconv⟩ := h𝒱d R v hv hvR
  have hvc : HasCompactSupport v :=
    (isCompact_closedBall (0 : OneParticle d) R).of_isClosed_subset (isClosed_tsupport _) hvR
  set L := lipW lam Lam C₀ ((R : ℝ) + 2)
  have hL0 : 0 ≤ L := lipW_nonneg _ _ _ _
  have key : ∀ ε, 0 < ε → ε ≤ 1 → |∫ x, divergence v x ∂μ| ≤
      L * ∫ x, ‖v x‖ ∂μ + (L + d) * ε := by
    intro ε hε hε1
    obtain ⟨m, hm⟩ := (hconv ε hε).exists
    obtain ⟨hum, humc⟩ := h𝒱 _ (hu𝒱 m)
    have hM : ∀ x, ‖u m x‖ ≤ 2 := fun x => by
      have := norm_le_insert' (u m x) (v x)
      have h1 := (hm x).1
      have h2 := hv1 x
      have : ‖u m x‖ ≤ ‖u m x - v x‖ + ‖v x‖ := by
        have := norm_add_le (u m x - v x) (v x); simpa using this
      linarith
    have hRu : ∀ x ∈ tsupport (u m), ‖x‖ ≤ (R : ℝ) := fun x hx => by
      simpa using huR m hx
    have hb := abs_integral_div_le_of_sandwich hW hum humc hRu hM (hsand _ (hu𝒱 m))
    have hdiv : |∫ x, divergence v x ∂μ - ∫ x, divergence (u m) x ∂μ| ≤ d * ε := by
      rw [← integral_sub (integrable_divergence hv hvc μ) (integrable_divergence hum humc μ),
        ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := d * ε)
        (Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (abs_divergence_sub_le x).trans
        (mul_le_mul_of_nonneg_left (hm x).2 (Nat.cast_nonneg d))
    have hnv : Integrable (fun x => ‖v x‖) μ :=
      Integrable.of_bound hv.continuous.norm.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [norm_norm]; exact hv1 x)
    have hnu : Integrable (fun x => ‖u m x‖) μ :=
      Integrable.of_bound hum.continuous.norm.aestronglyMeasurable 2
        (Eventually.of_forall fun x => by rw [norm_norm]; exact hM x)
    have hnorm : ∫ x, ‖u m x‖ ∂μ ≤ ∫ x, ‖v x‖ ∂μ + ε := by
      have hcomp : ∫ x, (‖v x‖ + ε) ∂μ = ∫ x, ‖v x‖ ∂μ + ε := by
        rw [integral_add hnv (integrable_const _), integral_const]; simp
      rw [← hcomp]
      refine integral_mono hnu (hnv.add (integrable_const _)) fun x => ?_
      have := norm_add_le (u m x - v x) (v x)
      simp only [sub_add_cancel] at this
      linarith [(hm x).1]
    have e : ((R : ℝ) + 2) = (R : ℝ) + 2 := rfl
    calc |∫ x, divergence v x ∂μ|
        ≤ |∫ x, divergence (u m) x ∂μ| + d * ε := by
          have := abs_sub_abs_le_abs_sub (∫ x, divergence v x ∂μ) (∫ x, divergence (u m) x ∂μ)
          linarith
      _ ≤ L * ∫ x, ‖u m x‖ ∂μ + d * ε := by gcongr
      _ ≤ L * (∫ x, ‖v x‖ ∂μ + ε) + d * ε := by gcongr
      _ = L * ∫ x, ‖v x‖ ∂μ + (L + d) * ε := by ring
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := min 1 (η / (L + d + 1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hk := key ε hε (min_le_left _ _)
  have : (L + d) * ε ≤ η := by
    have h1 : ε ≤ η / (L + d + 1) := min_le_right _ _
    have h2 : (L + d) * ε ≤ (L + d + 1) * ε := by nlinarith
    have h3 : (L + d + 1) * ε ≤ η := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    linarith
  linarith

end RieszPoincare.EuclidLimFirst
