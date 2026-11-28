import RieszPoincare.Providers.PLimLog.Marked

set_option autoImplicit false

/-!
# Step (c1): `β = 0` absolute continuity (L3539–L3549)

At `β = 0` the marked sandwich reads `∫(loF_t − L|u|) dμ ≤ ∫ div u dμ ≤ ∫(hiF_t + L|u|) dμ`;
with the local Lipschitz bound of the limit well this gives
`|∫ div v dμ| ≤ (L⟨R+2⟩ + L) ∫ |v| dμ` (the source's `∇μ = Fμ`, `|F| ≤ C⟨x⟩`, L3542), and the
audited `absCont_of_div` (translation quasi-invariance; the source's mollified-ratio argument,
L3543–L3549, route as in the audited `betaZeroAC`) concludes `μ ≪ dx`.

Provenance (copy-adapt, same root, by script): `abs_integral_div_le_of_msandwich` and
`abs_integral_div_le_m` are the bodies of `RieszPoincare.EuclidLimFirst.abs_integral_div_le_of_sandwich`
and `abs_integral_div_le`, file `RieszPoincare/Providers/EuclidLimFirst/DivBound.lean`, sha256
`be88815676a27d0f70c42185feac73cb3b511c3141b4b8965a3d490c152195f0`.  Substitutions: the sandwich
premise carries `∓ L_b|u|` (`Lb`); the `hup`/`hlow` steps are split into the audited bounds on
`∫ hiF`, `∫ loF` (`hupF`, `hlowF`, first `trans` with `h` removed) followed by the `L_b` terms;
the constant `L⟨R+M⟩` becomes `L⟨R+M⟩ + L_b` (`L := lipW … + Lb`, `hL0` by `add_nonneg`).
`pBetaZeroAC` follows the audited `betaZeroAC` (BetaZero.lean) with `marked_sandwich`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PLimLog

open RieszPoincare.Providers.PFixedScale RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.WholeMain
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail
  RieszPoincare.EuclidLimFirst

variable {d : ℕ}

/-- From the marked `β = 0` sandwich: `|∫ div u dμ| ≤ (L⟨R+M⟩ + L_b) ∫ |u| dμ`. -/
lemma abs_integral_div_le_of_msandwich {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {μ : Measure (OneParticle d)}
    [IsProbabilityMeasure μ] {u : OneParticle d → OneParticle d} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R M : ℝ} (hR : ∀ x ∈ tsupport u, ‖x‖ ≤ R)
    (hM : ∀ x, ‖u x‖ ≤ M) {Lb : ℝ}
    (h : ∀ m : ℕ, ∫ x, (loF Lam V u (1 / ((m : ℝ) + 1)) x - Lb * ‖u x‖) ∂μ ≤
        ∫ x, divergence u x ∂μ ∧
      ∫ x, divergence u x ∂μ ≤ ∫ x, (hiF Lam V u (1 / ((m : ℝ) + 1)) x + Lb * ‖u x‖) ∂μ) :
    |∫ x, divergence u x ∂μ| ≤ (lipW lam Lam C₀ (R + M) + Lb) * ∫ x, ‖u x‖ ∂μ := by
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
  have hupF : ∀ m, ∫ x, hiF Lam V u (t m) x ∂μ ≤ L * ∫ x, ‖u x‖ ∂μ + |Lam| * M ^ 2 / 2 * t m := by
    intro m
    have hcomp : ∫ x, (L * ‖u x‖ + |Lam| * M ^ 2 / 2 * t m) ∂μ =
        L * ∫ x, ‖u x‖ ∂μ + |Lam| * M ^ 2 / 2 * t m := by
      rw [integral_add (hnorm.const_mul L) (integrable_const _), integral_const_mul,
        integral_const]
      simp
    refine le_trans ?_ (le_of_eq hcomp)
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
  have hlowF : ∀ m, -(L * ∫ x, ‖u x‖ ∂μ) - |Lam| * M ^ 2 / 2 * t m ≤ ∫ x, loF Lam V u (t m) x ∂μ := by
    intro m
    have hcomp : ∫ x, (-(L * ‖u x‖) - |Lam| * M ^ 2 / 2 * t m) ∂μ =
        -(L * ∫ x, ‖u x‖ ∂μ) - |Lam| * M ^ 2 / 2 * t m := by
      have i1 : Integrable (fun x => -(L * ‖u x‖)) μ := (hnorm.const_mul L).neg
      rw [integral_sub i1 (integrable_const _), integral_neg,
        integral_const_mul, integral_const]
      simp
    refine le_trans (le_of_eq hcomp.symm) ?_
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
  have hup : ∀ m, ∫ x, divergence u x ∂μ ≤
      (L + Lb) * ∫ x, ‖u x‖ ∂μ + |Lam| * M ^ 2 / 2 * t m := fun m => by
    have h2 := (h m).2
    rw [integral_add (hhiI m) (hnorm.const_mul Lb), integral_const_mul] at h2
    have := hupF m
    linarith
  have hlow : ∀ m, -((L + Lb) * ∫ x, ‖u x‖ ∂μ) - |Lam| * M ^ 2 / 2 * t m ≤
      ∫ x, divergence u x ∂μ := fun m => by
    have h1 := (h m).1
    rw [integral_sub (hloI m) (hnorm.const_mul Lb), integral_const_mul] at h1
    have := hlowF m
    linarith
  have hlim : Tendsto (fun m => |Lam| * M ^ 2 / 2 * t m) atTop (𝓝 0) := by
    simpa using hr0.const_mul (|Lam| * M ^ 2 / 2)
  rw [abs_le]
  constructor
  · have := le_of_tendsto' ((tendsto_const_nhds (x := -((L + Lb) * ∫ x, ‖u x‖ ∂μ))).sub hlim) hlow
    simpa using this
  · have := ge_of_tendsto' ((tendsto_const_nhds (x := (L + Lb) * ∫ x, ‖u x‖ ∂μ)).add hlim) hup
    simpa using this

/-- Extension to all fields supported in `closedBall 0 R` with `|v| ≤ 1`. -/
lemma abs_integral_div_le_m {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {μ : Measure (OneParticle d)}
    [IsProbabilityMeasure μ] {𝒱 : Set (OneParticle d → OneParticle d)}
    (h𝒱 : ∀ u ∈ 𝒱, ContDiff ℝ ∞ u ∧ HasCompactSupport u)
    (h𝒱d : ∀ (R : ℕ) (v : OneParticle d → OneParticle d), ContDiff ℝ ∞ v →
      tsupport v ⊆ closedBall (0 : OneParticle d) R →
        ∃ u : ℕ → OneParticle d → OneParticle d, (∀ m, u m ∈ 𝒱) ∧
          (∀ m, tsupport (u m) ⊆ closedBall (0 : OneParticle d) R) ∧
          ∀ ε > 0, ∀ᶠ m in atTop, ∀ x, ‖u m x - v x‖ ≤ ε ∧
            ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε)
    {Lb : ℝ} (hLb : 0 ≤ Lb)
    (hsand : ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, (loF Lam V u (1 / ((m : ℝ) + 1)) x - Lb * ‖u x‖) ∂μ ≤ ∫ x, divergence u x ∂μ ∧
        ∫ x, divergence u x ∂μ ≤ ∫ x, (hiF Lam V u (1 / ((m : ℝ) + 1)) x + Lb * ‖u x‖) ∂μ)
    (R : ℕ) {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v)
    (hvR : tsupport v ⊆ closedBall (0 : OneParticle d) R) (hv1 : ∀ x, ‖v x‖ ≤ 1) :
    |∫ x, divergence v x ∂μ| ≤ (lipW lam Lam C₀ ((R : ℝ) + 2) + Lb) * ∫ x, ‖v x‖ ∂μ := by
  obtain ⟨u, hu𝒱, huR, hconv⟩ := h𝒱d R v hv hvR
  have hvc : HasCompactSupport v :=
    (isCompact_closedBall (0 : OneParticle d) R).of_isClosed_subset (isClosed_tsupport _) hvR
  set L := lipW lam Lam C₀ ((R : ℝ) + 2) + Lb
  have hL0 : 0 ≤ L := add_nonneg (lipW_nonneg _ _ _ _) hLb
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
    have hb := abs_integral_div_le_of_msandwich hW hum humc hRu hM (hsand _ (hu𝒱 m))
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


/-- **Step (c1): `PBetaZeroACStmt`** (L3539–L3549). -/
theorem pBetaZeroAC : PBetaZeroACStmt := by
  intro d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hmom hβ σ hσ Θ hΘ hlaw
  obtain ⟨t₀, C, ht₀, htd, hm⟩ := hmom
  have hD := limData_of_pMacroSetting hset ht₀ htd hm hσ
  have hW := wellSeq_of_pMacroSetting hset
  have hL : 0 ≤ L := hset.1.2.1
  have hV₀ : ∀ k, SmoothWellClass d lam Lam C₀ (V₀s (σ k)) := fun k => (hset.2.2.2.2.1.1 _).1
  have hw : ∀ k, SmoothBackground d L α (ws (σ k)) := fun k => (hset.2.2.2.2.1.2.1 _).1
  have hVlim : TendstoLocallyUniformly (fun k => V₀s (σ k)) V₀ atTop := by
    intro u hu x
    obtain ⟨t, ht, h⟩ := hset.2.2.2.2.1.2.2 u hu x
    exact ⟨t, ht, hσ.tendsto_atTop.eventually h⟩
  have hVc : Continuous V₀ :=
    hW.2.2.2.2.2.2.2.continuous
      (Eventually.of_forall fun k => (hW.2.2.2.1 k).continuous).frequently
  have hlaw' : LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k))
      (pertWell (V₀s (σ k)) (ws (σ k))) (f (σ k))) Θ := hlaw
  obtain ⟨𝒱, h𝒱c, h𝒱, h𝒱d⟩ := exists_countable_dense_fields (d := d)
  have hsand : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, (loF Lam V₀ u (1 / ((m : ℝ) + 1)) x - L * ‖u x‖) ∂(μ : Measure (OneParticle d)) ≤
          Hval s b β u (μ : Measure (OneParticle d)) ∧
        Hval s b β u (μ : Measure (OneParticle d)) ≤
          ∫ x, (hiF Lam V₀ u (1 / ((m : ℝ) + 1)) x + L * ‖u x‖) ∂(μ : Measure (OneParticle d)) := by
    rw [ae_ball_iff h𝒱c]
    intro u hu
    rw [ae_all_iff]
    intro m
    exact marked_sandwich hD hV₀ hw hVlim hVc hlaw' (h𝒱 u hu).1 (h𝒱 u hu).2 (by positivity)
  filter_upwards [hsand] with μ hμs
  have hH : ∀ u, Hval s b β u (μ : Measure (OneParticle d)) =
      ∫ x, divergence u x ∂(μ : Measure (OneParticle d)) := fun u => by
    simp [Hval, hβ]
  have hsand' : ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, (loF Lam V₀ u (1 / ((m : ℝ) + 1)) x - L * ‖u x‖) ∂(μ : Measure (OneParticle d)) ≤
          ∫ x, divergence u x ∂(μ : Measure (OneParticle d)) ∧
        ∫ x, divergence u x ∂(μ : Measure (OneParticle d)) ≤
          ∫ x, (hiF Lam V₀ u (1 / ((m : ℝ) + 1)) x + L * ‖u x‖) ∂(μ : Measure (OneParticle d)) :=
    fun u hu m => by rw [← hH u]; exact hμs u hu m
  exact absCont_of_div (K := fun R : ℕ => lipW lam Lam C₀ ((R : ℝ) + 2) + L)
    (fun R => add_nonneg (lipW_nonneg _ _ _ _) hL)
    (fun R v hv hvR hv1 => abs_integral_div_le_m hW h𝒱 h𝒱d hL hsand' R hv hvR hv1)

end RieszPoincare.Providers.PLimLog
