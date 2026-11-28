import RieszPoincare.Providers.LD2.Cyl

set_option autoImplicit false

/-!
# LD-2b `LD2CylLscStep` (E-62)

`ld2CylLsc : LD2CylLscStep`.  For an integrable weight `w ≥ 0` (reduced to a measurable one),
along a cylinder law limit `Θ` of tagged empirical measures:

1. `HL_tendsto`: `H_L(μ) = ∫ w|(χ_L μ)^|² → ∫ w|μ̂|²` as `L → ∞` for every `μ` of mass `≤ 1`;
2. `HL_cyl_tendsto`: `E_{ν_k}[H_L(μ̃)] → E_Θ[H_L(μ)]` (frequency by frequency through
   `CylLawLimit`, then dominated convergence in `ζ`);
3. `HL_le`: `H_L(μ̃) ≤ ∫ w|μ̃̂|² + 2η + ‖w‖₁(π/(2L))²r²/2` (IMS, `ims_le`);
4. Fatou in `L`, then `η ↓ 0`.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace RieszPoincare.Providers.LD2

open RieszPoincare.Providers.BPFixed RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

lemma normSq_eq_Qf_one (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (ζ : OneParticle d) :
    ‖charFun μ ζ‖ ^ 2 = Qf (fun _ => 1) μ ζ := by
  rw [norm_charFun_sq]; simp [Qf, cosT, sinT]

lemma abs_integral_trig_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (hμ1 : μ Set.univ ≤ 1) {f : OneParticle d → ℝ} (hf1 : ∀ x, |f x| ≤ 1) (g : ℝ → ℝ)
    (hg1 : ∀ u, |g u| ≤ 1) (ζ : OneParticle d) : |∫ x, f x * g ⟪x, ζ⟫ ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    calc |f x| * |g ⟪x, ζ⟫| ≤ 1 * 1 := mul_le_mul (hf1 x) (hg1 _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [one_mul]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

lemma Qf_le_two (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {f : OneParticle d → ℝ} (hf1 : ∀ x, |f x| ≤ 1) (ζ : OneParticle d) : Qf f μ ζ ≤ 2 := by
  have h1 := abs_integral_trig_le μ hμ1 hf1 Real.cos Real.abs_cos_le_one ζ
  have h2 := abs_integral_trig_le μ hμ1 hf1 Real.sin Real.abs_sin_le_one ζ
  unfold Qf
  have a1 : (∫ x, f x * Real.cos ⟪x, ζ⟫ ∂μ) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (∫ x, f x * Real.cos ⟪x, ζ⟫ ∂μ)]
  have a2 : (∫ x, f x * Real.sin ⟪x, ζ⟫ ∂μ) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (∫ x, f x * Real.sin ⟪x, ζ⟫ ∂μ)]
  linarith

lemma continuous_integral_trig (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    {f : OneParticle d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {g : ℝ → ℝ}
    (hg : Continuous g) (hg1 : ∀ u, |g u| ≤ 1) :
    Continuous fun ζ : OneParticle d => ∫ x, f x * g ⟪x, ζ⟫ ∂μ := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun ζ => (integrable_mul_trig μ hf hf1 hg hg1 ζ).1)
    (fun ζ => Eventually.of_forall fun x => ?_) (integrable_const _)
    (Eventually.of_forall fun x => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul]
  calc |f x| * |g ⟪x, ζ⟫| ≤ 1 * 1 := mul_le_mul (hf1 x) (hg1 _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma continuous_Qf (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    {f : OneParticle d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) :
    Continuous (Qf f μ) := by
  unfold Qf
  exact ((continuous_integral_trig μ hf hf1 Real.continuous_cos Real.abs_cos_le_one).pow 2).add
    ((continuous_integral_trig μ hf hf1 Real.continuous_sin Real.abs_sin_le_one).pow 2)

lemma integrable_wQf' (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {w : OneParticle d → ℝ} (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ)
    {f : OneParticle d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) :
    Integrable fun ζ => w ζ * Qf f μ ζ := by
  refine (hw.mul_const 2).mono' (hw.1.mul (continuous_Qf μ hf hf1).aestronglyMeasurable)
    (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 ζ), abs_of_nonneg (Qf_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (Qf_le_two μ hμ1 hf1 ζ) (hw0 ζ)

lemma lintegral_wQf (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {w : OneParticle d → ℝ} (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ)
    {f : OneParticle d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) :
    ∫⁻ ζ, ENNReal.ofReal (w ζ * Qf f μ ζ) = ENNReal.ofReal (∫ ζ, w ζ * Qf f μ ζ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_wQf' μ hμ1 hw hw0 hf hf1)
    (Eventually.of_forall fun ζ => mul_nonneg (hw0 ζ) (Qf_nonneg _ _ _))).symm

lemma abs_chiL_le (L : ℝ) (x : OneParticle d) : |chiL L x| ≤ 1 := by
  rw [abs_of_nonneg (chiL_nonneg L x)]; exact chiL_le_one L x

lemma abs_one_le (x : OneParticle d) : |(fun _ : OneParticle d => (1 : ℝ)) x| ≤ 1 := (abs_one).le

/-- `fourierW w μ = ∫ w Q_1` on the mass unit ball, in real form. -/
lemma fourierW_eq_Q (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {w : OneParticle d → ℝ} (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ) :
    fourierW w μ = ENNReal.ofReal (∫ ζ, w ζ * Qf (fun _ => 1) μ ζ) := by
  rw [← lintegral_wQf μ hμ1 hw hw0 measurable_const abs_one_le]
  unfold fourierW
  simp_rw [normSq_eq_Qf_one μ]

/-- `H_L ≤ ∫ w|μ̂|² + e` (IMS). -/
lemma HL_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {w : OneParticle d → ℝ} (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ) {L : ℝ} (hL : 0 < L)
    {η r : ℝ} (hη : 0 ≤ η) (hr : ∀ z : OneParticle d, r ≤ ‖z‖ → |wHat w z| ≤ η) :
    HL w L μ ≤ fourierW w μ +
      ENNReal.ofReal (2 * η + (∫ ζ, |w ζ|) * (π / (2 * L)) ^ 2 * r ^ 2 / 2) := by
  rw [HL_eq μ hμ1, lintegral_wQf μ hμ1 hw hw0 (measurable_chiL L) (abs_chiL_le L),
    fourierW_eq_Q μ hμ1 hw hw0]
  exact (ENNReal.ofReal_le_ofReal (ims_le μ hμ1 hw hw0 hL hη hr)).trans ENNReal.ofReal_add_le

/-- `H_{n+1}(μ) → ∫ w|μ̂|²`. -/
lemma HL_tendsto (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {w : OneParticle d → ℝ} (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ) :
    Tendsto (fun n : ℕ => HL w ((n : ℝ) + 1) μ) atTop (𝓝 (fourierW w μ)) := by
  have e : ∀ n : ℕ, HL w ((n : ℝ) + 1) μ =
      ENNReal.ofReal (∫ ζ, w ζ * Qf (chiL ((n : ℝ) + 1)) μ ζ) := fun n => by
    rw [HL_eq μ hμ1, lintegral_wQf μ hμ1 hw hw0 (measurable_chiL _) (abs_chiL_le _)]
  simp_rw [e]
  rw [fourierW_eq_Q μ hμ1 hw hw0]
  refine ENNReal.tendsto_ofReal ?_
  -- inner limits
  have hin : ∀ (g : ℝ → ℝ), Continuous g → (∀ u, |g u| ≤ 1) → ∀ ζ : OneParticle d,
      Tendsto (fun n : ℕ => ∫ x, chiL ((n : ℝ) + 1) x * g ⟪x, ζ⟫ ∂μ) atTop
        (𝓝 (∫ x, (fun _ : OneParticle d => (1 : ℝ)) x * g ⟪x, ζ⟫ ∂μ)) := by
    intro g hg hg1 ζ
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (integrable_mul_trig μ (measurable_chiL _) (abs_chiL_le _) hg hg1 ζ).1)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      calc |chiL ((n : ℝ) + 1) x| * |g ⟪x, ζ⟫| ≤ 1 * 1 :=
            mul_le_mul (abs_chiL_le _ x) (hg1 _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖x‖
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have : ‖x‖ ≤ (n : ℝ) + 1 := by
        have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [chiL_eq_one (by positivity) this]
  refine tendsto_integral_of_dominated_convergence (fun ζ => w ζ * 2)
    (fun n => (integrable_wQf' μ hμ1 hw hw0 (measurable_chiL _) (abs_chiL_le _)).1)
    (hw.mul_const 2) (fun n => Eventually.of_forall fun ζ => ?_)
    (Eventually.of_forall fun ζ => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 ζ), abs_of_nonneg (Qf_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (Qf_le_two μ hμ1 (abs_chiL_le _) ζ) (hw0 ζ)
  · unfold Qf
    exact tendsto_const_nhds.mul
      (((hin Real.cos Real.continuous_cos Real.abs_cos_le_one ζ).pow 2).add
        ((hin Real.sin Real.continuous_sin Real.abs_sin_le_one ζ).pow 2))

lemma continuous_Phi_tag_at {N : ℕ} (hN : 0 < N) (L : ℝ) (ζ : OneParticle d) :
    Continuous fun X : ParticleConfig d N => PhiFn (pr4 L (tagMeasure X) ζ) :=
  (continuous_Phi_tag hN L).comp (f := fun X : ParticleConfig d N => (X, ζ))
    (continuous_id.prodMk continuous_const)

lemma continuous_Phi_tag_at' {N : ℕ} (hN : 0 < N) (L : ℝ) (X : ParticleConfig d N) :
    Continuous fun ζ : OneParticle d => PhiFn (pr4 L (tagMeasure X) ζ) :=
  (continuous_Phi_tag hN L).comp (f := fun ζ : OneParticle d => (X, ζ))
    (continuous_const.prodMk continuous_id)

lemma measurable_Phi_capM_at (L : ℝ) (ζ : OneParticle d) :
    Measurable fun μ : Measure (OneParticle d) => PhiFn (pr4 L (capM μ) ζ) :=
  (measurable_Phi_capM L).comp (f := fun μ : Measure (OneParticle d) => (μ, ζ))
    (measurable_id.prodMk measurable_const)

/-- **Cylinder passage** of `H_L`. -/
lemma HL_cyl_tendsto {N : ℕ → ℕ} {ν : ∀ k, Measure (ParticleConfig d (N k))}
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (hN : ∀ k, 0 < N k)
    {Θ : Measure (Measure (OneParticle d))} [IsProbabilityMeasure Θ]
    (hmass : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) (hcyl : CylLawLimit ν Θ)
    {w : OneParticle d → ℝ} (hwm : Measurable w) (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ)
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun k => ∫⁻ X, HL w L (tagMeasure X) ∂(ν k)) atTop (𝓝 (∫⁻ μ, HL w L μ ∂Θ)) := by
  -- the limit side
  have hjm := measurable_Phi_capM (d := d) L
  have hΦm : ∀ ζ, Measurable fun μ : Measure (OneParticle d) => PhiFn (pr4 L (capM μ) ζ) :=
    measurable_Phi_capM_at L
  have hR : ∫⁻ μ, HL w L μ ∂Θ = ∫⁻ ζ, ENNReal.ofReal (w ζ) *
      ENNReal.ofReal (∫ μ, PhiFn (pr4 L μ ζ) ∂Θ) := by
    rw [lintegral_congr_ae (hmass.mono fun μ hμ => by
      show HL w L μ = HL w L (capM μ); rw [capM_of_le hμ])]
    unfold HL
    have hjΘ : Measurable fun q : Measure (OneParticle d) × OneParticle d =>
        ENNReal.ofReal (w q.2 * PhiFn (pr4 L (capM q.1) q.2)) :=
      ENNReal.measurable_ofReal.comp ((hwm.comp measurable_snd).mul hjm)
    rw [lintegral_lintegral_swap hjΘ.aemeasurable]
    refine lintegral_congr fun ζ => ?_
    have hI : Integrable (fun μ : Measure (OneParticle d) => PhiFn (pr4 L (capM μ) ζ)) Θ :=
      (integrable_const (2 : ℝ)).mono' (hΦm ζ).aestronglyMeasurable
        (Eventually.of_forall fun μ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (PhiFn_mem _).1]; exact (PhiFn_mem _).2)
    have hcap : ∫ μ, PhiFn (pr4 L μ ζ) ∂Θ = ∫ μ, PhiFn (pr4 L (capM μ) ζ) ∂Θ :=
      integral_congr_ae (hmass.mono fun μ hμ => by simp only [capM_of_le hμ])
    rw [hcap, ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun μ => (PhiFn_mem _).1), ← lintegral_const_mul (ENNReal.ofReal (w ζ))
        (show Measurable fun μ : Measure (OneParticle d) =>
          ENNReal.ofReal (PhiFn (pr4 L (capM μ) ζ)) from
          ENNReal.measurable_ofReal.comp (hΦm ζ))]
    refine lintegral_congr fun μ => ?_
    rw [ENNReal.ofReal_mul (hw0 ζ)]
  rw [hR]
  -- the pre-limit side
  have hjk : ∀ k, Measurable fun q : ParticleConfig d (N k) × OneParticle d =>
      ENNReal.ofReal (w q.2 * PhiFn (pr4 L (tagMeasure q.1) q.2)) := fun k =>
    ENNReal.measurable_ofReal.comp ((hwm.comp measurable_snd).mul
      (continuous_Phi_tag (hN k) L).measurable)
  have hL' : ∀ k, ∫⁻ X, HL w L (tagMeasure X) ∂(ν k) = ∫⁻ ζ, ENNReal.ofReal (w ζ) *
      ENNReal.ofReal (∫ X, PhiFn (pr4 L (tagMeasure X) ζ) ∂(ν k)) := by
    intro k
    unfold HL
    rw [lintegral_lintegral_swap (hjk k).aemeasurable]
    refine lintegral_congr fun ζ => ?_
    have hc : Continuous fun X : ParticleConfig d (N k) => PhiFn (pr4 L (tagMeasure X) ζ) :=
      continuous_Phi_tag_at (hN k) L ζ
    have hI : Integrable (fun X : ParticleConfig d (N k) => PhiFn (pr4 L (tagMeasure X) ζ))
        (ν k) :=
      (integrable_const (2 : ℝ)).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (PhiFn_mem _).1]; exact (PhiFn_mem _).2)
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun X => (PhiFn_mem _).1),
      ← lintegral_const_mul (ENNReal.ofReal (w ζ))
        (show Measurable fun X : ParticleConfig d (N k) =>
          ENNReal.ofReal (PhiFn (pr4 L (tagMeasure X) ζ)) from
          ENNReal.measurable_ofReal.comp hc.measurable)]
    refine lintegral_congr fun X => ?_
    rw [ENNReal.ofReal_mul (hw0 ζ)]
  simp_rw [hL']
  refine tendsto_lintegral_of_dominated_convergence (fun ζ => ENNReal.ofReal (w ζ * 2))
    (fun k => ?_) (fun k => Eventually.of_forall fun ζ => ?_) ?_
    (Eventually.of_forall fun ζ => ?_)
  · -- measurability in `ζ`
    have hcont : Continuous fun ζ : OneParticle d =>
        ∫ X, PhiFn (pr4 L (tagMeasure X) ζ) ∂(ν k) := by
      have := hν k
      refine continuous_of_dominated (bound := fun _ => 2)
        (fun ζ => (continuous_Phi_tag_at (hN k) L ζ).aestronglyMeasurable)
        (fun ζ => Eventually.of_forall fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (PhiFn_mem _).1]; exact (PhiFn_mem _).2)
        (integrable_const _) (Eventually.of_forall fun X => ?_)
      exact continuous_Phi_tag_at' (hN k) L X
    exact (ENNReal.measurable_ofReal.comp hwm).mul
      (ENNReal.measurable_ofReal.comp hcont.measurable)
  · -- domination
    have := hν k
    show ENNReal.ofReal (w ζ) * ENNReal.ofReal (∫ X, PhiFn (pr4 L (tagMeasure X) ζ) ∂(ν k)) ≤
      ENNReal.ofReal (w ζ * 2)
    rw [ENNReal.ofReal_mul (hw0 ζ)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    calc ∫ X, PhiFn (pr4 L (tagMeasure X) ζ) ∂(ν k) ≤ ∫ _X, (2 : ℝ) ∂(ν k) :=
          integral_mono_of_nonneg (Eventually.of_forall fun X => (PhiFn_mem _).1)
            (integrable_const _) (Eventually.of_forall fun X => (PhiFn_mem _).2)
      _ = 2 := by simp
  · rw [← ofReal_integral_eq_lintegral_ofReal (hw.mul_const 2)
      (Eventually.of_forall fun ζ => mul_nonneg (hw0 ζ) zero_le_two)]
    exact ENNReal.ofReal_ne_top
  · -- the frequency-wise limit
    refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (Or.inr ENNReal.ofReal_ne_top)
    have := hcyl 4 (phi4 L ζ) (ccNonneg_phi4 hL ζ) PhiB
    simp only [PhiB_apply] at this
    exact this

/-- LD-2b for a measurable weight. -/
lemma lsc_of_measurable {N : ℕ → ℕ} {ν : ∀ k, Measure (ParticleConfig d (N k))}
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (hN : ∀ k, 0 < N k)
    {Θ : Measure (Measure (OneParticle d))} [IsProbabilityMeasure Θ]
    (hmass : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) (hcyl : CylLawLimit ν Θ)
    {w : OneParticle d → ℝ} (hwm : Measurable w) (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ) :
    ∫⁻ μ, fourierW w μ ∂Θ ≤ liminf (fun k => ∫⁻ X, fourierW w (tagMeasure X) ∂(ν k)) atTop := by
  set ℓ := liminf (fun k => ∫⁻ X, fourierW w (tagMeasure X) ∂(ν k)) atTop with hℓ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set η : ℝ := (ε : ℝ) / 3 with hηdef
  have hη : 0 < η := by rw [hηdef]; have : (0 : ℝ) < ε := by exact_mod_cast hε
                        positivity
  obtain ⟨r, hr⟩ := wHat_small hw hη
  set W := ∫ ζ, |w ζ| with hW
  have hlimL : Tendsto (fun n : ℕ => W * (π / (2 * ((n : ℝ) + 1))) ^ 2 * r ^ 2 / 2) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => π / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop := by
        refine Tendsto.const_mul_atTop two_pos ?_
        exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop this
    have := ((h1.pow 2).const_mul W).mul_const (r ^ 2)
    simpa using this.div_const 2
  have hevL : ∀ᶠ n : ℕ in atTop, W * (π / (2 * ((n : ℝ) + 1))) ^ 2 * r ^ 2 / 2 ≤ η :=
    hlimL.eventually (Iic_mem_nhds hη)
  have hc : ENNReal.ofReal (3 * η) = (ε : ℝ≥0∞) := by
    rw [hηdef, show 3 * ((ε : ℝ) / 3) = ε by ring, ENNReal.ofReal_coe_nnreal]
  -- pointwise IMS for large `n`
  have hpt : ∀ᶠ n : ℕ in atTop, ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 →
      HL w ((n : ℝ) + 1) μ ≤ fourierW w μ + (ε : ℝ≥0∞) := by
    filter_upwards [hevL] with n hn μ hμ1
    have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ1 ENNReal.one_lt_top⟩
    refine (HL_le μ hμ1 hw hw0 (by positivity) hη.le hr).trans ?_
    rw [← hc]
    gcongr
    linarith
  -- the limit of `H_{n+1}` for large `n`
  have hbig : ∀ᶠ n : ℕ in atTop, ∫⁻ μ, HL w ((n : ℝ) + 1) μ ∂Θ ≤ ℓ + ε := by
    filter_upwards [hpt] with n hn
    have hlim := HL_cyl_tendsto hν hN hmass hcyl hwm hw hw0 (L := (n : ℝ) + 1) (by positivity)
    rw [← hlim.liminf_eq]
    calc liminf (fun k => ∫⁻ X, HL w ((n : ℝ) + 1) (tagMeasure X) ∂(ν k)) atTop
        ≤ liminf (fun k => ∫⁻ X, fourierW w (tagMeasure X) ∂(ν k) + (ε : ℝ≥0∞)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
          have := hν k
          calc ∫⁻ X, HL w ((n : ℝ) + 1) (tagMeasure X) ∂(ν k)
              ≤ ∫⁻ X, (fourierW w (tagMeasure X) + (ε : ℝ≥0∞)) ∂(ν k) :=
                lintegral_mono fun X => hn _ (tagMeasure_univ_le X)
            _ ≤ ∫⁻ X, fourierW w (tagMeasure X) ∂(ν k) + (ε : ℝ≥0∞) := by
                rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ,
                  mul_one]
      _ = ℓ + ε := liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
  calc ∫⁻ μ, fourierW w μ ∂Θ
      = ∫⁻ μ, liminf (fun n : ℕ => HL w ((n : ℝ) + 1) μ) atTop ∂Θ := by
        refine lintegral_congr_ae (hmass.mono fun μ hμ1 => ?_)
        have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ1 ENNReal.one_lt_top⟩
        exact (HL_tendsto μ hμ1 hw hw0).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ μ, HL w ((n : ℝ) + 1) μ ∂Θ) atTop :=
        lintegral_liminf_le' fun n => aemeasurable_HL hwm _ hmass
    _ ≤ liminf (fun _ : ℕ => ℓ + ε) atTop := liminf_le_liminf hbig
    _ = ℓ + ε := liminf_const _

/-- **LD-2b** `LD2CylLscStep`. -/
theorem ld2CylLsc : LD2CylLscStep := by
  intro d N ν hν hN Θ hΘ hmass hcyl w hw hw0
  set w' : OneParticle d → ℝ := fun ζ => max (hw.1.mk w ζ) 0 with hw'
  have hw'm : Measurable w' := hw.1.stronglyMeasurable_mk.measurable.max measurable_const
  have hae : w =ᵐ[volume] w' := by
    filter_upwards [hw.1.ae_eq_mk] with ζ hζ
    simp only [hw', ← hζ, max_eq_left (hw0 ζ)]
  have hw'I : Integrable w' := hw.congr hae
  have hw'0 : ∀ ζ, 0 ≤ w' ζ := fun ζ => le_max_right _ _
  have hF : ∀ μ : Measure (OneParticle d), fourierW w μ = fourierW w' μ := fun μ =>
    lintegral_congr_ae (hae.mono fun ζ hζ => by simp only [hζ])
  simp_rw [hF]
  exact lsc_of_measurable hν hN hmass hcyl hw'm hw'I hw'0

end RieszPoincare.Providers.LD2
