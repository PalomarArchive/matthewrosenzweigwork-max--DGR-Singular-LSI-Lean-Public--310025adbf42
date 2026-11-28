import RieszPoincare.Providers.LD2.Ims

set_option autoImplicit false

/-!
# LD-2b, part 2: the localised energy as a cylinder functional (E-62)

For fixed `L` and frequency `ζ`, `|(χ_L μ)^(ζ)|² = Φ(⟨μ,φ₀⟩, …, ⟨μ,φ₃⟩)` with the four
nonnegative tests `φ_i = (±χ_L cos⟨·,ζ⟩)⁺, (±χ_L sin⟨·,ζ⟩)⁺ ∈ C_c` and the bounded continuous
`Φ(u) = (c(u₀) − c(u₁))² + (c(u₂) − c(u₃))²`, `c = clamp to [0,1]`, for every measure of mass
`≤ 1` (`Qf_eq_cyl`).  `H_L(μ) = ∫ w(ζ) Φ(…) dζ` (`HL`) is then measurable on the mass unit ball.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace RieszPoincare.Providers.LD2

open RieszPoincare.Providers.BPFixed RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

/-! ### The four tests -/

/-- `sgn i = ±1`. -/
def sgn4 (i : Fin 4) : ℝ := if i.val % 2 = 0 then 1 else -1

/-- `trig i = cos` for `i < 2`, `sin` otherwise. -/
noncomputable def trig4 (i : Fin 4) : ℝ → ℝ := if i.val < 2 then Real.cos else Real.sin

lemma continuous_trig4 (i : Fin 4) : Continuous (trig4 i) := by
  unfold trig4; split_ifs
  · exact Real.continuous_cos
  · exact Real.continuous_sin

lemma abs_trig4_le (i : Fin 4) (u : ℝ) : |trig4 i u| ≤ 1 := by
  unfold trig4; split_ifs
  · exact Real.abs_cos_le_one u
  · exact Real.abs_sin_le_one u

lemma abs_sgn4 (i : Fin 4) : |sgn4 i| = 1 := by
  unfold sgn4; split_ifs <;> simp

/-- `φ_i(x) = max(sgn_i χ_L(x) trig_i⟨x,ζ⟩, 0)`. -/
noncomputable def phi4 (L : ℝ) (ζ : OneParticle d) (i : Fin 4) (x : OneParticle d) : ℝ :=
  max (sgn4 i * (chiL L x * trig4 i ⟪x, ζ⟫)) 0

lemma continuous_phi4_uncurry (L : ℝ) (i : Fin 4) :
    Continuous fun q : OneParticle d × OneParticle d => phi4 L q.2 i q.1 := by
  unfold phi4
  exact (continuous_const.mul (((continuous_chiL L).comp continuous_fst).mul
    ((continuous_trig4 i).comp (continuous_fst.inner continuous_snd)))).max continuous_const

lemma continuous_phi4 (L : ℝ) (ζ : OneParticle d) (i : Fin 4) : Continuous (phi4 L ζ i) := by
  unfold phi4
  exact (continuous_const.mul ((continuous_chiL L).mul
    ((continuous_trig4 i).comp (continuous_id.inner continuous_const)))).max continuous_const

lemma phi4_zero (L : ℝ) (ζ : OneParticle d) :
    phi4 L ζ 0 = fun x => max (chiL L x * Real.cos ⟪x, ζ⟫) 0 := by
  funext x; simp [phi4, sgn4, trig4]

lemma phi4_one (L : ℝ) (ζ : OneParticle d) :
    phi4 L ζ 1 = fun x => max (-(chiL L x * Real.cos ⟪x, ζ⟫)) 0 := by
  funext x; simp [phi4, sgn4, trig4]

lemma phi4_two (L : ℝ) (ζ : OneParticle d) :
    phi4 L ζ 2 = fun x => max (chiL L x * Real.sin ⟪x, ζ⟫) 0 := by
  funext x; simp [phi4, sgn4, trig4]

lemma phi4_three (L : ℝ) (ζ : OneParticle d) :
    phi4 L ζ 3 = fun x => max (-(chiL L x * Real.sin ⟪x, ζ⟫)) 0 := by
  funext x; simp [phi4, sgn4, trig4]

lemma phi4_nonneg (L : ℝ) (ζ : OneParticle d) (i : Fin 4) (x : OneParticle d) :
    0 ≤ phi4 L ζ i x := le_max_right _ _

lemma abs_kern4_le (L : ℝ) (ζ : OneParticle d) (i : Fin 4) (x : OneParticle d) :
    |sgn4 i * (chiL L x * trig4 i ⟪x, ζ⟫)| ≤ 1 := by
  rw [abs_mul, abs_sgn4, one_mul, abs_mul, abs_of_nonneg (chiL_nonneg L x)]
  calc chiL L x * |trig4 i ⟪x, ζ⟫| ≤ 1 * 1 :=
        mul_le_mul (chiL_le_one L x) (abs_trig4_le i _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma phi4_le_one (L : ℝ) (ζ : OneParticle d) (i : Fin 4) (x : OneParticle d) :
    phi4 L ζ i x ≤ 1 :=
  max_le ((le_abs_self _).trans (abs_kern4_le L ζ i x)) zero_le_one

lemma ccNonneg_phi4 {L : ℝ} (hL : 0 < L) (ζ : OneParticle d) (i : Fin 4) :
    CcNonneg (phi4 L ζ i) := by
  refine ⟨continuous_phi4 L ζ i, ?_, phi4_nonneg L ζ i⟩
  refine (hasCompactSupport_chiL hL).mono' fun x hx => ?_
  by_contra h
  have h0 : chiL L x = 0 := image_eq_zero_of_notMem_tsupport h
  apply hx
  simp [phi4, h0]

/-! ### Pairings and the clamp -/

lemma ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

lemma tagPairing_phi4_mem (μ : Measure (OneParticle d)) (hμ1 : μ Set.univ ≤ 1) (L : ℝ)
    (ζ : OneParticle d) (i : Fin 4) :
    0 ≤ tagPairing μ (phi4 L ζ i) ∧ tagPairing μ (phi4 L ζ i) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold tagPairing
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  calc ∫⁻ x, ENNReal.ofReal (phi4 L ζ i x) ∂μ ≤ ∫⁻ _x, 1 ∂μ :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (phi4_le_one L ζ i x)
    _ = μ Set.univ := lintegral_one
    _ ≤ 1 := hμ1

/-- `∫ sgn·χ trig dμ = ⟨μ,φ_i⟩ − ⟨μ,φ_{i+1}⟩` for the two signs of a pair. -/
lemma integral_eq_pairing_sub (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (f : OneParticle d → ℝ) (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) :
    ∫ x, f x ∂μ = tagPairing μ (fun x => max (f x) 0) - tagPairing μ (fun x => max (-f x) 0) := by
  have hint : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf1 x)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  unfold tagPairing
  simp only [ofReal_max_zero]

/-- The clamp `c(t) = max 0 (min 1 t)`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_right h1, max_eq_right h0]

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- `Φ(u) = (c(u₀) − c(u₁))² + (c(u₂) − c(u₃))²`. -/
noncomputable def PhiFn (u : Fin 4 → ℝ) : ℝ :=
  (clamp01 (u 0) - clamp01 (u 1)) ^ 2 + (clamp01 (u 2) - clamp01 (u 3)) ^ 2

lemma continuous_PhiFn : Continuous PhiFn := by
  unfold PhiFn
  have h : ∀ i : Fin 4, Continuous fun u : Fin 4 → ℝ => clamp01 (u i) := fun i =>
    continuous_clamp01.comp (continuous_apply i)
  exact (((h 0).sub (h 1)).pow 2).add (((h 2).sub (h 3)).pow 2)

lemma PhiFn_mem (u : Fin 4 → ℝ) : 0 ≤ PhiFn u ∧ PhiFn u ≤ 2 := by
  unfold PhiFn
  have h := fun i => clamp01_mem (u i)
  obtain ⟨a0, a1⟩ := h 0
  obtain ⟨b0, b1⟩ := h 1
  obtain ⟨c0, c1⟩ := h 2
  obtain ⟨e0, e1⟩ := h 3
  refine ⟨by positivity, ?_⟩
  nlinarith

/-- `Φ` as a bounded continuous function. -/
noncomputable def PhiB : (Fin 4 → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨PhiFn, continuous_PhiFn⟩ 2 (fun u v => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    obtain ⟨h1, h2⟩ := PhiFn_mem u
    obtain ⟨h3, h4⟩ := PhiFn_mem v
    rw [abs_le]; constructor <;> linarith)

lemma PhiB_apply (u : Fin 4 → ℝ) : PhiB u = PhiFn u := rfl

/-- The vector of pairings `(⟨μ, φ_i⟩)_i`. -/
noncomputable def pr4 (L : ℝ) (μ : Measure (OneParticle d)) (ζ : OneParticle d) : Fin 4 → ℝ :=
  fun i => tagPairing μ (phi4 L ζ i)

/-- **Cylinder form** of `|(χ_L μ)^(ζ)|²` on the mass unit ball. -/
lemma Qf_eq_cyl (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    (L : ℝ) (ζ : OneParticle d) : Qf (chiL L) μ ζ = PhiFn (pr4 L μ ζ) := by
  have hm : ∀ i, clamp01 (pr4 L μ ζ i) = pr4 L μ ζ i := fun i =>
    clamp01_of_mem (tagPairing_phi4_mem μ hμ1 L ζ i).1 (tagPairing_phi4_mem μ hμ1 L ζ i).2
  unfold PhiFn
  rw [hm, hm, hm, hm]
  have hc := integral_eq_pairing_sub μ (fun x => chiL L x * Real.cos ⟪x, ζ⟫)
    ((measurable_chiL L).mul (by fun_prop)) (fun x => by
      have := abs_kern4_le L ζ 0 x
      simpa [sgn4, trig4] using this)
  have hs := integral_eq_pairing_sub μ (fun x => chiL L x * Real.sin ⟪x, ζ⟫)
    ((measurable_chiL L).mul (by fun_prop)) (fun x => by
      have := abs_kern4_le L ζ 2 x
      simpa [sgn4, trig4] using this)
  unfold Qf
  rw [hc, hs]
  simp only [pr4, phi4_zero, phi4_one, phi4_two, phi4_three]

/-! ### Measurability -/

lemma continuous_tagPairing_phi4 (L : ℝ) (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (i : Fin 4) : Continuous fun ζ : OneParticle d => tagPairing μ (phi4 L ζ i) := by
  have e : (fun ζ : OneParticle d => tagPairing μ (phi4 L ζ i)) =
      fun ζ => ∫ x, phi4 L ζ i x ∂μ := by
    funext ζ
    unfold tagPairing
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (phi4_nonneg L ζ i))
      (continuous_phi4 L ζ i).aestronglyMeasurable]
  rw [e]
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun ζ => (continuous_phi4 L ζ i).aestronglyMeasurable)
    (fun ζ => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (phi4_nonneg L ζ i x)]; exact phi4_le_one L ζ i x)
    (integrable_const _) (Eventually.of_forall fun x => ?_)
  simp only [phi4]
  exact (continuous_const.mul (continuous_const.mul
    ((continuous_trig4 i).comp (continuous_const.inner continuous_id)))).max continuous_const

/-- `(μ, ζ) ↦ Φ(pr(capM μ, ζ))` is jointly measurable. -/
lemma measurable_Phi_capM (L : ℝ) :
    Measurable fun q : Measure (OneParticle d) × OneParticle d =>
      PhiFn (pr4 L (capM q.1) q.2) := by
  have hi : ∀ i : Fin 4, Measurable fun q : Measure (OneParticle d) × OneParticle d =>
      tagPairing (capM q.1) (phi4 L q.2 i) := by
    intro i
    have := measurable_uncurry_of_continuous_of_measurable
      (u := fun (ζ : OneParticle d) (μ : Measure (OneParticle d)) =>
        tagPairing (capM μ) (phi4 L ζ i))
      (fun μ => continuous_tagPairing_phi4 L (capM μ) i)
      (fun ζ => (measurable_tagPairing _ (continuous_phi4 L ζ i).measurable).comp measurable_capM)
    exact this.comp measurable_swap
  exact continuous_PhiFn.measurable.comp (measurable_pi_lambda _ hi)

/-- `(X, ζ) ↦ Φ(pr(μ̃_X, ζ))` is continuous. -/
lemma continuous_Phi_tag {N : ℕ} (hN : 0 < N) (L : ℝ) :
    Continuous fun q : ParticleConfig d N × OneParticle d =>
      PhiFn (pr4 L (tagMeasure q.1) q.2) := by
  refine continuous_PhiFn.comp (continuous_pi fun i => ?_)
  have e : (fun q : ParticleConfig d N × OneParticle d => pr4 L (tagMeasure q.1) q.2 i) =
      fun q => (N : ℝ)⁻¹ * ∑ j : Fin N,
        phi4 L q.2 i (ParticlePosition q.1 j - ParticlePosition q.1 ⟨0, hN⟩) := by
    funext q; exact tagPairing_tagMeasure hN q.1 (phi4_nonneg L q.2 i)
  rw [e]
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  have hp : ∀ m : Fin N, Continuous fun X : ParticleConfig d N => ParticlePosition X m :=
    fun m => (RieszPoincare.WholeTail.contDiff_particlePosition m).continuous
  have hdiff : Continuous fun q : ParticleConfig d N × OneParticle d =>
      ParticlePosition q.1 j - ParticlePosition q.1 ⟨0, hN⟩ :=
    ((hp j).comp continuous_fst).sub ((hp _).comp continuous_fst)
  simp only [phi4]
  exact (continuous_const.mul (((continuous_chiL L).comp hdiff).mul
    ((continuous_trig4 i).comp (hdiff.inner continuous_snd)))).max continuous_const

/-- The localised energy `H_L(μ) = ∫ w(ζ) Φ(pr(μ, ζ)) dζ`. -/
noncomputable def HL (w : OneParticle d → ℝ) (L : ℝ) (μ : Measure (OneParticle d)) : ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (w ζ * PhiFn (pr4 L μ ζ))

lemma aemeasurable_HL {w : OneParticle d → ℝ} (hw : Measurable w) (L : ℝ)
    {Θ : Measure (Measure (OneParticle d))} (hΘ : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) :
    AEMeasurable (HL w L) Θ :=
  ⟨fun μ => HL w L (capM μ), Measurable.lintegral_prod_right'
      (f := fun q : Measure (OneParticle d) × OneParticle d =>
        ENNReal.ofReal (w q.2 * PhiFn (pr4 L (capM q.1) q.2)))
      (ENNReal.measurable_ofReal.comp ((hw.comp measurable_snd).mul (measurable_Phi_capM L))),
    hΘ.mono fun μ hμ => by simp only [capM_of_le hμ]⟩

/-- On the mass unit ball, `H_L(μ) = ∫ w |(χ_L μ)^|²`. -/
lemma HL_eq (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    (w : OneParticle d → ℝ) (L : ℝ) :
    HL w L μ = ∫⁻ ζ, ENNReal.ofReal (w ζ * Qf (chiL L) μ ζ) := by
  unfold HL
  refine lintegral_congr fun ζ => ?_
  rw [Qf_eq_cyl μ hμ1 L ζ]

end RieszPoincare.Providers.LD2
