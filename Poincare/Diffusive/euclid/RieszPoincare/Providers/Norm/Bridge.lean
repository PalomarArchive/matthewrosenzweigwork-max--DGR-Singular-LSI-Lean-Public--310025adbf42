import RieszPoincare.Defs.EuclidModulatedLaw
import RieszPoincare.Providers.Norm.Normalization
import RieszPoincare.Providers.EuclidIBP.IBP

/-!
# Bridges between reference forms, and the modulated law as a Gibbs law

* `referenceLaw_congr`: `ReferenceLaw V b` only depends on `x ↦ b x e^{-V x}`; in particular
  `ReferenceLaw 0 (e^m) = ReferenceLaw (-m) 1` and, for `q > 0`, `ReferenceLaw 0 q =
  ReferenceLaw (-log q) 1`.
* `euclidModulatedLaw_eq_gibbsLaw`: source (3.8)–(3.10) (L1745–L1764), `ℚ_{N,β}(μ) =
  ℙ^{q_{β,μ}}_{N,β}` with `q_{β,μ} ∝ μ e^{β g*μ}`, given `Z_ref = ∫ μ e^{β g*μ} > 0` (the source
  asserts finiteness/positivity of `Z_ref` "under the hypotheses considered below").
  Effective-potential forms `V_eff = -log μ - β g*μ` (for `μ > 0`) and `V_eff = -m - β g*μ`
  (for `μ = e^m`), which are the `ReferenceLaw V 1` shape consumed by `EuclidIBP`.
-/

set_option autoImplicit false

open MeasureTheory

namespace RieszPoincare.Providers.Norm

variable {d N : ℕ}

theorem referenceLaw_congr {V b V' b' : OneParticle d → ℝ}
    (h : ∀ x, b x * Real.exp (-V x) = b' x * Real.exp (-V' x)) :
    ReferenceLaw V b = ReferenceLaw V' b' := by
  unfold ReferenceLaw ReferencePartition
  simp only [h]

theorem referencePartition_congr {V b V' b' : OneParticle d → ℝ}
    (h : ∀ x, b x * Real.exp (-V x) = b' x * Real.exp (-V' x)) :
    ReferencePartition V b = ReferencePartition V' b' := by
  unfold ReferencePartition; simp_rw [h]

/-- **Bridge 3a** (density `e^m`): `ReferenceLaw 0 (e^m) = ReferenceLaw (-m) 1`. -/
theorem referenceLaw_exp_eq (m : OneParticle d → ℝ) :
    ReferenceLaw (fun _ => 0) (fun x => Real.exp (m x)) =
      ReferenceLaw (fun x => -m x) (fun _ => 1) :=
  referenceLaw_congr fun x => by simp

/-- **Bridge 3a** (positive density `q`): `ReferenceLaw 0 q = ReferenceLaw (-log q) 1`. -/
theorem referenceLaw_density_eq_log (q : OneParticle d → ℝ) (hq : ∀ x, 0 < q x) :
    ReferenceLaw (fun _ => 0) q = ReferenceLaw (fun x => -Real.log (q x)) (fun _ => 1) :=
  referenceLaw_congr fun x => by simp [Real.exp_log (hq x)]

theorem measurable_rieszPotential {μ : OneParticle d → ℝ} (hμm : Measurable μ) (s bds : ℝ) :
    Measurable fun x : OneParticle d => ∫ y, bds * ‖x - y‖ ^ (-s) * μ y := by
  have hf : StronglyMeasurable (Function.uncurry fun x y : OneParticle d =>
      bds * ‖x - y‖ ^ (-s) * μ y) :=
    ((((measurable_fst.sub measurable_snd).norm.pow_const _).const_mul bds).mul
      (hμm.comp measurable_snd)).stronglyMeasurable
  exact (hf.integral_prod_right (ν := volume)).measurable

/-- **Bridge 3b** (source (3.8)–(3.10)): the Euclidean modulated law is the Gibbs law with the
effective reference `q_{β,μ} ∝ μ e^{β g*μ}`, written as `ReferenceLaw (-β g*μ) μ`. -/
theorem euclidModulatedLaw_eq_gibbsLaw (μ : OneParticle d → ℝ) (s bds β : ℝ)
    (hμm : Measurable μ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hZ : 0 < ∫ x, μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)) :
    RieszPoincareDraft.EuclidModulatedLaw (N := N) μ s bds β =
      GibbsLaw (N := N)
        (ReferenceLaw (fun x => -(β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)) μ) s (s * bds * β) 0 := by
  set h : OneParticle d → ℝ := fun x => ∫ y, bds * ‖x - y‖ ^ (-s) * μ y with hh
  have hhm : Measurable h := measurable_rieszPotential hμm s bds
  set Z : ℝ := ∫ x, μ x * Real.exp (β * h x) with hZdef
  set ν₁ : Measure (OneParticle d) := volume.withDensity fun x => ENNReal.ofReal (μ x)
  set R := ConfigurationReference d N ν₁ with hR
  set G : OneParticle d → ℝ := fun x => Z⁻¹ * Real.exp (β * h x) with hG
  have hGm : Measurable G := measurable_const.mul (Real.measurable_exp.comp (hhm.const_mul β))
  have hG0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le
  -- the effective reference law
  have hν : ReferenceLaw (fun x => -(β * h x)) μ =
      ν₁.withDensity fun x => ENNReal.ofReal (G x) := by
    have hP : ReferencePartition (fun x => -(β * h x)) μ = Z := by
      simp [ReferencePartition, hZdef]
    unfold ReferenceLaw
    rw [hP]
    have hfun : (fun x => ENNReal.ofReal (Z⁻¹ * (μ x * Real.exp (-(-(β * h x)))))) =
        (fun x => ENNReal.ofReal (μ x)) * (fun x => ENNReal.ofReal (G x)) := by
      funext x
      simp only [Pi.mul_apply, neg_neg]
      rw [← ENNReal.ofReal_mul (hμ0 x)]
      congr 1; simp only [hG]; ring
    rw [hfun]
    exact withDensity_mul _ (ENNReal.measurable_ofReal.comp hμm)
      (ENNReal.measurable_ofReal.comp hGm)
  -- its configuration reference
  set P : ParticleConfig d N → ℝ := fun X => ∏ i, G (ParticlePosition X i) with hPdef
  have hPm : Measurable P := Finset.measurable_prod _ fun i _ =>
    hGm.comp (TagEuclid.measurable_particlePosition i)
  have hP0 : ∀ X, 0 ≤ P X := fun X => Finset.prod_nonneg fun i _ => hG0 _
  have hCR : ConfigurationReference d N (ν₁.withDensity fun x => ENNReal.ofReal (G x)) =
      R.withDensity fun X => ENNReal.ofReal (P X) := by
    rw [hR, TagEuclid.configurationReference_eq, TagEuclid.configurationReference_eq,
      EuclidIBP.pi_withDensity_eq N ν₁ (fun x => ENNReal.ofReal (G x)) (ENNReal.measurable_ofReal.comp hGm)]
    have := EuclidIBP.map_withDensity_equiv (TagEuclid.configEquiv d N)
      (Measure.pi fun _ : Fin N => ν₁) (fun X => ENNReal.ofReal (P X))
      (ENNReal.measurable_ofReal.comp hPm)
    rw [← this]
    congr 2; funext y
    simp only [hPdef, TagEuclid.particlePosition_configEquiv]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hG0 _)]
  -- products of the effective weight
  set E : ParticleConfig d N → ℝ := fun X => Real.exp (β * ∑ i, h (ParticlePosition X i))
  have hPE : ∀ X, P X = Z⁻¹ ^ N * E X := by
    intro X
    simp only [hPdef, hG, E, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.mul_sum, Real.exp_sum]
  set IW : ParticleConfig d N → ℝ := InteractionWeight s (s * bds * β) 0
  have hIWm : Measurable IW := measurable_interactionWeight s (s * bds * β)
  set A : ℝ := ∫ X, IW X * E X ∂R with hA
  have hZG : GibbsPartition (N := N) (ReferenceLaw (fun x => -(β * h x)) μ) s (s * bds * β) 0 =
      Z⁻¹ ^ N * A := by
    unfold GibbsPartition
    rw [hν, hCR, EuclidIBP.integral_withDensity_ofReal hPm hP0, hA, ← integral_const_mul]
    congr 1; funext X; rw [hPE]; ring
  -- assemble
  unfold RieszPoincareDraft.EuclidModulatedLaw GibbsLaw
  rw [hZG, hν, hCR]
  set K : ℝ := (Z⁻¹ ^ N * A)⁻¹
  have hmul : ((R.withDensity fun X => ENNReal.ofReal (P X)).withDensity
      fun X => ENNReal.ofReal (K * IW X)) =
      R.withDensity (fun X => ENNReal.ofReal (P X) * ENNReal.ofReal (K * IW X)) :=
    (withDensity_mul R (ENNReal.measurable_ofReal.comp hPm)
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hIWm))).symm
  rw [hmul]
  set c : ℝ := Real.exp (-(β * (N : ℝ) * (∫ x, h x * μ x) / 2)) with hc
  have hw : ∀ X, IW X * Real.exp (β * ∑ i, h (ParticlePosition X i) -
      β * (N : ℝ) * (∫ x, h x * μ x) / 2) = IW X * E X * c := by
    intro X
    simp only [E, hc, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hint : ∫ X, IW X * Real.exp (β * ∑ i, h (ParticlePosition X i) -
      β * (N : ℝ) * (∫ x, h x * μ x) / 2) ∂R = A * c := by
    simp_rw [hw]; rw [integral_mul_const]
  show R.withDensity (fun X => ENNReal.ofReal (IW X * Real.exp (β * ∑ i, h (ParticlePosition X i) -
      β * (N : ℝ) * (∫ x, h x * μ x) / 2) / ∫ Y, IW Y * Real.exp (β * ∑ i, h (ParticlePosition Y i) -
      β * (N : ℝ) * (∫ x, h x * μ x) / 2) ∂R)) = _
  rw [hint]
  congr 1; funext X
  rw [← ENNReal.ofReal_mul (hP0 X), hw, hPE]
  congr 1
  have hZ0 : Z ≠ 0 := hZ.ne'
  have hc0 : c ≠ 0 := (Real.exp_pos _).ne'
  simp only [K]
  by_cases hA0 : A = 0
  · simp [hA0]
  · field_simp

/-- `Z_ref > 0` from integrability of `μ e^{β g*μ}` and `∫ μ = 1`. -/
theorem refPartition_pos (μ : OneParticle d → ℝ) (s bds β : ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∫ x, μ x = 1)
    (hint : Integrable fun x => μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)) :
    0 < ∫ x, μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y) := by
  have hμi : Integrable μ := Integrable.of_integral_ne_zero (by rw [hμ1]; norm_num)
  have h1 : 0 < ∫ x, μ x := by rw [hμ1]; exact one_pos
  rw [integral_pos_iff_support_of_nonneg hμ0 hμi] at h1
  rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hμ0 x) (Real.exp_pos _).le) hint]
  have : Function.support (fun x => μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)) =
      Function.support μ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [this]; exact h1

/-- **Bridge 3b, effective-potential form** (`μ > 0`): `V_eff = -log μ - β g*μ`. -/
theorem euclidModulatedLaw_eq_gibbsLaw_log (μ : OneParticle d → ℝ) (s bds β : ℝ)
    (hμm : Measurable μ) (hμpos : ∀ x, 0 < μ x)
    (hZ : 0 < ∫ x, μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)) :
    RieszPoincareDraft.EuclidModulatedLaw (N := N) μ s bds β =
      GibbsLaw (N := N)
        (ReferenceLaw (fun x => -Real.log (μ x) - β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)
          (fun _ => 1)) s (s * bds * β) 0 := by
  rw [euclidModulatedLaw_eq_gibbsLaw μ s bds β hμm (fun x => (hμpos x).le) hZ]
  congr 1
  refine referenceLaw_congr fun x => ?_
  rw [one_mul, neg_neg, neg_sub, sub_neg_eq_add, Real.exp_add, Real.exp_log (hμpos x), mul_comm]

/-- **Bridge 3b, `μ = e^m` form** (`cor:prescribed`): `V_eff = -m - β g*e^m`. -/
theorem euclidModulatedLaw_exp_eq_gibbsLaw (m : OneParticle d → ℝ) (s bds β : ℝ)
    (hm : Measurable m)
    (hZ : 0 < ∫ x, Real.exp (m x) *
      Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * Real.exp (m y))) :
    RieszPoincareDraft.EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β =
      GibbsLaw (N := N)
        (ReferenceLaw (fun x => -m x - β * ∫ y, bds * ‖x - y‖ ^ (-s) * Real.exp (m y))
          (fun _ => 1)) s (s * bds * β) 0 := by
  rw [euclidModulatedLaw_eq_gibbsLaw (fun x => Real.exp (m x)) s bds β
    (Real.measurable_exp.comp hm) (fun x => (Real.exp_pos _).le) hZ]
  congr 1
  refine referenceLaw_congr fun x => ?_
  rw [one_mul, neg_neg, neg_sub, sub_neg_eq_add, Real.exp_add, mul_comm]

/-- Normalization of the modulated law: it is a probability measure once `Z_ref > 0`. -/
theorem euclidModulatedLaw_isProbability (hd : 0 < d) {s bds β : ℝ} (hs : 0 < s)
    (hb : 0 ≤ bds) (hβ : 0 ≤ β) (μ : OneParticle d → ℝ) (hμm : Measurable μ)
    (hμ0 : ∀ x, 0 ≤ μ x)
    (hZ : 0 < ∫ x, μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)) :
    IsProbabilityMeasure (RieszPoincareDraft.EuclidModulatedLaw (N := N) μ s bds β) := by
  rw [euclidModulatedLaw_eq_gibbsLaw μ s bds β hμm hμ0 hZ]
  set V : OneParticle d → ℝ := fun x => -(β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y)
  have hf : (fun x => μ x * Real.exp (-V x)) =
      fun x => μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y) := by
    funext x; simp only [V, neg_neg]
  have hRZ : ReferencePartition V μ =
      ∫ x, μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y) := by
    unfold ReferencePartition; rw [hf]
  have := referenceLaw_isProbability_of V μ
    (fun x => mul_nonneg (hμ0 x) (Real.exp_pos _).le)
    (by rw [hf]; exact Integrable.of_integral_ne_zero hZ.ne') (by rw [hRZ]; exact hZ)
  have := referenceLaw_nullSingleton hd V μ
  exact (gibbsLaw_isProbability_of_reference _ hs (by positivity)).1

end RieszPoincare.Providers.Norm
