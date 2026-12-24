module

/-
The constrained law `P* = P(· | 𝒢_N)` of the replacement framework is the conditioned canonical
law (App. A, L4419–L4421: "For `P* = P(· | 𝒢_N)` ...").

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `pi_withDensity_ofReal`: `(μ.withDensity q)^{⊗ι} = μ^{⊗ι}.withDensity (∏ q(x_i))` for a finite
  `μ` and a bounded measurable `q ≥ 0`;
* `pairEnergy_torusG`: `E_G(X) = N · PairEnergy g X + c₀ N(N-1)/2` for `G = g + c₀`
  (the Tablet `PairEnergy` carries the factor `N⁻¹`), so with `a = β/N`
  `∏ q(x_i) · e^{-a E_G(X)} = e^{-a c₀ N(N-1)/2} · GibbsWeight(X)`;
* `pstar_eq_smul_restrict`: `P* = κ₀ • P|_{𝒢_N}` with an explicit `κ₀ > 0`, and
  `κ₀ P(𝒢_N) = 1` (`pstar_const_mul`);
* `mul_variance_smul_restrict`: `μ(G) Var_{κ₀ μ|_G} f = ∫_G |f - E_μ[f | G]|² dμ`.
-/
public import RieszPoincare.Providers.PeriodicBulk.TorusNormalization
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OneTag

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly6

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2

/-! ### Products of densities -/

/-- **`Measure.pi` of a density**: `(μ.withDensity q)^{⊗ι} = μ^{⊗ι}.withDensity (∏ q(x_i))`. -/
theorem pi_withDensity_ofReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] {q : Ω → ℝ} (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    {Q : ℝ} (hqQ : ∀ x, q x ≤ Q) :
    Measure.pi (fun _ : ι => μ.withDensity fun x => ENNReal.ofReal (q x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun X => ENNReal.ofReal (∏ i, q (X i)) := by
  classical
  haveI : ∀ _ : ι, SigmaFinite (μ.withDensity fun x => ENNReal.ofReal (q x)) := fun _ =>
    haveI : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (q x)) :=
      isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hqm.aestronglyMeasurable Q
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hq0 x)]; exact hqQ x)).2
    inferInstance
  refine Measure.pi_eq fun s hs => ?_
  have hsm : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  set F : ι → Ω → ℝ := fun i => (s i).indicator q
  have hFm : ∀ i, Measurable (F i) := fun i => hqm.indicator (hs i)
  have hF0 : ∀ i x, 0 ≤ F i x := fun i x => Set.indicator_nonneg (fun x _ => hq0 x) x
  have hFQ : ∀ i x, F i x ≤ Q := fun i x => by
    simp only [F, Set.indicator]; split_ifs
    · exact hqQ x
    · exact (hq0 x).trans (hqQ x)
  have hprodm : Measurable fun X : ι → Ω => ∏ i, F i (X i) :=
    Finset.measurable_prod _ fun i _ => (hFm i).comp (measurable_pi_apply i)
  have hint : Integrable (fun X : ι → Ω => ∏ i, F i (X i)) (Measure.pi fun _ : ι => μ) := by
    refine Integrable.of_bound hprodm.aestronglyMeasurable (Q ^ Fintype.card ι)
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => hF0 i _)]
    calc ∏ i, F i (X i) ≤ ∏ _i : ι, Q :=
          prod_le_prod₀ (fun i _ => hF0 i _) fun i _ => hFQ i _
      _ = Q ^ Fintype.card ι := by rw [prod_const, card_univ]
  have hFi : ∀ i, Integrable (F i) μ := fun i =>
    Integrable.of_bound (hFm i).aestronglyMeasurable Q (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 i x)]; exact hFQ i x)
  rw [withDensity_apply _ hsm, ← lintegral_indicator hsm]
  have hpt : ∀ X : ι → Ω, (Set.univ.pi s).indicator (fun X => ENNReal.ofReal (∏ i, q (X i))) X =
      ENNReal.ofReal (∏ i, F i (X i)) := by
    intro X
    by_cases hX : X ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hX]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      simp only [F, Set.indicator_of_mem (hX i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hX]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hX
      obtain ⟨i, hi⟩ := hX
      rw [prod_eq_zero (mem_univ i) (by simp only [F, Set.indicator_of_notMem hi]),
        ENNReal.ofReal_zero]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun X => prod_nonneg fun i _ => hF0 i _),
    integral_fintype_prod_eq_prod (fun i => F i), ENNReal.ofReal_prod_of_nonneg
      fun i _ => integral_nonneg (hF0 i)]
  refine prod_congr rfl fun i _ => ?_
  have hqi : Integrable q μ := Integrable.of_bound hqm.aestronglyMeasurable Q
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hq0 x)]; exact hqQ x)
  rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal hqi.restrict
    (ae_of_all _ fun x => hq0 x)]
  simp only [F]
  rw [integral_indicator (hs i)]

/-! ### The energy of `G = g + c₀` -/

lemma pairEnergy_add_const {Ω : Type*} {n : ℕ} (G : Ω → Ω → ℝ) (c : ℝ) (Y : Fin n → Ω) :
    pairEnergy (fun x y => G x y + c) Y = pairEnergy G Y + c * ((n : ℝ) * (n - 1) / 2) := by
  unfold pairEnergy
  have h : ∀ j k : Fin n, (if j = k then (0 : ℝ) else G (Y j) (Y k) + c) =
      (if j = k then 0 else G (Y j) (Y k)) + (c - if j = k then c else 0) := by
    intro j k; split_ifs <;> ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable {d N : ℕ}

/-- The constant `e^{-a c₀ N(N-1)/2}`, `a = β/N`, relating the `G`-energy to `PairEnergy`. -/
noncomputable def torusCst (N : ℕ) (β c₀ : ℝ) : ℝ :=
  Real.exp (-(β / N * (c₀ * ((N : ℝ) * (N - 1) / 2))))

lemma torusCst_pos (N : ℕ) (β c₀ : ℝ) : 0 < torusCst N β c₀ := Real.exp_pos _

/-- `E_G(X) = N · PairEnergy g X + c₀ N(N-1)/2`. -/
lemma pairEnergy_torusG {s κ : ℝ} (hg : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x)
    (c₀ : ℝ) (hN : 0 < N) (X : Configuration d N) :
    pairEnergy (torusG d s κ c₀) X =
      N * PairEnergy (RieszKernel d s κ 0) X + c₀ * ((N : ℝ) * (N - 1) / 2) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [PairEnergy_eq_pairEnergy _ hg, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]
  exact pairEnergy_add_const (fun x y => RieszKernel d s κ 0 (x - y)) c₀ X

attribute [local instance] torusAdmDec

/-- `∏ q(x_i) · e^{-a E_G(X)} 1_{adm} = e^{-a c₀ N(N-1)/2} · GibbsWeight(X) · 1_{adm}`. -/
lemma prod_mul_gibbsRho {s κ : ℝ} (hg : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x)
    (c₀ : ℝ) (q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ)
    (hN : 0 < N) (X : Configuration d N) :
    (∏ i, q (X i)) * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X =
      torusCst N β c₀ * GibbsWeight (RieszKernel d s κ 0) q β X *
        (if torusAdm d J K M N u N X then 1 else 0) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold gibbsRho GibbsWeight ProductDensity torusCst
  rw [pairEnergy_torusG hg c₀ hN]
  have e : -(β / N) * (N * PairEnergy (RieszKernel d s κ 0) X + c₀ * ((N : ℝ) * (N - 1) / 2)) =
      -(β / N * (c₀ * ((N : ℝ) * (N - 1) / 2))) + -β * PairEnergy (RieszKernel d s κ 0) X := by
    field_simp
    ring
  rw [e, Real.exp_add]
  ring

/-! ### `P*` is the conditioned canonical law -/

/-- `P* = Zc e^{-aE_G} 1_{adm} σ^{⊗N}` as a density with respect to Haar measure. -/
lemma pstar_eq_withDensity {s κ : ℝ} (hg : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x)
    (c₀ : ℝ) {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ}
    (hqQ : ∀ x, q x ≤ Q) (β : ℝ) (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) (hN : 0 < N) (Zc : ℝ)
    (hZc : 0 ≤ Zc) (hρm : Measurable fun X : Configuration d N =>
      Zc * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) :
    Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
        (fun X : Configuration d N =>
          Zc * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) =
      (volume : Measure (Configuration d N)).withDensity fun X =>
        ENNReal.ofReal (Zc * torusCst N β c₀ * GibbsWeight (RieszKernel d s κ 0) q β X *
          (if torusAdm d J K M N u N X then 1 else 0)) := by
  unfold Pstar
  rw [pi_withDensity_ofReal _ hqm hq0 hqQ, ← volume_pi, ← withDensity_mul]
  · refine congrArg _ (funext fun X => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (prod_nonneg fun i _ => hq0 _)]
    congr 1
    rw [mul_left_comm, prod_mul_gibbsRho hg c₀ q β J K M u hN X]
    ring
  · exact ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun i _ => hqm.comp (measurable_pi_apply i))
  · exact ENNReal.measurable_ofReal.comp hρm

/-- `P|_G` as a density. -/
lemma canonicalLaw_restrict (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ)
    {G : Set (Configuration d N)} (hG : MeasurableSet G) :
    (CanonicalLaw g q β).restrict G = (volume : Measure (Configuration d N)).withDensity
      (G.indicator fun X => ENNReal.ofReal (GibbsWeight g q β X /
        ∫ Y, GibbsWeight g q β Y ∂(volume : Measure (Configuration d N)))) := by
  unfold CanonicalLaw NormalizedTilt
  rw [withDensity_indicator hG, restrict_withDensity hG]


/-- **`P* = κ₀ • P|_{𝒢_N}`** with `κ₀ = Zc · e^{-a c₀ N(N-1)/2} · ∫ GibbsWeight`. -/
theorem pstar_eq_smul_restrict {s κ : ℝ} (hgm : Measurable (RieszKernel d s κ 0))
    (hg : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x) (c₀ : ℝ)
    {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ}
    (hqQ : ∀ x, q x ≤ Q) (β : ℝ) (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) (hN : 0 < N) (Zc : ℝ)
    (hZc : 0 ≤ Zc) (hρm : Measurable fun X : Configuration d N =>
      Zc * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
    (hW : 0 < ∫ Y, GibbsWeight (RieszKernel d s κ 0) q β Y ∂(volume : Measure (Configuration d N)))
    (hGm : MeasurableSet {X : Configuration d N | torusAdm d J K M N u N X}) :
    Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
        (fun X : Configuration d N =>
          Zc * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) =
      ENNReal.ofReal (Zc * torusCst N β c₀ *
          ∫ Y, GibbsWeight (RieszKernel d s κ 0) q β Y ∂(volume : Measure (Configuration d N))) •
        (CanonicalLaw (RieszKernel d s κ 0) q β).restrict {X | torusAdm d J K M N u N X} := by
  set W := ∫ Y, GibbsWeight (RieszKernel d s κ 0) q β Y ∂(volume : Measure (Configuration d N))
  rw [pstar_eq_withDensity hg c₀ hqm hq0 hqQ β J K M u hN Zc hZc hρm,
    canonicalLaw_restrict _ _ _ hGm, ← withDensity_smul]
  · refine congrArg _ (funext fun X => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Set.indicator, Set.mem_setOf_eq]
    have hc : 0 ≤ Zc * torusCst N β c₀ := mul_nonneg hZc (torusCst_pos N β c₀).le
    split_ifs with h
    · rw [← ENNReal.ofReal_mul (mul_nonneg hc hW.le)]
      congr 1
      have hW' : ∫ (Y : Configuration d N), GibbsWeight (RieszKernel d s κ 0) q β Y = W := rfl
      rw [hW']
      field_simp
    · simp
  · refine Measurable.indicator ?_ hGm
    exact ENNReal.measurable_ofReal.comp
      ((RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable _ q hgm hqm β).div_const _)


/-! ### The variance of the conditioned law -/

/-- `μ(G) · Var_{κ₀ μ|_G} f = ∫_G |f - E_μ[f | G]|² dμ` when `κ₀ μ|_G` is a probability measure. -/
theorem mul_variance_smul_restrict {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {G : Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (hprob : IsProbabilityMeasure (ENNReal.ofReal c • μ.restrict G)) {f : Ω → ℝ}
    (hfm : Measurable f) :
    μ.real G * Var[f; ENNReal.ofReal c • μ.restrict G] =
      ∫ x in G, (f x - (∫ y in G, f y ∂μ) / μ.real G) ^ 2 ∂μ := by
  have h1 : c * μ.real G = 1 := by
    have h := hprob.measure_univ
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_one] at h'
  have hG : μ.real G ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  rw [variance_eq_integral hfm.aemeasurable, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul, smul_eq_mul]
  have hc' : c = 1 / μ.real G := by field_simp; linarith
  rw [hc', ← mul_assoc, mul_one_div_cancel hG, one_mul]
  congr 1
  funext x
  congr 2
  ring

end RieszPoincare.Providers.PeriodicBulk.Assembly6
