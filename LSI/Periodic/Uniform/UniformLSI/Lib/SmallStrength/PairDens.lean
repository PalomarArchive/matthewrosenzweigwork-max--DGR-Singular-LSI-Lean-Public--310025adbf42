module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Site

/-!
# Density comparison on a product (pure measure theory / real analysis)

* `map_eq_withDensity`: a pushforward is determined by its integrals against indicators;
* `withDensity_prod_le`: a product density bounded by `c f₁ ⊗ f₁'` gives a measure inequality;
* `pair_ratio`: the ratio estimate of the pair density `c K b₁ b₂` against its marginals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

noncomputable section

theorem map_eq_withDensity {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → α} (hT : Measurable T) (ν : Measure α) {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f ν)
    (h : ∀ s, MeasurableSet s →
      ∫ Z, s.indicator (fun _ => (1 : ℝ)) (T Z) ∂μ = ∫ x, s.indicator f x ∂ν) :
    μ.map T = ν.withDensity (fun x => ENNReal.ofReal (f x)) := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ hs]
  have h1 : μ (T ⁻¹' s) = ENNReal.ofReal (∫ Z, s.indicator (fun _ => (1 : ℝ)) (T Z) ∂μ) := by
    have : (fun Z => s.indicator (fun _ => (1 : ℝ)) (T Z)) =
        (T ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
      funext Z; by_cases h : T Z ∈ s <;> simp [Set.indicator, h]
    rw [this, integral_indicator_const _ (hT hs), smul_eq_mul, mul_one, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h1, h s hs, integral_indicator hs]
  exact ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (Filter.Eventually.of_forall hf0)

theorem withDensity_prod_le {α : Type*} [MeasurableSpace α] (m : Measure α) [SFinite m]
    (f₂ : α × α → ℝ) {f₁ f₁' : α → ℝ} (hf₁m : Measurable f₁) (hf₁'m : Measurable f₁')
    (hf₁0 : ∀ x, 0 ≤ f₁ x) (c : ℝ) (hc : 0 ≤ c)
    (hle : ∀ᵐ p ∂(m.prod m), f₂ p ≤ c * (f₁ p.1 * f₁' p.2)) :
    (m.prod m).withDensity (fun p => ENNReal.ofReal (f₂ p)) ≤
      ENNReal.ofReal c • (m.withDensity fun x => ENNReal.ofReal (f₁ x)).prod
        (m.withDensity fun x => ENNReal.ofReal (f₁' x)) := by
  have hmeas : Measurable fun z : α × α => ENNReal.ofReal (f₁ z.1) * ENNReal.ofReal (f₁' z.2) :=
    (hf₁m.comp measurable_fst).ennreal_ofReal.mul (hf₁'m.comp measurable_snd).ennreal_ofReal
  rw [prod_withDensity hf₁m.ennreal_ofReal hf₁'m.ennreal_ofReal,
    ← withDensity_smul _ hmeas]
  refine withDensity_mono ?_
  filter_upwards [hle] with p hp
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (f₂ p) ≤ ENNReal.ofReal (c * (f₁ p.1 * f₁' p.2)) :=
        ENNReal.ofReal_le_ofReal hp
    _ = ENNReal.ofReal c * (ENNReal.ofReal (f₁ p.1) * ENNReal.ofReal (f₁' p.2)) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (hf₁0 _)]

theorem pair_ratio {α : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    {b₁ b₂ : α → ℝ} (hb₁m : Measurable b₁) (hb₂m : Measurable b₂) (hb₁0 : ∀ x, 0 ≤ b₁ x)
    (hb₂0 : ∀ x, 0 ≤ b₂ x) {L' : ℝ} (hL' : 0 ≤ L') {β₁ β₂ : ℝ}
    (hβ₁ : ∫ x, b₁ x ∂m = β₁) (hβ₂ : ∫ x, b₂ x ∂m = β₂) (hβ₁0 : 0 < β₁) (hβ₂0 : 0 < β₂)
    (hL₁ : ∀ x, b₁ x ≤ L' * β₁) (hL₂ : ∀ x, b₂ x ≤ L' * β₂)
    {K HS : α × α → ℝ} (hKm : Measurable K) (hHSm : Measurable HS) (hK0 : ∀ p, 0 ≤ K p)
    {Kmax : ℝ} (hKmax : ∀ p, K p ≤ Kmax) (hHS0 : ∀ p, 0 ≤ HS p) {Hmax : ℝ}
    (hHSmax : ∀ p, HS p ≤ Hmax) {a ε : ℝ} (hHS1 : ∀ x, ∫ z, HS (x, z) ∂m = a)
    (hHS2 : ∀ z, ∫ x, HS (x, z) ∂m = a) (hU : ∀ᵐ p ∂(m.prod m), K p ≤ 1 + ε)
    (hLw : ∀ p, 1 - 2 * HS p - ε ≤ K p) (hε : 0 ≤ ε) (hκ : 0 < 1 - ε - 2 * L' * a) :
    ∀ᵐ p ∂(m.prod m), (b₁ p.1 * b₂ p.2) *
        (K p * ∫ q, K q * (b₁ q.1 * b₂ q.2) ∂(m.prod m)) ≤
      ((1 + ε) ^ 2 / (1 - ε - 2 * L' * a) ^ 2) *
        ((b₁ p.1 * ∫ z, K (p.1, z) * b₂ z ∂m) * (b₂ p.2 * ∫ x, K (x, p.2) * b₁ x ∂m)) := by
  have hb₁i : Integrable b₁ m :=
    integrable_of_bdd hb₁m (L' * β₁) fun x => by rw [abs_of_nonneg (hb₁0 x)]; exact hL₁ x
  have hb₂i : Integrable b₂ m :=
    integrable_of_bdd hb₂m (L' * β₂) fun x => by rw [abs_of_nonneg (hb₂0 x)]; exact hL₂ x
  have hKb : ∀ p, |K p| ≤ Kmax := fun p => by rw [abs_of_nonneg (hK0 p)]; exact hKmax p
  have hprod : ∫ q, (b₁ q.1 * b₂ q.2) ∂(m.prod m) = β₁ * β₂ := by
    rw [integral_prod_mul, hβ₁, hβ₂]
  have hbb : Integrable (fun q : α × α => b₁ q.1 * b₂ q.2) (m.prod m) := hb₁i.mul_prod hb₂i
  have hbbm : Measurable fun q : α × α => b₁ q.1 * b₂ q.2 :=
    (hb₁m.comp measurable_fst).mul (hb₂m.comp measurable_snd)
  have hKbb : Integrable (fun q : α × α => K q * (b₁ q.1 * b₂ q.2)) (m.prod m) :=
    integrable_of_bdd (hKm.mul hbbm) (Kmax * (L' * β₁ * (L' * β₂))) fun q => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hb₁0 _) (hb₂0 _))]
      exact mul_le_mul (hKb q) (mul_le_mul (hL₁ _) (hL₂ _) (hb₂0 _) (mul_nonneg hL' hβ₁0.le))
        (mul_nonneg (hb₁0 _) (hb₂0 _)) ((abs_nonneg _).trans (hKb q))
  set Tot := ∫ q, K q * (b₁ q.1 * b₂ q.2) ∂(m.prod m) with hTot
  have hTot0 : 0 ≤ Tot := integral_nonneg fun q => mul_nonneg (hK0 q) (mul_nonneg (hb₁0 _) (hb₂0 _))
  have hTotle : Tot ≤ (1 + ε) * (β₁ * β₂) := by
    rw [← hprod, ← integral_const_mul]
    refine integral_mono_ae hKbb (hbb.const_mul _) ?_
    filter_upwards [hU] with p hp
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (hb₁0 _) (hb₂0 _))
  -- lower bounds on the row and column integrals
  have hHSslice1 : ∀ x, Integrable (fun z => HS (x, z)) m := fun x =>
    integrable_of_bdd (hHSm.comp (measurable_const.prodMk measurable_id)) Hmax fun z => by
      rw [abs_of_nonneg (hHS0 _)]; exact hHSmax _
  have hHSslice2 : ∀ z, Integrable (fun x => HS (x, z)) m := fun z =>
    integrable_of_bdd (hHSm.comp (measurable_id.prodMk measurable_const)) Hmax fun x => by
      rw [abs_of_nonneg (hHS0 _)]; exact hHSmax _
  have hKs1 : ∀ x, Integrable (fun z => K (x, z) * b₂ z) m := fun x =>
    integrable_of_bdd ((hKm.comp (measurable_const.prodMk measurable_id)).mul hb₂m)
      (Kmax * (L' * β₂)) fun z => by
      rw [abs_mul, abs_of_nonneg (hb₂0 z)]
      exact mul_le_mul (hKb (x, z)) (hL₂ z) (hb₂0 z) ((abs_nonneg _).trans (hKb (x, z)))
  have hKs2 : ∀ z, Integrable (fun x => K (x, z) * b₁ x) m := fun z =>
    integrable_of_bdd ((hKm.comp (measurable_id.prodMk measurable_const)).mul hb₁m)
      (Kmax * (L' * β₁)) fun x => by
      rw [abs_mul, abs_of_nonneg (hb₁0 x)]
      exact mul_le_mul (hKb (x, z)) (hL₁ x) (hb₁0 x) ((abs_nonneg _).trans (hKb (x, z)))
  have hR : ∀ x, (1 - ε - 2 * L' * a) * β₂ ≤ ∫ z, K (x, z) * b₂ z ∂m := fun x => by
    have hHSb : Integrable (fun z => HS (x, z) * b₂ z) m :=
      integrable_of_bdd ((hHSm.comp (measurable_const.prodMk measurable_id)).mul hb₂m)
        (Hmax * (L' * β₂)) fun z => by
        rw [abs_mul, abs_of_nonneg (hHS0 _), abs_of_nonneg (hb₂0 z)]
        exact mul_le_mul (hHSmax _) (hL₂ z) (hb₂0 z) ((hHS0 (x, z)).trans (hHSmax (x, z)))
    have h1 : ∫ z, ((1 - ε) * b₂ z - 2 * (HS (x, z) * b₂ z)) ∂m ≤ ∫ z, K (x, z) * b₂ z ∂m := by
      refine integral_mono ((hb₂i.const_mul _).sub (hHSb.const_mul _)) (hKs1 x) fun z => ?_
      have := mul_le_mul_of_nonneg_right (hLw (x, z)) (hb₂0 z)
      nlinarith
    have h2 : ∫ z, HS (x, z) * b₂ z ∂m ≤ a * (L' * β₂) := by
      calc ∫ z, HS (x, z) * b₂ z ∂m ≤ ∫ z, HS (x, z) * (L' * β₂) ∂m :=
            integral_mono hHSb ((hHSslice1 x).mul_const _) fun z =>
              mul_le_mul_of_nonneg_left (hL₂ z) (hHS0 _)
        _ = a * (L' * β₂) := by rw [integral_mul_const, hHS1]
    rw [integral_sub (hb₂i.const_mul _) (hHSb.const_mul _), integral_const_mul,
      integral_const_mul, hβ₂] at h1
    nlinarith
  have hC : ∀ z, (1 - ε - 2 * L' * a) * β₁ ≤ ∫ x, K (x, z) * b₁ x ∂m := fun z => by
    have hHSb : Integrable (fun x => HS (x, z) * b₁ x) m :=
      integrable_of_bdd ((hHSm.comp (measurable_id.prodMk measurable_const)).mul hb₁m)
        (Hmax * (L' * β₁)) fun x => by
        rw [abs_mul, abs_of_nonneg (hHS0 _), abs_of_nonneg (hb₁0 x)]
        exact mul_le_mul (hHSmax _) (hL₁ x) (hb₁0 x) ((hHS0 (x, z)).trans (hHSmax (x, z)))
    have h1 : ∫ x, ((1 - ε) * b₁ x - 2 * (HS (x, z) * b₁ x)) ∂m ≤ ∫ x, K (x, z) * b₁ x ∂m := by
      refine integral_mono ((hb₁i.const_mul _).sub (hHSb.const_mul _)) (hKs2 z) fun x => ?_
      have := mul_le_mul_of_nonneg_right (hLw (x, z)) (hb₁0 x)
      nlinarith
    have h2 : ∫ x, HS (x, z) * b₁ x ∂m ≤ a * (L' * β₁) := by
      calc ∫ x, HS (x, z) * b₁ x ∂m ≤ ∫ x, HS (x, z) * (L' * β₁) ∂m :=
            integral_mono hHSb ((hHSslice2 z).mul_const _) fun x =>
              mul_le_mul_of_nonneg_left (hL₁ x) (hHS0 _)
        _ = a * (L' * β₁) := by rw [integral_mul_const, hHS2]
    rw [integral_sub (hb₁i.const_mul _) (hHSb.const_mul _), integral_const_mul,
      integral_const_mul, hβ₁] at h1
    nlinarith
  filter_upwards [hU] with p hp
  set κ := 1 - ε - 2 * L' * a with hκdef
  have hRp := hR p.1
  have hCp := hC p.2
  have hRC : κ ^ 2 * (β₁ * β₂) ≤ (∫ z, K (p.1, z) * b₂ z ∂m) * ∫ x, K (x, p.2) * b₁ x ∂m := by
    have := mul_le_mul hRp hCp (mul_nonneg hκ.le hβ₁0.le) ((mul_nonneg hκ.le hβ₂0.le).trans hRp)
    nlinarith
  have hKT : K p * Tot ≤ (1 + ε) ^ 2 * (β₁ * β₂) := by
    calc K p * Tot ≤ (1 + ε) * Tot := mul_le_mul_of_nonneg_right hp hTot0
      _ ≤ (1 + ε) * ((1 + ε) * (β₁ * β₂)) := mul_le_mul_of_nonneg_left hTotle (by linarith)
      _ = (1 + ε) ^ 2 * (β₁ * β₂) := by ring
  have hκ2 : 0 < κ ^ 2 := by positivity
  have key : K p * Tot ≤ ((1 + ε) ^ 2 / κ ^ 2) *
      ((∫ z, K (p.1, z) * b₂ z ∂m) * ∫ x, K (x, p.2) * b₁ x ∂m) := by
    calc K p * Tot ≤ (1 + ε) ^ 2 * (β₁ * β₂) := hKT
      _ = ((1 + ε) ^ 2 / κ ^ 2) * (κ ^ 2 * (β₁ * β₂)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hRC (by positivity)
  have := mul_le_mul_of_nonneg_left key (mul_nonneg (hb₁0 p.1) (hb₂0 p.2))
  calc (b₁ p.1 * b₂ p.2) * (K p * Tot) ≤ _ := this
    _ = _ := by ring

end

end UniformLSI.Lib.SmallStrength
