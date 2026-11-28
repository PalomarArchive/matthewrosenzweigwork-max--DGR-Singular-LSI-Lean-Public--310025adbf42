import RieszPoincare.Providers.EuclidBulk.OneLabel
import RieszPoincare.Providers.TagEuclid.Marginal

/-!
# Occupation bounds for the frozen Euclidean Gibbs law

* `row_bound` (`pr:euclidean-bulk#row-bound`, L2315–L2321): for a probability density `q ≤ qh`,
  `sup_x ∫ b|x-y|^{-s} q(y) dy ≤ b (1 + qh ∫_{|z|<1} |z|^{-s} dz)`;
* `gibbsLaw_apply`: the frozen law of a measurable event through the abstract gas;
* `gibbsLaw_count_gt_le` (`eq:eu-cell-probability`, L2330–L2341, probabilistic part):
  `P(#{l : x_l ∈ S} > k) ≤ binom(N, k+1) (e^{B K} q(S))^{k+1}` with `K` the row bound.

Proof-route note: the bound is applied to the unrestricted law `P` (reference `q`) and cells
inside `Ω_N`, rather than to `P^Ω` (reference `σ`); on `Ω_N^N` both give the same events, and
`P(Ω_N^N ∩ E) ≤ P(E)` replaces the conditioning step.
-/

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidBulk

open RieszPoincare.Providers.TagEuclid

/-- The row constant `b (1 + qh ∫_{|z|<1} |z|^{-s} dz)`. -/
noncomputable def rowConst (d : ℕ) (s b qh : ℝ) : ℝ :=
  b * (1 + qh * ∫ z in ball (0 : OneParticle d) 1, ‖z‖ ^ (-s))

lemma rowConst_nonneg {d : ℕ} {s b qh : ℝ} (hb : 0 ≤ b) (hqh : 0 ≤ qh) :
    0 ≤ rowConst d s b qh := by
  unfold rowConst
  have : 0 ≤ ∫ z in ball (0 : OneParticle d) 1, ‖z‖ ^ (-s) :=
    setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (norm_nonneg _) _
  positivity

/-- **Row bound** (L2315–L2321). -/
theorem row_bound {d : ℕ} (hd : 1 ≤ d) {s b qh : ℝ} (hs : 0 ≤ s) (hsd : s < d) (hb : 0 ≤ b)
    (q : OneParticle d → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (hqh : ∀ x, q x ≤ qh)
    (x : OneParticle d) :
    ∫ y, b * ‖x - y‖ ^ (-s) * q y ≤ rowConst d s b qh := by
  set k1 : OneParticle d → ℝ := (ball (0 : OneParticle d) 1).indicator (fun z => ‖z‖ ^ (-s))
    with hk1
  have hk1i : Integrable k1 :=
    (integrableOn_ball_rpow_neg hd hsd).integrable_indicator measurableSet_ball
  have hk10 : ∀ z, 0 ≤ k1 z := fun z => Set.indicator_nonneg
    (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) z
  have hqi : Integrable q := Integrable.of_integral_ne_zero (by rw [hq1]; norm_num)
  have hk1x : Integrable fun y => k1 (x - y) := hk1i.comp_sub_left x
  have hbig : Integrable fun y => b * (q y + qh * k1 (x - y)) :=
    (hqi.add (hk1x.const_mul qh)).const_mul b
  calc ∫ y, b * ‖x - y‖ ^ (-s) * q y ≤ ∫ y, b * (q y + qh * k1 (x - y)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_) hbig
          (Filter.Eventually.of_forall fun y => ?_)
        · exact mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)) (hq0 y)
        · have h1 := rpow_neg_le_one_add_indicator hs (x - y)
          have h2 : k1 (x - y) * q y ≤ k1 (x - y) * qh :=
            mul_le_mul_of_nonneg_left (hqh y) (hk10 _)
          have h3 : ‖x - y‖ ^ (-s) * q y ≤ (1 + k1 (x - y)) * q y :=
            mul_le_mul_of_nonneg_right h1 (hq0 y)
          show b * ‖x - y‖ ^ (-s) * q y ≤ b * (q y + qh * k1 (x - y))
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hb
          nlinarith
    _ = rowConst d s b qh := by
        rw [integral_const_mul, integral_add hqi (hk1x.const_mul qh), integral_const_mul, hq1,
          integral_sub_left_eq_self (fun z => k1 z) volume x, hk1,
          integral_indicator measurableSet_ball]
        rfl

/-- The frozen Gibbs law of a measurable event, through the abstract gas. -/
theorem gibbsLaw_apply {d N : ℕ} {s bds β : ℝ} (hs : 0 < s) (hb : 0 < bds) (hβ : 0 ≤ β)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hZ0 : gasZ μ (rieszG s bds) (β / N) N ≠ 0) {E : Set (ParticleConfig d N)}
    (hE : MeasurableSet E) :
    GibbsLaw (N := N) μ s (s * bds * β) 0 E =
      (gasZ μ (rieszG s bds) (β / N) N)⁻¹ *
        ∫⁻ Y, E.indicator 1 (configEquiv d N Y) * gasW (rieszG s bds) (β / N) Y
          ∂(Measure.pi fun _ : Fin N => μ) := by
  have hθ : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  have hZtop : gasZ μ (rieszG s bds) (β / N) N ≠ ⊤ :=
    ((gasZ_le_one μ _ (rieszG_nonneg hb.le) hθ N).trans_lt ENNReal.one_lt_top).ne
  unfold GibbsLaw
  rw [withDensity_apply _ hE, ← lintegral_indicator hE, configurationReference_eq,
    lintegral_map_equiv, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZ0)]
  refine lintegral_congr_ae ((interactionWeight_ae hs hb hβ μ).mono fun Y hY => ?_)
  dsimp only
  by_cases h : configEquiv d N Y ∈ E
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    rw [gibbsPartition_eq hs hb hβ μ, ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      hY, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZ0 hZtop), ENNReal.ofReal_toReal hZtop]
    simp
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

/-- **Occupation bound** (L2330–L2341): under the frozen law with reference `q dx`,
`P(#{l : x_l ∈ S} > k) ≤ binom(N, k+1) (e^{B K} q(S))^{k+1}`, `K = rowConst d s b qh`. -/
theorem gibbsLaw_count_gt_le {d : ℕ} (hd : 1 ≤ d) {s b qh B β : ℝ} (hs : 0 < s) (hsd : s < d)
    (hb : 0 < b) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (q : OneParticle d → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hqh : ∀ x, q x ≤ qh) {N : ℕ} (hN : 1 ≤ N) {S : Set (OneParticle d)} (hS : MeasurableSet S)
    [DecidablePred (· ∈ S)] (k : ℕ) :
    GibbsLaw (N := N) (ReferenceLaw (fun _ => 0) q) s (s * b * β) 0
        {X | k < (Finset.univ.filter fun l => ParticlePosition X l ∈ S).card} ≤
      (N.choose (k + 1) : ℝ≥0∞) *
        (ENNReal.ofReal (Real.exp (B * rowConst d s b qh)) *
          ReferenceLaw (fun _ => 0) q S) ^ (k + 1) := by
  set ν := ReferenceLaw (fun _ => 0) q with hν
  have := referenceLaw_isProbability q hq0 hq1
  have := referenceLaw_nullSingleton hd q hq1
  set K := rowConst d s b qh
  have hqh0 : 0 ≤ qh := by
    by_contra h
    push Not at h
    have : ∫ x, q x ≤ ∫ _x : OneParticle d, (0 : ℝ) := by
      by_cases hqi : Integrable q
      · exact integral_mono hqi (integrable_zero _ _ _) fun x => (hqh x).trans h.le
      · rw [integral_undef hqi]; simp
    rw [hq1] at this; simp at this; linarith
  have hK0 : 0 ≤ K := rowConst_nonneg hb.le hqh0
  have hKx : ∀ᵐ x, ∫ y, b * ‖x - y‖ ^ (-s) * q y ≤ K :=
    Filter.Eventually.of_forall fun x => row_bound hd hs.le hsd hb.le q hq0 hq1 hqh x
  have hKae := kernel_bound_ae hd hb.le hs.le hsd q hqm hq0 hq1 hKx
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set θ := β / ((n + 1 : ℕ) : ℝ) with hθdef
  have hθ : 0 ≤ θ := by positivity
  have hθn : θ * n ≤ B := by
    rw [hθdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hg := measurable_rieszG (d := d) s b
  have hgs := rieszG_symm (d := d) s b
  have hg0 := rieszG_nonneg (d := d) (s := s) hb.le
  have hZ0 := gasZ_ne_zero ν (rieszG s b) hg hgs hg0 hθ hK0 hKae (n + 1)
  have hZtop : gasZ ν (rieszG s b) θ (n + 1) ≠ ⊤ :=
    ((gasZ_le_one ν _ hg0 hθ _).trans_lt ENNReal.one_lt_top).ne
  have hEm : MeasurableSet
      {X : ParticleConfig d (n + 1) | k < (Finset.univ.filter fun l => ParticlePosition X l ∈ S).card} := by
    have : {X : ParticleConfig d (n + 1) |
        k < (Finset.univ.filter fun l => ParticlePosition X l ∈ S).card} =
        (configEquiv d (n + 1)).symm ⁻¹'
          {Y : Fin (n + 1) → OneParticle d | k < (Finset.univ.filter fun l => Y l ∈ S).card} := by
      ext X; rfl
    rw [this]
    refine (configEquiv d (n + 1)).symm.measurable ?_
    have hset : {Y : Fin (n + 1) → OneParticle d | k < (Finset.univ.filter fun l => Y l ∈ S).card} =
        ⋃ T ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (n + 1))),
          {Y : Fin (n + 1) → OneParticle d | ∀ l ∈ T, Y l ∈ S} := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hY
        exact count_gt_subset S k Y hY
      · rintro ⟨T, hT, hTS⟩
        have hcard := (Finset.mem_powersetCard.mp hT).2
        have hsub : T ⊆ Finset.univ.filter fun l => Y l ∈ S := fun l hl =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTS l hl⟩
        have := Finset.card_le_card hsub
        omega
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun T _ => ?_
    have : {Y : Fin (n + 1) → OneParticle d | ∀ l ∈ T, Y l ∈ S} =
        ⋂ l ∈ T, (fun Y : Fin (n + 1) → OneParticle d => Y l) ⁻¹' S := by ext Y; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun l _ => measurable_pi_apply l hS
  have hmain := lintegral_count_gt_le ν (rieszG s b) hg hgs hg0 hθ hK0 hKae (n := n) hS k
  have hexp : ENNReal.ofReal (Real.exp (θ * n * K)) ≤ ENNReal.ofReal (Real.exp (B * K)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθn hK0))
  rw [gibbsLaw_apply hs hb hβ ν hZ0 hEm]
  have hind : ∀ Y : Fin (n + 1) → OneParticle d,
      {X : ParticleConfig d (n + 1) | k < (Finset.univ.filter fun l => ParticlePosition X l ∈ S).card}.indicator
          (1 : ParticleConfig d (n + 1) → ℝ≥0∞) (configEquiv d (n + 1) Y) =
        Set.indicator {Y : Fin (n + 1) → OneParticle d |
          k < (Finset.univ.filter fun l => Y l ∈ S).card} (1 : (Fin (n + 1) → OneParticle d) → ℝ≥0∞) Y := by
    intro Y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, particlePosition_configEquiv, Pi.one_apply]
  simp_rw [hind]
  calc (gasZ ν (rieszG s b) θ (n + 1))⁻¹ *
        ∫⁻ Y, Set.indicator {Y : Fin (n + 1) → OneParticle d |
          k < (Finset.univ.filter fun l => Y l ∈ S).card} 1 Y * gasW (rieszG s b) θ Y
          ∂(Measure.pi fun _ : Fin (n + 1) => ν)
      ≤ (gasZ ν (rieszG s b) θ (n + 1))⁻¹ * (((n + 1).choose (k + 1) : ℝ≥0∞) *
          ((ENNReal.ofReal (Real.exp (θ * n * K)) * ν S) ^ (k + 1) *
            gasZ ν (rieszG s b) θ (n + 1))) := mul_le_mul_right hmain _
    _ = (gasZ ν (rieszG s b) θ (n + 1))⁻¹ * gasZ ν (rieszG s b) θ (n + 1) *
          (((n + 1).choose (k + 1) : ℝ≥0∞) *
            (ENNReal.ofReal (Real.exp (θ * n * K)) * ν S) ^ (k + 1)) := by ring
    _ ≤ _ := by
        rw [ENNReal.inv_mul_cancel hZ0 hZtop, one_mul]
        gcongr

end RieszPoincare.Providers.EuclidBulk
