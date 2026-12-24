module

public import RieszPoincare.Providers.BulkCube.Core

@[expose] public section

/-!
# Multiplier and rescaling (App. A, L4659 and L4740)

* `unit_multiplier`: at unit scale, bounded comparison `eq:bounded-comparison` removes a
  multiplier `m` of ratio at most `D` (cost `D²`), and the variance is the weighted variance
  with the weighted mean `∫ f ρ / ∫ ρ`, `ρ = e^{-H} m`.
* `rect_fixed_n`: rescaling `X = b + l Y` ("Rescale all coordinates by `l`" and "Scaling back by
  `l` supplies the factor `l²`"), for a fixed particle number `n`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.BulkCube

variable {n d : ℕ}

/-! ### Weighted variance -/

lemma integral_sq_sub_mul {ι : Type*} [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    {g ρ : EuclideanSpace ℝ ι → ℝ} (h0 : IntegrableOn ρ S)
    (h1 : IntegrableOn (fun x => g x * ρ x) S) (h2 : IntegrableOn (fun x => g x ^ 2 * ρ x) S)
    (a : ℝ) :
    ∫ x in S, (g x - a) ^ 2 * ρ x =
      (∫ x in S, g x ^ 2 * ρ x) - 2 * a * (∫ x in S, g x * ρ x) + a ^ 2 * ∫ x in S, ρ x := by
  have e : ∀ x, (g x - a) ^ 2 * ρ x = (g x ^ 2 * ρ x - (2 * a) * (g x * ρ x)) + a ^ 2 * ρ x :=
    fun x => by ring
  simp_rw [e]
  have i1 : Integrable (fun x => g x ^ 2 * ρ x - (2 * a) * (g x * ρ x)) (volume.restrict S) :=
    h2.sub (h1.const_mul _)
  rw [integral_add i1 (h0.const_mul _), integral_sub h2 (h1.const_mul _), integral_const_mul,
    integral_const_mul]

/-- The weighted mean minimises `∫ (g - a)² ρ`. -/
lemma weighted_mean_le {ι : Type*} [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    {g ρ : EuclideanSpace ℝ ι → ℝ} (h0 : IntegrableOn ρ S)
    (h1 : IntegrableOn (fun x => g x * ρ x) S) (h2 : IntegrableOn (fun x => g x ^ 2 * ρ x) S)
    (hpos : 0 < ∫ x in S, ρ x) (c : ℝ) :
    ∫ x in S, (g x - (∫ y in S, g y * ρ y) / ∫ y in S, ρ y) ^ 2 * ρ x ≤
      ∫ x in S, (g x - c) ^ 2 * ρ x := by
  rw [integral_sq_sub_mul h0 h1 h2, integral_sq_sub_mul h0 h1 h2]
  set I0 := ∫ x in S, ρ x
  set I1 := ∫ x in S, g x * ρ x
  have key : (c - I1 / I0) ^ 2 * I0 = c ^ 2 * I0 - 2 * c * I1 + I1 ^ 2 / I0 := by
    field_simp; ring
  have : 0 ≤ (c - I1 / I0) ^ 2 * I0 := mul_nonneg (sq_nonneg _) hpos.le
  have e2 : (I1 / I0) ^ 2 * I0 = I1 ^ 2 / I0 := by field_simp
  have e3 : 2 * (I1 / I0) * I1 = 2 * (I1 ^ 2 / I0) := by ring
  nlinarith

/-! ### Unit scale with a multiplier -/

/-- **Bounded comparison at unit scale**: weighted Poincaré inequality for
`ρ = e^{-H} m`, `m` of ratio at most `D` on `Q^n`. -/
theorem unit_multiplier (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Fin d → ℝ, (∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) → ∀ A : ℝ, 0 ≤ A →
      A ≤ D → ∀ m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, Measurable m →
      (∀ X ∈ boxConfig 0 L, 0 < m X) →
      (∀ X ∈ boxConfig 0 L, ∀ Y ∈ boxConfig 0 L, m X ≤ D * m Y) →
      ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f →
      ∫ X in boxConfig 0 L, (f X - (∫ Y in boxConfig 0 L,
          f Y * (Real.exp (-rieszInteraction A s Y) * m Y)) /
          ∫ Y in boxConfig 0 L, Real.exp (-rieszInteraction A s Y) * m Y) ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) ≤
        C * ∫ X in boxConfig 0 L, ‖gradient f X‖ ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) := by
  obtain ⟨C0, hC0, hcore⟩ := core_unit (n := n) hd hs D
  refine ⟨D ^ 2 * C0, by positivity, ?_⟩
  intro L hL A hA hAD m hm hmpos hmrat f hf
  set Q := boxConfig (n := n) 0 L
  have hQm : MeasurableSet Q := measurableSet_boxConfig L
  have hQc : IsCompact Q := isCompact_boxConfig hL
  have hfc : Continuous f := hf.continuous
  set w : EuclideanSpace ℝ (Fin n × Fin d) → ℝ := fun Y => Real.exp (-rieszInteraction A s Y)
  have hwm : Measurable w := measurable_weight A s
  set ρ : EuclideanSpace ℝ (Fin n × Fin d) → ℝ := fun Y => w Y * m Y
  have h0Q : (0 : EuclideanSpace ℝ (Fin n × Fin d)) ∈ Q := fun p => by
    obtain ⟨h1, _⟩ := hL p.2
    simp only [PiLp.zero_apply, Pi.zero_apply, zero_add, mem_Icc]
    constructor <;> linarith
  set m₀ := m 0
  have hm₀ : 0 < m₀ := hmpos 0 h0Q
  have hmup : ∀ X ∈ Q, m X ≤ D * m₀ := fun X hX => hmrat X hX 0 h0Q
  have hmlo : ∀ X ∈ Q, m₀ ≤ D * m X := fun X hX => hmrat 0 h0Q X hX
  have hD1 : 1 ≤ D := by
    have := hmrat 0 h0Q 0 h0Q
    by_contra h; push_neg at h; nlinarith
  have hw01 : ∀ X, 0 < w X ∧ w X ≤ 1 := fun X => ⟨Real.exp_pos _, exp_neg_interaction_le_one hA s X⟩
  -- integrability of `g ρ` for continuous `g`
  have hint : ∀ g : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, Continuous g →
      IntegrableOn (fun Y => g Y * ρ Y) Q := by
    intro g hg
    refine ((hg.norm.continuousOn.integrableOn_compact hQc).const_mul (D * m₀)).mono'
      (hg.measurable.mul (hwm.mul hm)).aestronglyMeasurable ((ae_restrict_iff' hQm).2
        (Filter.Eventually.of_forall fun Y hY => ?_))
    have hmY := hmpos Y hY
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hw01 Y).1.le hmY.le)]
    calc ‖g Y‖ * (w Y * m Y) ≤ ‖g Y‖ * (1 * (D * m₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hw01 Y).2 (hmup Y hY) hmY.le zero_le_one)
            (norm_nonneg _)
      _ = D * m₀ * ‖g Y‖ := by ring
  have hint0 : IntegrableOn ρ Q := by simpa using hint (fun _ => 1) continuous_const
  have hρ0 : ∀ Y ∈ Q, 0 < ρ Y := fun Y hY => mul_pos (hw01 Y).1 (hmpos Y hY)
  have hpos : 0 < ∫ Y in Q, ρ Y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hQm).2
      (Filter.Eventually.of_forall fun Y hY => (hρ0 Y hY).le)) hint0]
    have hsub : Spi hd 1 ⊆ Function.support ρ ∩ Q := fun Y hY => by
      have hYQ := Fpi_subset_box hd L 1 (Spi_subset_Fpi hd hL 1 hY)
      exact ⟨(hρ0 Y hYQ).ne', hYQ⟩
    exact (volume_Spi_pos hd 1).trans_le (measure_mono hsub)
  obtain ⟨c, hc⟩ := hcore L hL A hA hAD f hf
  have hG : Continuous fun Y => ‖gradient f Y‖ ^ 2 := continuous_normGradSq f hf
  have hfcc : Continuous fun Y => (f Y - c) ^ 2 := (hfc.sub continuous_const).pow 2
  have s1 := weighted_mean_le hint0 (hint f hfc) (hint (fun Y => f Y ^ 2) (hfc.pow 2)) hpos c
  have s2 : ∫ X in Q, (f X - c) ^ 2 * ρ X ≤ D * m₀ * ∫ X in Q, (f X - c) ^ 2 * w X := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint _ hfcc)
      ((integrableOn_mul_weight hL hA s hfcc).const_mul _) hQm fun X hX => ?_
    have := hmup X hX
    have h0 : 0 ≤ (f X - c) ^ 2 * w X := mul_nonneg (sq_nonneg _) (hw01 X).1.le
    calc (f X - c) ^ 2 * ρ X = (f X - c) ^ 2 * w X * m X := by simp only [ρ]; ring
      _ ≤ (f X - c) ^ 2 * w X * (D * m₀) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have s3 : ∫ X in Q, ‖gradient f X‖ ^ 2 * w X ≤
      D / m₀ * ∫ X in Q, ‖gradient f X‖ ^ 2 * ρ X := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_mul_weight hL hA s hG)
      ((hint _ hG).const_mul _) hQm fun X hX => ?_
    have h1 : 1 ≤ D / m₀ * m X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm₀, one_mul]; exact hmlo X hX
    have h0 : 0 ≤ ‖gradient f X‖ ^ 2 * w X := mul_nonneg (sq_nonneg _) (hw01 X).1.le
    calc ‖gradient f X‖ ^ 2 * w X = ‖gradient f X‖ ^ 2 * w X * 1 := (mul_one _).symm
      _ ≤ ‖gradient f X‖ ^ 2 * w X * (D / m₀ * m X) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by simp only [ρ]; ring
  have hD0 : 0 ≤ D * m₀ := by positivity
  calc _ ≤ ∫ X in Q, (f X - c) ^ 2 * ρ X := s1
    _ ≤ D * m₀ * ∫ X in Q, (f X - c) ^ 2 * w X := s2
    _ ≤ D * m₀ * (C0 * ∫ X in Q, ‖gradient f X‖ ^ 2 * w X) :=
        mul_le_mul_of_nonneg_left hc hD0
    _ ≤ D * m₀ * (C0 * (D / m₀ * ∫ X in Q, ‖gradient f X‖ ^ 2 * ρ X)) := by gcongr
    _ = D ^ 2 * C0 * ∫ X in Q, ‖gradient f X‖ ^ 2 * ρ X := by field_simp

/-! ### Rescaling -/

/-- The common shift `B(i, a) = b_a`. -/
def shiftVec (b : Fin d → ℝ) : EuclideanSpace ℝ (Fin n × Fin d) := WithLp.toLp 2 (fun p => b p.2)

lemma mem_box_affine {b L : Fin d → ℝ} {l : ℝ} (hl : 0 < l) (Y : EuclideanSpace ℝ (Fin n × Fin d)) :
    shiftVec b + l • Y ∈ boxConfig b L ↔ Y ∈ boxConfig 0 (fun a => L a / l) := by
  refine forall_congr' fun p => ?_
  simp only [shiftVec, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    Pi.zero_apply, zero_add, mem_Icc]
  rw [le_div_iff₀ hl]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

lemma measurableSet_boxConfig' (b L : Fin d → ℝ) : MeasurableSet (boxConfig (n := n) b L) :=
  (isClosed_coordBox (fun p => b p.2) (fun p => b p.2 + L p.2)).measurableSet

lemma setIntegral_box_affine (b L : Fin d → ℝ) {l : ℝ} (hl : 0 < l)
    (φ : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) :
    ∫ X in boxConfig b L, φ X =
      l ^ Fintype.card (Fin n × Fin d) *
        ∫ Y in boxConfig 0 (fun a => L a / l), φ (shiftVec b + l • Y) := by
  rw [← integral_indicator (measurableSet_boxConfig' b L),
    CubePoincare.integral_affine _ (shiftVec b) hl.ne', ← integral_indicator
      (measurableSet_boxConfig' 0 _), abs_of_pos (pow_pos hl _)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  dsimp only
  by_cases h : Y ∈ boxConfig (n := n) 0 (fun a => L a / l)
  · rw [indicator_of_mem h, indicator_of_mem ((mem_box_affine hl Y).2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((mem_box_affine hl Y).1 h'))]

lemma particle_affine (b : Fin d → ℝ) (l : ℝ) (Y : EuclideanSpace ℝ (Fin n × Fin d)) (i j : Fin n) :
    particle (shiftVec b + l • Y) i - particle (shiftVec b + l • Y) j =
      l • (particle Y i - particle Y j) := by
  ext a
  simp only [particle, shiftVec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.toLp_apply, smul_eq_mul]
  ring

lemma rieszInteraction_affine (b : Fin d → ℝ) {l : ℝ} (hl : 0 < l) (A s : ℝ)
    (Y : EuclideanSpace ℝ (Fin n × Fin d)) :
    rieszInteraction A s (shiftVec b + l • Y) = rieszInteraction (A * l ^ (-s)) s Y := by
  unfold rieszInteraction
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [particle_affine, norm_smul, Real.norm_of_nonneg hl.le,
      Real.mul_rpow hl.le (norm_nonneg _)]
  · simp

lemma norm_gradient_affine (b : Fin d → ℝ) {l : ℝ} (hl : 0 < l)
    (f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (hf : ContDiff ℝ 1 f)
    (Y : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖gradient (fun Z => f (shiftVec b + l • Z)) Y‖ = l * ‖gradient f (shiftVec b + l • Y)‖ := by
  rw [CubePoincare.norm_gradient_eq, CubePoincare.norm_gradient_eq]
  have hT : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n × Fin d) => shiftVec b + l • Z)
      (l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n × Fin d))) Y :=
    ((hasFDerivAt_id Y).const_smul l).const_add _
  have hdf : HasFDerivAt f (fderiv ℝ f (shiftVec b + l • Y)) (shiftVec b + l • Y) :=
    (hf.differentiable (by norm_num) _).hasFDerivAt
  rw [show (fun Z => f (shiftVec b + l • Z)) = f ∘ (fun Z => shiftVec b + l • Z) from rfl,
    (hdf.comp Y hT).fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    norm_smul, Real.norm_of_nonneg hl.le]

/-- **Fixed particle number**: the rectangular extension with constant `C(d, s, n, D)`. -/
theorem rect_fixed_n (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 < l → ∀ b L : Fin d → ℝ,
      (∀ a, l / 2 ≤ L a ∧ L a ≤ l) → ∀ A : ℝ, 0 ≤ A → A * l ^ (-s) ≤ D →
      ∀ m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, Measurable m →
      (∀ X ∈ boxConfig b L, 0 < m X) →
      (∀ X ∈ boxConfig b L, ∀ Y ∈ boxConfig b L, m X ≤ D * m Y) →
      ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f →
      ∫ X in boxConfig b L, (f X - (∫ Y in boxConfig b L,
          f Y * (Real.exp (-rieszInteraction A s Y) * m Y)) /
          ∫ Y in boxConfig b L, Real.exp (-rieszInteraction A s Y) * m Y) ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) ≤
        C * l ^ 2 * ∫ X in boxConfig b L, ‖gradient f X‖ ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) := by
  obtain ⟨C, hC0, hC⟩ := unit_multiplier (n := n) hd hs D
  refine ⟨C, hC0, ?_⟩
  intro l hl b L hL A hA hAD m hm hmpos hmrat f hf
  set T : EuclideanSpace ℝ (Fin n × Fin d) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun Y => shiftVec b + l • Y
  have hTc : Continuous T := by fun_prop
  set L' : Fin d → ℝ := fun a => L a / l
  have hL' : ∀ a, 1 / 2 ≤ L' a ∧ L' a ≤ 1 := by
    intro a
    obtain ⟨h1, h2⟩ := hL a
    simp only [L']
    constructor
    · rw [le_div_iff₀ hl]; linarith
    · rw [div_le_iff₀ hl]; linarith
  have hAl : 0 ≤ A * l ^ (-s) := mul_nonneg hA (Real.rpow_nonneg hl.le _)
  have hmT : Measurable (m ∘ T) := hm.comp hTc.measurable
  have hgf : ContDiff ℝ 1 (fun Y => f (T Y)) :=
    hf.comp (contDiff_const.add (contDiff_id.const_smul l))
  have hmem := fun Y => (mem_box_affine (L := L) (n := n) hl (b := b) Y)
  have key := hC L' hL' (A * l ^ (-s)) hAl hAD (m ∘ T) hmT
    (fun Y hY => hmpos _ ((hmem Y).2 hY))
    (fun X hX Y hY => hmrat _ ((hmem X).2 hX) _ ((hmem Y).2 hY)) _ hgf
  simp only [Function.comp, ← rieszInteraction_affine b hl] at key
  set N := Fintype.card (Fin n × Fin d)
  have hlN : 0 < l ^ N := pow_pos hl N
  rw [setIntegral_box_affine b L hl, setIntegral_box_affine b L hl,
    setIntegral_box_affine b L hl, setIntegral_box_affine b L hl]
  have egrad : ∀ Y, ‖gradient (fun Z => f (T Z)) Y‖ ^ 2 = l ^ 2 * ‖gradient f (T Y)‖ ^ 2 := by
    intro Y; rw [norm_gradient_affine b hl f hf]; ring
  simp_rw [egrad] at key
  have ediv : (l ^ N * ∫ Y in boxConfig 0 L', f (T Y) *
        (Real.exp (-rieszInteraction A s (T Y)) * m (T Y))) /
      (l ^ N * ∫ Y in boxConfig 0 L', Real.exp (-rieszInteraction A s (T Y)) * m (T Y)) =
      (∫ Y in boxConfig 0 L', f (T Y) * (Real.exp (-rieszInteraction A s (T Y)) * m (T Y))) /
      ∫ Y in boxConfig 0 L', Real.exp (-rieszInteraction A s (T Y)) * m (T Y) :=
    mul_div_mul_left _ _ hlN.ne'
  rw [ediv]
  have eR : ∫ Y in boxConfig 0 L', l ^ 2 * ‖gradient f (T Y)‖ ^ 2 *
        (Real.exp (-rieszInteraction A s (T Y)) * m (T Y)) =
      l ^ 2 * ∫ Y in boxConfig 0 L', ‖gradient f (T Y)‖ ^ 2 *
        (Real.exp (-rieszInteraction A s (T Y)) * m (T Y)) := by
    rw [← integral_const_mul]; congr 1; funext Y; ring
  rw [eR] at key
  calc l ^ N * _ ≤ l ^ N * (C * (l ^ 2 * ∫ Y in boxConfig 0 L', ‖gradient f (T Y)‖ ^ 2 *
        (Real.exp (-rieszInteraction A s (T Y)) * m (T Y)))) :=
        mul_le_mul_of_nonneg_left key hlN.le
    _ = _ := by ring

end RieszPoincare.Providers.BulkCube
