import RieszPoincare.Providers.EuclidLimFirst.Translate
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# `pr:macroeu#beta-zero-density`, step 3: absolute continuity (source L2800–L2803)

Translation quasi-invariance on compact sets (`measureReal_le_translate`, via smooth Urysohn
functions) and Fubini over translations by `h ∈ B₁` show that Lebesgue-null compact sets are
`μ`-null; weak regularity of `μ` concludes `μ ≪ vol` (`absCont_of_div`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal Manifold

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore

variable {d : ℕ}


variable {μ : Measure (OneParticle d)} [IsProbabilityMeasure μ] {K : ℕ → ℝ}

lemma measureReal_le_translate (hK : ∀ R, 0 ≤ K R)
    (hdiv : ∀ (R : ℕ) (v : (OneParticle d) → (OneParticle d)), ContDiff ℝ ∞ v → tsupport v ⊆ closedBall (0 : (OneParticle d)) R →
      (∀ x, ‖v x‖ ≤ 1) → |∫ x, divergence v x ∂μ| ≤ K R * ∫ x, ‖v x‖ ∂μ)
    {C : Set (OneParticle d)} (hC : IsCompact C) {R : ℕ} (hCR : C ⊆ closedBall (0 : (OneParticle d)) R) {h : (OneParticle d)}
    (hh : ‖h‖ ≤ 1) :
    μ.real C ≤ Real.exp (K (R + 3)) * μ.real ((fun x => x + h) ⁻¹' C) := by
  have hmeas : Measurable fun x : (OneParticle d) => x + h := measurable_id.add_const h
  have hδ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → μ.real C ≤ Real.exp (K (R + 3)) *
      μ.real ((fun x => x + h) ⁻¹' cthickening δ C) := by
    intro δ hδ0 hδ1
    obtain ⟨g, hg0, hg1, hg01⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, (OneParticle d))
      (n := (⊤ : ℕ∞)) (isOpen_thickening : IsOpen (thickening δ C)).isClosed_compl hC.isClosed
      (disjoint_compl_left_iff_subset.2 (self_subset_thickening hδ0 C))
    set φ : (OneParticle d) → ℝ := fun x => g x with hφdef
    have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 g.contMDiff
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => (hg01 x).1
    have hφ1 : ∀ x, φ x ≤ 1 := fun x => (hg01 x).2
    have hsupp : tsupport φ ⊆ cthickening δ C := by
      refine (closure_mono fun x hx => ?_).trans (closure_thickening_subset_cthickening δ C)
      by_contra hnot
      exact hx (hg0 hnot)
    have hball : cthickening δ C ⊆ closedBall (0 : (OneParticle d)) ((R + 1 : ℕ) : ℝ) := by
      refine (cthickening_subset_of_subset δ hCR).trans ?_
      rw [cthickening_closedBall hδ0.le (Nat.cast_nonneg R)]
      exact closedBall_subset_closedBall (by push_cast; linarith)
    have hφR := hsupp.trans hball
    have hφi : Integrable φ μ := Integrable.of_bound hφ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hφ0 x)]; exact hφ1 x)
    have h1 : μ.real C ≤ ∫ x, φ x ∂μ := by
      rw [← integral_indicator_one hC.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hC.measurableSet) hφi
        fun x => ?_
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]; exact le_of_eq (hg1 hx).symm
      · rw [indicator_of_notMem hx]; exact hφ0 x
    have h2 := integral_le_translate hK hdiv hφ hφ0 hφ1 hφR hh
    have hpre : MeasurableSet ((fun x => x + h) ⁻¹' cthickening δ C) :=
      hmeas isClosed_cthickening.measurableSet
    have h3 : ∫ x, φ (x + h) ∂μ ≤ μ.real ((fun x => x + h) ⁻¹' cthickening δ C) := by
      rw [← integral_indicator_one hpre]
      refine integral_mono (Integrable.of_bound
        (hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hφ0 _)]; exact hφ1 _))
        ((integrable_const (1 : ℝ)).indicator hpre) fun x => ?_
      by_cases hx : x + h ∈ cthickening δ C
      · rw [indicator_of_mem (show x ∈ (fun x => x + h) ⁻¹' cthickening δ C from hx)]
        exact hφ1 _
      · rw [indicator_of_notMem (show x ∉ (fun x => x + h) ⁻¹' cthickening δ C from hx)]
        exact le_of_eq (image_eq_zero_of_notMem_tsupport fun h' => hx (hsupp h'))
    have hR3 : ((R + 1 : ℕ) + 2 : ℕ) = R + 3 := by omega
    rw [hR3] at h2
    calc μ.real C ≤ ∫ x, φ x ∂μ := h1
      _ ≤ Real.exp (K (R + 3)) * ∫ x, φ (x + h) ∂μ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  -- `δ → 0`
  set ν := μ.map (fun x : (OneParticle d) => x + h)
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  have hν : ∀ S, MeasurableSet S → ν S = μ ((fun x => x + h) ⁻¹' S) := fun S hS =>
    Measure.map_apply hmeas hS
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := ν) ⟨1, one_pos, measure_ne_top _ _⟩
    hC.isClosed
  have hr : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim' : Tendsto (fun k : ℕ => μ.real ((fun x => x + h) ⁻¹' cthickening (1 / ((k : ℝ) + 1)) C))
      atTop (𝓝 (μ.real ((fun x => x + h) ⁻¹' C))) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top ν C)).comp (hlim.comp hr)
    simp only [Function.comp_def] at this
    rw [hν C hC.measurableSet] at this
    refine this.congr fun k => ?_
    rw [hν _ isClosed_cthickening.measurableSet]
    rfl
  refine ge_of_tendsto (hlim'.const_mul (Real.exp (K (R + 3)))) (Eventually.of_forall fun k => ?_)
  refine hδ _ (by positivity) ?_
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma measure_eq_zero_of_compact (hK : ∀ R, 0 ≤ K R)
    (hdiv : ∀ (R : ℕ) (v : (OneParticle d) → (OneParticle d)), ContDiff ℝ ∞ v → tsupport v ⊆ closedBall (0 : (OneParticle d)) R →
      (∀ x, ‖v x‖ ≤ 1) → |∫ x, divergence v x ∂μ| ≤ K R * ∫ x, ‖v x‖ ∂μ)
    {C : Set (OneParticle d)} (hC : IsCompact C) {R : ℕ} (hCR : C ⊆ closedBall (0 : (OneParticle d)) R)
    (hvol : volume C = 0) : μ C = 0 := by
  set S : Set ((OneParticle d) × (OneParticle d)) := {p | p.2 ∈ ball (0 : (OneParticle d)) 1 ∧ p.1 + p.2 ∈ C}
  have hS : MeasurableSet S :=
    (measurableSet_ball.preimage measurable_snd).inter
      (hC.isClosed.measurableSet.preimage (measurable_fst.add measurable_snd))
  have hprod : (μ.prod (volume : Measure (OneParticle d))) S = 0 := by
    rw [Measure.prod_apply hS]
    have h0 : ∀ x, (volume : Measure (OneParticle d)) (Prod.mk x ⁻¹' S) = 0 := fun x => by
      refine measure_mono_null (t := (fun y => x + y) ⁻¹' C) (fun y hy => hy.2) ?_
      rw [measure_preimage_add]; exact hvol
    simp [h0]
  rw [Measure.prod_apply_symm hS] at hprod
  have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).1 hprod
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ ball (0 : (OneParticle d)) 1, μ ((fun x => (x, y)) ⁻¹' S) = 0 := by
    by_contra hno
    push_neg at hno
    have hsub : ball (0 : (OneParticle d)) 1 ⊆ {y | μ ((fun x => (x, y)) ⁻¹' S) ≠ 0} := fun y hy => hno y hy
    have h0 : volume {y : (OneParticle d) | μ ((fun x => (x, y)) ⁻¹' S) ≠ 0} = 0 := by
      have := ae_iff.1 hae
      simpa using this
    exact (measure_ball_pos volume (0 : (OneParticle d)) one_pos).ne' (measure_mono_null hsub h0)
  have hslice : (fun x => (x, y)) ⁻¹' S = (fun x => x + y) ⁻¹' C := by
    ext x
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨hy, h⟩
  rw [hslice] at hy0
  have := measureReal_le_translate hK hdiv hC hCR (h := y) (by
    simpa using (mem_ball_zero_iff.1 hy).le)
  rw [measureReal_def, measureReal_def, hy0, ENNReal.toReal_zero, mul_zero] at this
  exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm this ENNReal.toReal_nonneg) |>.resolve_right
    (measure_ne_top μ C)

/-- **Absolute continuity from the divergence bound.** -/
theorem absCont_of_div (hK : ∀ R, 0 ≤ K R)
    (hdiv : ∀ (R : ℕ) (v : (OneParticle d) → (OneParticle d)), ContDiff ℝ ∞ v → tsupport v ⊆ closedBall (0 : (OneParticle d)) R →
      (∀ x, ‖v x‖ ≤ 1) → |∫ x, divergence v x ∂μ| ≤ K R * ∫ x, ‖v x‖ ∂μ) :
    μ ≪ volume := by
  intro A hA
  obtain ⟨t, hAt, htm, ht0⟩ := exists_measurable_superset_of_null hA
  refine measure_mono_null hAt ?_
  have hcover : t = ⋃ n : ℕ, t ∩ ball (0 : (OneParticle d)) n := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
    constructor
    · intro hx; obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, hx, hn⟩
    · rintro ⟨n, hx, -⟩; exact hx
  rw [hcover]
  refine measure_iUnion_null fun n => ?_
  set An := t ∩ ball (0 : (OneParticle d)) n
  have hAn : MeasurableSet An := htm.inter measurableSet_ball
  have hAn0 : volume An = 0 := measure_mono_null inter_subset_left ht0
  by_contra hne
  obtain ⟨F, hFA, hF, hlt⟩ := hAn.exists_isClosed_sdiff_lt (measure_ne_top μ An) hne
  have hFc : IsCompact F := (isCompact_closedBall (0 : (OneParticle d)) n).of_isClosed_subset hF
    (hFA.trans (inter_subset_right.trans ball_subset_closedBall))
  have hF0 : μ F = 0 := measure_eq_zero_of_compact hK hdiv hFc
    (hFA.trans (inter_subset_right.trans ball_subset_closedBall))
    (measure_mono_null hFA hAn0)
  have : μ An ≤ μ F + μ (An \ F) :=
    (measure_mono (fun x hx => by
      by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · exact Or.inr ⟨hx, hxF⟩)).trans (measure_union_le F (An \ F))
  rw [hF0, zero_add] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl _)

end RieszPoincare.EuclidLimFirst
