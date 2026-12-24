module

public import RieszPoincare.Providers.TorusPair.Continuum.SliceIntegral

@[expose] public section

/-!
# `∫_{ℝ^{n+1}} (|k|²)^{-q} g(k₀) dk = cq n q · ∫_ℝ g(t)|t|^{n−2q} dt`
-/

open MeasureTheory Set Filter Topology

namespace RieszPoincare.WholeTail.Kraichnan

theorem integral_slice {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : (n : ℝ) < 2 * q) (g : ℝ → ℝ)
    (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hgi : Integrable (fun t => g t * |t| ^ ((n : ℝ) - 2 * q))) :
    Integrable (fun k : EuclideanSpace ℝ (Fin (n + 1)) => (‖k‖ ^ 2) ^ (-q) * g (k 0)) ∧
    ∫ k : EuclideanSpace ℝ (Fin (n + 1)), (‖k‖ ^ 2) ^ (-q) * g (k 0)
      = cq n q * ∫ t, g t * |t| ^ ((n : ℝ) - 2 * q) := by
  set F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun x => (x.1 ^ 2 + ‖x.2‖ ^ 2) ^ (-q) * g x.1
    with hF
  have hFm : Measurable F := by
    simp only [hF]
    exact ((measurable_fst.pow_const 2).add (measurable_snd.norm.pow_const 2)).pow_const _
      |>.mul (hgm.comp measurable_fst)
  have hc0 : 0 ≤ cq n q := (cq_pos hn hq).le
  have hJ0 : 0 ≤ ∫ t, g t * |t| ^ ((n : ℝ) - 2 * q) :=
    integral_nonneg fun t => mul_nonneg (hg0 t) (by positivity)
  have hlin : ∫⁻ k : EuclideanSpace ℝ (Fin (n + 1)), ENNReal.ofReal ((‖k‖ ^ 2) ^ (-q) * g (k 0))
      = ENNReal.ofReal (cq n q * ∫ t, g t * |t| ^ ((n : ℝ) - 2 * q)) := by
    have hmp := measurePreserving_split n
    have e : ∀ k : EuclideanSpace ℝ (Fin (n + 1)), ENNReal.ofReal ((‖k‖ ^ 2) ^ (-q) * g (k 0))
        = (ENNReal.ofReal ∘ F) (k 0, tailE n k) := fun k => by
      simp only [Function.comp, hF, norm_sq_split]
    rw [lintegral_congr e, hmp.lintegral_comp (ENNReal.measurable_ofReal.comp hFm),
      lintegral_prod _ (ENNReal.measurable_ofReal.comp hFm).aemeasurable]
    have hinner : ∀ᵐ t ∂(volume : Measure ℝ),
        ∫⁻ u : EuclideanSpace ℝ (Fin n), (ENNReal.ofReal ∘ F) (t, u)
          = ENNReal.ofReal (g t * |t| ^ ((n : ℝ) - 2 * q) * cq n q) := by
      have hnull : (volume : Measure ℝ) {0} = 0 := Real.volume_singleton
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
      have ht0 : t ≠ 0 := ht
      obtain ⟨hint, heq⟩ := integral_shifted hn hq ht0
      simp only [Function.comp, hF]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.mul_const (g t))
        (Eventually.of_forall fun u => mul_nonneg (by positivity) (hg0 t))]
      rw [integral_mul_const, heq]
      ring_nf
    rw [lintegral_congr_ae hinner, ← ofReal_integral_eq_lintegral_ofReal (hgi.mul_const _)
      (Eventually.of_forall fun t => mul_nonneg (mul_nonneg (hg0 t) (by positivity)) hc0),
      integral_mul_const, mul_comm]
  have hfm : AEStronglyMeasurable
      (fun k : EuclideanSpace ℝ (Fin (n + 1)) => (‖k‖ ^ 2) ^ (-q) * g (k 0)) volume := by
    have hk0 : Measurable fun k : EuclideanSpace ℝ (Fin (n + 1)) => k 0 :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).measurable
    exact ((measurable_norm.pow_const 2).pow_const _ |>.mul (hgm.comp hk0)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] fun k : EuclideanSpace ℝ (Fin (n + 1)) => (‖k‖ ^ 2) ^ (-q) * g (k 0) :=
    Eventually.of_forall fun k => mul_nonneg (by positivity) (hg0 _)
  refine ⟨⟨hfm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hlin]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hfm, hlin,
      ENNReal.toReal_ofReal (mul_nonneg hc0 hJ0)]

end RieszPoincare.WholeTail.Kraichnan
