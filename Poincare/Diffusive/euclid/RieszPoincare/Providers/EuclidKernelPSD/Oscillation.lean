import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Oscillation bound from an a.e. gradient bound

For a convex `S ⊆ ℝ^d` with nonempty interior and `V` locally Lipschitz on `ℝ^d` with
`‖∇V‖ ≤ L` almost everywhere on `S`: `|V x − V y| ≤ L‖x − y‖` for `x, y ∈ S`, hence
`osc_S V ≤ L · diam S`.

The nonempty-interior hypothesis is necessary: for a null `S` (e.g. a segment in `ℝ²`) the
a.e. hypothesis is vacuous.

Route: on a compact thickening of `[x, y] ⊆ interior S`, `V` is Lipschitz (`LocallyLipschitz` +
compactness), hence differentiable a.e. (Rademacher). By Tonelli, for a.e. small shift `v`, a.e.
point of the parallel segment `[x+v, y+v]` is a good point; there the one-dimensional FTC for
Lipschitz (absolutely continuous) functions gives `|V(y+v) − V(x+v)| ≤ L‖y−x‖`; continuity
lets `v → 0`, and convexity passes from interior points to `S`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace RieszPoincare.EuclidKernelPSD

/-- A locally Lipschitz map is Lipschitz on every compact set. -/
lemma exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β} (hf : LocallyLipschitz f)
    {K : Set α} (hK : IsCompact K) : ∃ C : ℝ≥0, LipschitzOnWith C f K := by
  have hfc := hf.continuous
  choose Kf tf htf hLf using hf
  have hcov : K ⊆ ⋃ x, interior (tf x) := fun x _ =>
    mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (htf x)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x => interior (tf x))
    (fun _ => isOpen_interior) hcov
  have hcov' : K ⊆ ⋃ i : F, interior (tf i) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hF hz)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (fun _ => isOpen_interior) hcov'
  obtain ⟨M, hM⟩ := isBounded_iff.1 (hK.image hfc).isBounded
  refine ⟨max (F.sup Kf) (Real.toNNReal (M / δ)), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rcases lt_or_ge (dist y x) δ with hxy | hxy
  · obtain ⟨i, hi⟩ := hleb x hx
    have hxi : x ∈ tf i := interior_subset (hi (mem_ball_self hδ))
    have hyi : y ∈ tf i := interior_subset (hi (mem_ball.2 hxy))
    have h1 := (hLf i).dist_le_mul x hxi y hyi
    have h2 : (Kf i : ℝ) ≤ (max (F.sup Kf) (Real.toNNReal (M / δ)) : ℝ≥0) := by
      exact_mod_cast le_trans (Finset.le_sup (f := Kf) i.2) (le_max_left _ _)
    calc dist (f x) (f y) ≤ Kf i * dist x y := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 dist_nonneg
  · have h1 : dist (f x) (f y) ≤ M := hM (mem_image_of_mem f hx) (mem_image_of_mem f hy)
    have hM0 : 0 ≤ M := le_trans dist_nonneg h1
    have h2 : M / δ ≤ (max (F.sup Kf) (Real.toNNReal (M / δ)) : ℝ≥0) := by
      have := le_max_right (F.sup Kf) (Real.toNNReal (M / δ))
      calc M / δ ≤ (Real.toNNReal (M / δ) : ℝ) := Real.le_coe_toNNReal _
        _ ≤ _ := by exact_mod_cast this
    rw [dist_comm] at hxy
    calc dist (f x) (f y) ≤ M := h1
      _ = M / δ * δ := by field_simp
      _ ≤ M / δ * dist x y := mul_le_mul_of_nonneg_left hxy (div_nonneg hM0 hδ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 dist_nonneg

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Interior version of the oscillation bound. -/
lemma abs_sub_le_of_mem_interior {S : Set (E d)} (hS : Convex ℝ S) {V : (E d) → ℝ}
    (hV : LocallyLipschitz V) {L : ℝ} (hL : ∀ᵐ z, z ∈ S → ‖fderiv ℝ V z‖ ≤ L)
    {x y : E d} (hx : x ∈ interior S) (hy : y ∈ interior S) :
    |V y - V x| ≤ L * ‖y - x‖ := by
  set u : E d := y - x with hu
  have hseg : segment ℝ x y ⊆ interior S := hS.interior.segment_subset hx hy
  have hsegc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδsub⟩ := hsegc.exists_cthickening_subset_open isOpen_interior hseg
  set K := cthickening δ (segment ℝ x y) with hKdef
  have hKc : IsCompact K := hsegc.cthickening
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact hV hKc
  set W := thickening δ (segment ℝ x y) with hWdef
  have hWo : IsOpen W := isOpen_thickening
  have hWK : W ⊆ K := thickening_subset_cthickening _ _
  have hWS : W ⊆ S := fun z hz => interior_subset (hδsub (hWK hz))
  -- good points: differentiable with the gradient bound
  set G : Set (E d) := {z | z ∈ W → DifferentiableAt ℝ V z ∧ ‖fderiv ℝ V z‖ ≤ L} with hGdef
  have hGae : ∀ᵐ z, z ∈ G := by
    filter_upwards [hC.ae_differentiableWithinAt_of_mem, hL] with z hz1 hz2 hzW
    exact ⟨(hz1 (hWK hzW)).differentiableAt (mem_of_superset (hWo.mem_nhds hzW) hWK),
      hz2 (hWS hzW)⟩
  set N := toMeasurable volume Gᶜ with hNdef
  have hN0 : volume N = 0 := by
    rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hGae
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGN : Gᶜ ⊆ N := subset_toMeasurable _ _
  -- Tonelli slicing along the direction `u`
  set A : Set ((E d) × ℝ) := {p | x + p.1 + p.2 • u ∈ N} with hAdef
  have hAm : MeasurableSet A :=
    hNm.preimage ((measurable_const.add measurable_fst).add (measurable_snd.smul_const u))
  have hA0 : (volume.prod volume) A = 0 := by
    rw [Measure.prod_apply_symm hAm]
    have : ∀ τ : ℝ, volume ((fun v : E d => (v, τ)) ⁻¹' A) = 0 := by
      intro τ
      have heq : (fun v : E d => (v, τ)) ⁻¹' A = (fun v => v + (x + τ • u)) ⁻¹' N := by
        ext v; simp only [mem_preimage, hAdef, mem_ofPred_eq]
        rw [show x + v + τ • u = v + (x + τ • u) by abel]
      rw [heq, measure_preimage_add_right]; exact hN0
    simp [this]
  have hslice : ∀ᵐ v : E d, ∀ᵐ τ : ℝ, x + v + τ • u ∉ N := by
    have := measure_eq_zero_iff_ae_notMem.1 hA0
    exact Measure.ae_ae_of_ae_prod this
  -- the estimate on a good parallel segment
  have hline : ∀ v : E d, ‖v‖ < δ → (∀ᵐ τ : ℝ, x + v + τ • u ∉ N) →
      |V (y + v) - V (x + v)| ≤ L * ‖u‖ := by
    intro v hv hgood
    set g : ℝ → ℝ := fun τ => V (x + v + τ • u) with hg
    have hmemW : ∀ τ ∈ Icc (0 : ℝ) 1, x + v + τ • u ∈ W := by
      intro τ hτ
      refine mem_thickening_iff.2 ⟨x + τ • u, ?_, ?_⟩
      · rw [segment_eq_image']; exact ⟨τ, hτ, rfl⟩
      · rw [dist_eq_norm, show x + v + τ • u - (x + τ • u) = v by abel]; exact hv
    have haff : LipschitzWith ‖u‖₊ (fun τ : ℝ => x + v + τ • u) := by
      refine LipschitzWith.of_dist_le_mul fun τ τ' => ?_
      rw [dist_eq_norm, dist_eq_norm, show x + v + τ • u - (x + v + τ' • u) = (τ - τ') • u by
        rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, mul_comm]
      rfl
    have hgLip : LipschitzOnWith (C * ‖u‖₊) g (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hC.comp haff.lipschitzOnWith fun τ hτ => hWK (hmemW τ hτ)
    have hFTC := hgLip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    have hbound : ∀ᵐ τ : ℝ, τ ∈ Ioc (0 : ℝ) 1 → ‖deriv g τ‖ ≤ L * ‖u‖ := by
      filter_upwards [hgood] with τ hτN hτ
      have hzW := hmemW τ (Ioc_subset_Icc_self hτ)
      have hzG : x + v + τ • u ∈ G := by
        by_contra hc; exact hτN (hGN hc)
      obtain ⟨hdiff, hnorm⟩ := hzG hzW
      have hda : HasDerivAt (fun τ : ℝ => x + v + τ • u) u τ := by
        simpa using ((hasDerivAt_id τ).smul_const u).const_add (x + v)
      have hdg : HasDerivAt g (fderiv ℝ V (x + v + τ • u) u) τ :=
        hdiff.hasFDerivAt.comp_hasDerivAt τ hda
      rw [hdg.deriv]
      calc ‖fderiv ℝ V (x + v + τ • u) u‖ ≤ ‖fderiv ℝ V (x + v + τ • u)‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    have hI := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
      (intervalIntegrable_const (c := L * ‖u‖))
    rw [hFTC, intervalIntegral.integral_const, sub_zero, one_smul] at hI
    have e1 : g 1 = V (y + v) := by
      simp only [hg, one_smul, hu]; congr 1; abel
    have e0 : g 0 = V (x + v) := by simp [hg]
    rw [e1, e0, Real.norm_eq_abs] at hI
    exact hI
  -- let the shift tend to zero
  by_contra hlt
  push Not at hlt
  have hcont : Continuous (fun v : E d => |V (y + v) - V (x + v)|) := by
    have := hV.continuous; fun_prop
  have hopen : IsOpen {v : E d | L * ‖u‖ < |V (y + v) - V (x + v)|} :=
    isOpen_lt continuous_const hcont
  have h0 : (0 : E d) ∈ {v : E d | L * ‖u‖ < |V (y + v) - V (x + v)|} := by
    simpa using hlt
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hpos : volume (ball (0 : E d) (min ε δ)) ≠ 0 :=
    (measure_ball_pos volume _ (lt_min hε hδ)).ne'
  obtain ⟨v, hvb, hvgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hslice)
  have hvn : ‖v‖ < min ε δ := mem_ball_zero_iff.1 hvb
  have h1 := hline v (lt_of_lt_of_le hvn (min_le_right _ _)) hvgood
  have h2 : L * ‖u‖ < |V (y + v) - V (x + v)| :=
    hεsub (mem_ball_zero_iff.2 (lt_of_lt_of_le hvn (min_le_left _ _)))
  linarith

/-- **Oscillation lemma.** For a convex `S ⊆ ℝ^d` with nonempty interior and `V` locally
Lipschitz with `‖∇V‖ ≤ L` almost everywhere on `S`, `|V x − V y| ≤ L‖x − y‖` on `S`. -/
theorem abs_sub_le_of_ae_norm_fderiv_le {S : Set (E d)} (hS : Convex ℝ S)
    (hint : (interior S).Nonempty) {V : (E d) → ℝ} (hV : LocallyLipschitz V) {L : ℝ}
    (hL : ∀ᵐ z, z ∈ S → ‖fderiv ℝ V z‖ ≤ L) {x y : E d} (hx : x ∈ S) (hy : y ∈ S) :
    |V x - V y| ≤ L * ‖x - y‖ := by
  obtain ⟨p, hp⟩ := hint
  set xe : ℝ → E d := fun e => x + e • (p - x) with hxe
  set ye : ℝ → E d := fun e => y + e • (p - y) with hye
  have hcV := hV.continuous
  have hF : Continuous (fun e : ℝ => |V (xe e) - V (ye e)|) := by
    simp only [hxe, hye]; fun_prop
  have hG : Continuous (fun e : ℝ => L * ‖xe e - ye e‖) := by
    simp only [hxe, hye]; fun_prop
  have hle : ∀ᶠ e in 𝓝[>] (0 : ℝ), |V (xe e) - V (ye e)| ≤ L * ‖xe e - ye e‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
    have hxi := hS.add_smul_sub_mem_interior hx hp ⟨he.1, he.2.le⟩
    have hyi := hS.add_smul_sub_mem_interior hy hp ⟨he.1, he.2.le⟩
    exact abs_sub_le_of_mem_interior hS hV hL hyi hxi
  have h := le_of_tendsto_of_tendsto (hF.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (hG.tendsto 0 |>.mono_left nhdsWithin_le_nhds) hle
  simpa [hxe, hye] using h

/-- **Oscillation bound**: `osc_S V ≤ L · diam S` for bounded convex `S` with nonempty interior. -/
theorem osc_le_mul_diam {S : Set (E d)} (hS : Convex ℝ S) (hint : (interior S).Nonempty)
    (hSb : Bornology.IsBounded S) {V : (E d) → ℝ} (hV : LocallyLipschitz V) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ᵐ z, z ∈ S → ‖fderiv ℝ V z‖ ≤ L) {x y : E d} (hx : x ∈ S)
    (hy : y ∈ S) :
    |V x - V y| ≤ L * Metric.diam S := by
  calc |V x - V y| ≤ L * ‖x - y‖ := abs_sub_le_of_ae_norm_fderiv_le hS hint hV hL hx hy
    _ ≤ L * Metric.diam S := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hSb hx hy) hL0

end RieszPoincare.EuclidKernelPSD
