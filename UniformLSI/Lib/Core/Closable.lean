module

public import Mathlib
public import UniformLSI.Frozen.SmoothGraph
public import UniformLSI.Frozen.GradientGraphClosure
public import UniformLSI.Lib.Core.IBP

/-!
# Closability of the smooth gradient graph for `P = ρ m^{⊗N}`

If `ρ` is measurable, bounded below on compact subsets of the collision-free set, the collision
set is `m^{⊗N}`-null and `P = ρ m^{⊗N}` is finite, then the closure of the smooth gradient graph
is the graph of a (single-valued) operator: `(f, v), (f, w) ∈ closure → v = w`.

The proof pairs the graph against `Ψ₁ = (g∘rep/ρ) e_c` and `Ψ₀ = (∂_c g∘rep/ρ)` for every cover
test `g`; the pairing identity is preserved under closure, and the fundamental lemma of the
calculus of variations on the open set `goodSet` yields `(v - w)_c ∘ π = 0` a.e. there.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.Core

open UniformLSI UniformLSI.Lib.Calculus

variable {d N : ℕ}

/-- Pointwise bound for `G ∘ rep / ρ` from the lower bound of `ρ` on `π(tsupport g)`. -/
theorem ae_norm_div_le {ρ : Config d N → ℝ} {g G : Cover d N → ℝ}
    (hG : Function.support G ⊆ tsupport g) {cK : ℝ} (hcK : 0 < cK)
    (hρ : ∀ᵐ X ∂configHaar d N, X ∈ coverProj '' tsupport g → cK ≤ ρ X) {C : ℝ}
    (hC : ∀ y, ‖G y‖ ≤ C) :
    ∀ᵐ X ∂configHaar d N, ‖G (coverRep X) / ρ X‖ ≤ C / cK := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  filter_upwards [hρ] with X hX
  by_cases hGX : G (coverRep X) = 0
  · simp only [hGX, zero_div, norm_zero]
    exact div_nonneg hC0 hcK.le
  · have hmem : X ∈ coverProj '' tsupport g :=
      ⟨coverRep X, hG (Function.mem_support.mpr hGX), coverProj_coverRep X⟩
    have hpos : 0 < ρ X := hcK.trans_le (hX hmem)
    rw [norm_div, Real.norm_of_nonneg hpos.le]
    exact div_le_div₀ hC0 (hC _) hcK (hX hmem)

/-- `G ∘ rep / ρ ∈ L^∞ ⊆ L²(P)`. -/
theorem memLp_comp_div {ρ : Config d N → ℝ} (hρm : Measurable ρ) {g G : Cover d N → ℝ}
    (hGc : Continuous G) (hGs : HasCompactSupport G) (hG : Function.support G ⊆ tsupport g)
    {cK : ℝ} (hcK : 0 < cK)
    (hρ : ∀ᵐ X ∂configHaar d N, X ∈ coverProj '' tsupport g → cK ≤ ρ X)
    (P : Measure (Config d N)) [IsFiniteMeasure P]
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X)) :
    MemLp (fun X => G (coverRep X) / ρ X) 2 P := by
  obtain ⟨C, hC⟩ := hGc.bounded_above_of_compact_support hGs
  refine MemLp.of_bound ((hGc.measurable.comp measurable_coverRep).div hρm).aestronglyMeasurable
    (C / cK) ?_
  rw [hP]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_norm_div_le hG hcK hρ hC)

/-- The vector-valued version `(G ∘ rep / ρ) e_c ∈ L²(P; ℝ^{Nd})`. -/
theorem memLp_comp_div_smul {ρ : Config d N → ℝ} (hρm : Measurable ρ) {g G : Cover d N → ℝ}
    (hGc : Continuous G) (hGs : HasCompactSupport G) (hG : Function.support G ⊆ tsupport g)
    {cK : ℝ} (hcK : 0 < cK)
    (hρ : ∀ᵐ X ∂configHaar d N, X ∈ coverProj '' tsupport g → cK ≤ ρ X)
    (P : Measure (Config d N)) [IsFiniteMeasure P]
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X)) (c : Fin N × Fin d) :
    MemLp (fun X => (G (coverRep X) / ρ X) • EuclideanSpace.single c (1 : ℝ)) 2 P := by
  obtain ⟨C, hC⟩ := hGc.bounded_above_of_compact_support hGs
  refine MemLp.of_bound ((((hGc.measurable.comp measurable_coverRep).div hρm).smul_const
    (EuclideanSpace.single c (1 : ℝ))).aestronglyMeasurable) (C / cK) ?_
  rw [hP]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_norm_div_le hG hcK hρ hC] with X hX
  rw [norm_smul]
  simpa using hX

/-- **The pairing identity survives closure.** -/
theorem inner_eq_of_mem_closure {ρ : Config d N → ℝ} (hρm : Measurable ρ)
    {g : Cover d N → ℝ} (hg : IsCoverTest g) {cK : ℝ} (hcK : 0 < cK)
    (hρ : ∀ᵐ X ∂configHaar d N, X ∈ coverProj '' tsupport g → cK ≤ ρ X)
    (c : Fin N × Fin d) (P : Measure (Config d N))
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X))
    (hΨ₁ : MemLp (fun X => (g (coverRep X) / ρ X) • EuclideanSpace.single c (1 : ℝ)) 2 P)
    (hΨ₀ : MemLp (fun X => pdir g c (coverRep X) / ρ X) 2 P) :
    ∀ p ∈ gradientGraphClosure P, inner ℝ (hΨ₁.toLp _) p.2 = -inner ℝ (hΨ₀.toLp _) p.1 := by
  intro p hp
  have hcl : IsClosed {p : Lp ℝ 2 P × Lp (Cover d N) 2 P |
      inner ℝ (hΨ₁.toLp _) p.2 = -inner ℝ (hΨ₀.toLp _) p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst).neg
  refine closure_minimal ?_ hcl hp
  rintro _ ⟨h, hs, hf, hgr, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [L2.inner_def, L2.inner_def]
  have e1 : ∫ X, inner ℝ ((hΨ₁.toLp _) X) ((hgr.toLp _) X) ∂P =
      ∫ X, (g (coverRep X) / ρ X) * (labeledGradient h hs X) c ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ₁.coeFn_toLp, hgr.coeFn_toLp] with X h1 h2
    rw [h1, h2, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have e0 : ∫ X, inner ℝ ((hΨ₀.toLp _) X) ((hf.toLp _) X) ∂P =
      ∫ X, (pdir g c (coverRep X) / ρ X) * h X ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ₀.coeFn_toLp, hf.coeFn_toLp] with X h1 h2
    rw [h1, h2, Real.inner_apply]
  rw [e1, e0]
  subst hP
  exact pairing_identity hρm hg hcK hρ c h hs

/-- Coordinates of an `L²` field, as a measurable real function. -/
theorem measurable_Lp_apply {P : Measure (Config d N)} (u : Lp (Cover d N) 2 P)
    (c : Fin N × Fin d) : Measurable fun X => (u X) c :=
  (PiLp.continuous_apply 2 _ c).measurable.comp (Lp.stronglyMeasurable u).measurable

/-- From `⟪Ψ₁, u⟫ = 0` to the vanishing of the cover pairing `∫ g · (u_c ∘ π) = 0`. -/
theorem integral_cover_eq_zero {ρ : Config d N → ℝ} (hρm : Measurable ρ)
    {g : Cover d N → ℝ} (hg : IsCoverTest g) {cK : ℝ} (hcK : 0 < cK)
    (hρ : ∀ᵐ X ∂configHaar d N, X ∈ coverProj '' tsupport g → cK ≤ ρ X)
    (c : Fin N × Fin d) (P : Measure (Config d N))
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X))
    (hΨ₁ : MemLp (fun X => (g (coverRep X) / ρ X) • EuclideanSpace.single c (1 : ℝ)) 2 P)
    (u : Lp (Cover d N) 2 P) (hu : inner ℝ (hΨ₁.toLp _) u = 0) :
    ∫ y, g y • (u (coverProj y)) c = 0 := by
  have hF := measurable_Lp_apply u c
  rw [L2.inner_def] at hu
  have e1 : ∫ X, inner ℝ ((hΨ₁.toLp _) X) (u X) ∂P =
      ∫ X, (g (coverRep X) / ρ X) * (u X) c ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ₁.coeFn_toLp] with X h1
    rw [h1, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  rw [e1] at hu
  subst hP
  rw [integral_withDensity_ofReal hρm] at hu
  have e2 : ∫ X, max (ρ X) 0 * ((g (coverRep X) / ρ X) * (u X) c) ∂configHaar d N =
      ∫ X, (u X) c * g (coverRep X) ∂configHaar d N := by
    refine integral_congr_ae ?_
    filter_upwards [max_mul_div_ae (subset_tsupport g) hcK hρ] with X hX
    rw [← mul_assoc, hX, mul_comm]
  rw [e2, integral_mul_comp_coverRep
    (hF.mul (hg.continuous.measurable.comp measurable_coverRep)).aestronglyMeasurable
    hg.support_subset] at hu
  simpa only [smul_eq_mul, mul_comm] using hu

/-- **Local integrability on `goodSet`** of the lifted coordinates of an `L²(P)` field. -/
theorem locallyIntegrableOn_goodSet {ρ : Config d N → ℝ} (hρm : Measurable ρ)
    (hρ : LocLowerBound ρ) (P : Measure (Config d N)) [IsFiniteMeasure P]
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X))
    (u : Lp (Cover d N) 2 P) (c : Fin N × Fin d) :
    LocallyIntegrableOn (fun y => (u (coverProj y)) c) (goodSet d N) volume := by
  have hF := measurable_Lp_apply u c
  rw [locallyIntegrableOn_iff isOpen_goodSet.isLocallyClosed]
  intro K hKU hK
  set s : Set (Config d N) := coverProj '' K with hs_def
  have hsc : IsCompact s := hK.image continuous_coverProj
  have hsm : MeasurableSet s := hsc.isClosed.measurableSet
  have hsub : s ⊆ (collisionSet d N)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hKU hy).2
  obtain ⟨cK, hcK, hρK⟩ := hρ s hsc hsub
  -- `u_c ∈ L¹(P)`
  have hu1 : Integrable (fun X => (u X) c) P := by
    refine ((Lp.memLp u).integrable one_le_two).mono hF.aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    exact PiLp.norm_apply_le (u X) c
  have hm : Measurable fun X => ENNReal.ofReal (ρ X) := ENNReal.measurable_ofReal.comp hρm
  subst hP
  rw [integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hu1
  simp only [ENNReal.toReal_ofReal', smul_eq_mul] at hu1
  -- `u_c ∈ L¹(m^{⊗N}|_s)`
  have hbd : ∀ᵐ X ∂(configHaar d N).restrict s, ‖(max (ρ X) 0)⁻¹‖ ≤ cK⁻¹ := by
    rw [ae_restrict_iff' hsm]
    filter_upwards [hρK] with X hX hXs
    have hle : cK ≤ max (ρ X) 0 := (hX hXs).trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (le_max_right _ _))]
    exact inv_anti₀ hcK hle
  have h2 : IntegrableOn (fun X => (max (ρ X) 0)⁻¹ * (max (ρ X) 0 * (u X) c)) s
      (configHaar d N) :=
    hu1.integrableOn.bdd_mul ((hρm.max measurable_const).inv.aestronglyMeasurable) hbd
  have h3 : IntegrableOn (fun X => (u X) c) s (configHaar d N) := by
    refine h2.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hsm]
    filter_upwards [hρK] with X hX hXs
    have hpos : 0 < max (ρ X) 0 := hcK.trans_le ((hX hXs).trans (le_max_left _ _))
    exact inv_mul_cancel_left₀ hpos.ne' _
  -- lift through the measure-preserving covering map
  have hmp := (measurePreserving_coverProj (d := d) (N := N)).restrict_preimage hsm
  have h4 := (hmp.integrable_comp hF.aestronglyMeasurable).2 h3
  rw [Measure.restrict_restrict (hsm.preimage measurePreserving_coverProj.measurable)] at h4
  refine IntegrableOn.mono_set h4 fun y hy => ⟨⟨y, hy, rfl⟩, ?_⟩
  exact cubeIoo_subset_cubeIoc ((hKU hy).1)

/-- Coordinate hyperplanes are null in the cover. -/
theorem volume_coord_eq (c : Fin N × Fin d) (a : ℝ) :
    (volume : Measure (Cover d N)) {y | y c = a} = 0 := by
  have h := (PiLp.volume_preserving_ofLp (Fin N × Fin d)).measure_preimage
    (s := {f : Fin N × Fin d → ℝ | f c = a})
    (measurableSet_eq_fun (measurable_pi_apply c) measurable_const).nullMeasurableSet
  rw [volume_pi, Measure.pi_hyperplane] at h
  exact h

/-- The boundary `(0,1]^{Nd} \ (0,1)^{Nd}` is null. -/
theorem volume_cube_boundary :
    (volume : Measure (Cover d N)) (cubeIoc d N \ cubeIoo d N) = 0 := by
  refine measure_mono_null (t := ⋃ c : Fin N × Fin d, {y : Cover d N | y c = 1}) ?_
    (measure_iUnion_null fun c => volume_coord_eq c 1)
  rintro y ⟨hy1, hy2⟩
  simp only [cubeIoo, Set.mem_ofPred_eq, not_forall] at hy2
  obtain ⟨c, hc⟩ := hy2
  have hyc := hy1 c
  refine Set.mem_iUnion.2 ⟨c, ?_⟩
  simp only [Set.mem_ofPred_eq]
  simp only [Set.mem_Ioc] at hyc
  simp only [Set.mem_Ioo, not_and, not_lt] at hc
  exact le_antisymm hyc.2 (hc hyc.1)

/-- **Closability** of the smooth gradient graph for a density bounded below locally off
collisions. -/
theorem closable_of_density {ρ : Config d N → ℝ} (hρm : Measurable ρ) (hρ : LocLowerBound ρ)
    (hnull : configHaar d N (collisionSet d N) = 0) (P : Measure (Config d N))
    [IsFiniteMeasure P]
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X)) :
    ∀ (f : Lp ℝ 2 P) (v w : Lp (Cover d N) 2 P),
      (f, v) ∈ gradientGraphClosure P → (f, w) ∈ gradientGraphClosure P → v = w := by
  intro f v w hv hw
  rw [← sub_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  set u := v - w with hu_def
  -- coordinatewise vanishing
  have key : ∀ c : Fin N × Fin d, ∀ᵐ X ∂P, (u X) c = 0 := by
    intro c
    have hF := measurable_Lp_apply u c
    have hcover : ∀ᵐ y ∂(volume : Measure (Cover d N)), y ∈ goodSet d N →
        (u (coverProj y)) c = 0 := by
      refine isOpen_goodSet.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (locallyIntegrableOn_goodSet hρm hρ P hP u c) fun g h1 h2 h3 => ?_
      have hg : IsCoverTest g := ⟨h1, h2, h3⟩
      obtain ⟨cK, hcK, hρK⟩ := hρ _ hg.image_compact hg.image_subset
      have hΨ₁ := memLp_comp_div_smul hρm hg.continuous hg.compact (subset_tsupport g) hcK hρK P hP c
      have hΨ₀ := memLp_comp_div hρm (hg.continuous_pdir c) (HasCompactSupport.fderiv_apply ℝ hg.compact (EuclideanSpace.single c 1))
        (subset_tsupport _ |>.trans (tsupport_pdir_subset g c)) hcK hρK P hP
      have hv' := inner_eq_of_mem_closure hρm hg hcK hρK c P hP hΨ₁ hΨ₀ _ hv
      have hw' := inner_eq_of_mem_closure hρm hg hcK hρK c P hP hΨ₁ hΨ₀ _ hw
      refine integral_cover_eq_zero hρm hg hcK hρK c P hP hΨ₁ u ?_
      rw [hu_def, inner_sub_right]
      simp only at hv' hw'
      rw [hv', hw', sub_self]
    have hHaar : ∀ᵐ X ∂configHaar d N, (u X) c = 0 := by
      rw [ae_configHaar_iff (measurableSet_eq_fun hF measurable_const)]
      have hb : ∀ᵐ y ∂(volume : Measure (Cover d N)).restrict (cubeIoc d N), y ∈ cubeIoo d N := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_cubeIoc]
        refine measure_mono_null ?_ volume_cube_boundary
        rintro y ⟨hy1, hy2⟩
        exact ⟨hy2, hy1⟩
      have hc : ∀ᵐ y ∂(volume : Measure (Cover d N)).restrict (cubeIoc d N),
          coverProj y ∉ collisionSet d N := by
        rw [← ae_configHaar_iff (p := fun X => X ∉ collisionSet d N)
          isClosed_collisionSet.measurableSet.compl, ae_iff]
        simpa using hnull
      filter_upwards [ae_restrict_of_ae hcover, hb, hc] with y h1 h2 h3
      exact h1 ⟨h2, h3⟩
    have hac : P ≪ configHaar d N := hP ▸ withDensity_absolutelyContinuous _ _
    exact hac.ae_le hHaar
  filter_upwards [ae_all_iff.2 key] with X hX
  rw [Pi.zero_apply]
  ext c
  simpa using hX c

end UniformLSI.Lib.Core
