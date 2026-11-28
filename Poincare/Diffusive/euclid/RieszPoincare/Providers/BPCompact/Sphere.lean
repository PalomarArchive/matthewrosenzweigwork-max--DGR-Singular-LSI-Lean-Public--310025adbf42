import RieszPoincare.Providers.BPFixed.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

set_option autoImplicit false

/-!
# The compactified profile space (E-52)

For `#tagged-profile-compactness` (L3765–L3774) we compactify `ℝ^d` by one point, realised as the
unit sphere `Sph d ⊆ ℝ^{d+1}` through `onePointEquivSphereOfFinrankEq`, with the open embedding
`sphEmb d : ℝ^d → Sph d`.

* `PMB d` is `ProbabilityMeasure (Sph d)` with its weak topology and its **Borel** σ-algebra
  (a type synonym, since Mathlib's instance on `ProbabilityMeasure` is the Giry one);
* `sphPull P = comap sphEmb P` is the restriction of `P` to `ℝ^d` (the escaped mass is lost);
  it is measurable into `Measure (OneParticle d)` with the Giry σ-algebra (`measurable_sphPull`,
  via portmanteau-type thickened indicators on closed sets and a π–λ argument);
* the pairing `P ↦ tagPairing (sphPull P) φ` is weakly continuous for `φ ∈ C_c`, `φ ≥ 0`
  (`continuous_tagPairing_sphPull`, extension of `φ` by zero at the point at infinity).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace RieszPoincare.Providers.BPCompact

open RieszPoincare.Providers.BPFixed

/-- The unit sphere of `ℝ^{d+1}`, the one-point compactification of `ℝ^d`. -/
abbrev Sph (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

variable {d : ℕ}

instance : CompactSpace (Sph d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

theorem finrank_add_one_eq (d : ℕ) :
    Module.finrank ℝ (OneParticle d) + 1 = Fintype.card (Fin (d + 1)) := by
  simp

/-- The embedding `ℝ^d → Sph d` (inverse stereographic projection, up to a linear iso). -/
def sphEmb (d : ℕ) : OneParticle d → Sph d := fun x =>
  onePointEquivSphereOfFinrankEq (finrank_add_one_eq d) (x : OnePoint (OneParticle d))

theorem isOpenEmbedding_sphEmb (d : ℕ) : IsOpenEmbedding (sphEmb d) :=
  (onePointEquivSphereOfFinrankEq (finrank_add_one_eq d)).isOpenEmbedding.comp
    OnePoint.isOpenEmbedding_coe

theorem measurableEmbedding_sphEmb (d : ℕ) : MeasurableEmbedding (sphEmb d) :=
  (isOpenEmbedding_sphEmb d).measurableEmbedding

/-- `ProbabilityMeasure (Sph d)` with the weak topology and its Borel σ-algebra. -/
def PMB (d : ℕ) : Type := ProbabilityMeasure (Sph d)

instance : TopologicalSpace (PMB d) :=
  inferInstanceAs (TopologicalSpace (ProbabilityMeasure (Sph d)))

instance : CompactSpace (PMB d) := inferInstanceAs (CompactSpace (ProbabilityMeasure (Sph d)))

instance : TopologicalSpace.MetrizableSpace (PMB d) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (ProbabilityMeasure (Sph d)))

instance : TopologicalSpace.SeparableSpace (PMB d) := by
  let := TopologicalSpace.metrizableSpaceMetric (PMB d)
  infer_instance

instance : MeasurableSpace (PMB d) := borel (PMB d)

instance : BorelSpace (PMB d) := ⟨rfl⟩

/-- A point of `PMB d` as a probability measure. -/
abbrev PMB.toPM (P : PMB d) : ProbabilityMeasure (Sph d) := P

/-- The underlying measure of a point of `PMB d`. -/
abbrev PMB.toMeasure (P : PMB d) : Measure (Sph d) := (P.toPM : Measure (Sph d))

instance (P : PMB d) : IsProbabilityMeasure P.toMeasure :=
  P.toPM.prop

/-- Restriction of a measure on the sphere to `ℝ^d`. -/
def sphPull (P : PMB d) : Measure (OneParticle d) := P.toMeasure.comap (sphEmb d)

theorem sphPull_apply (P : PMB d) (A : Set (OneParticle d)) :
    sphPull P A = P.toMeasure (sphEmb d '' A) :=
  (measurableEmbedding_sphEmb d).comap_apply _ _

theorem sphPull_univ_le (P : PMB d) : sphPull P univ ≤ 1 := by
  rw [sphPull_apply]; exact prob_le_one

/-- On closed sets, `P ↦ P F` is Borel on `PMB d` (decreasing limit of continuous maps). -/
theorem measurable_apply_of_isClosed {F : Set (Sph d)} (hF : IsClosed F) :
    Measurable fun P : PMB d => P.toMeasure F := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine measurable_of_tendsto_metrizable (f := fun n (P : PMB d) =>
    ∫⁻ ω, (thickenedIndicator (hδ n) F ω : ℝ≥0∞) ∂P.toMeasure) (fun n => ?_) ?_
  · have hc : Continuous fun P : PMB d =>
        ∫⁻ ω, (thickenedIndicator (hδ n) F ω : ℝ≥0∞) ∂P.toMeasure :=
      ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
        (X := Sph d) (thickenedIndicator (hδ n) F)
    exact hc.measurable
  · exact tendsto_pi_nhds.2 fun P =>
      tendsto_lintegral_thickenedIndicator_of_isClosed P.toMeasure hF hδ
        tendsto_one_div_add_atTop_nhds_zero_nat

/-- On Borel sets, `P ↦ P B` is Borel on `PMB d` (π–λ from the closed sets). -/
theorem measurable_apply {B : Set (Sph d)} (hB : MeasurableSet B) :
    Measurable fun P : PMB d => P.toMeasure B := by
  have h_eq : (inferInstance : MeasurableSpace (Sph d)) = MeasurableSpace.generateFrom
      {s | IsClosed s} := BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  induction B, hB using MeasurableSpace.induction_on_inter h_eq isPiSystem_isClosed with
  | empty => simp
  | basic t ht => exact measurable_apply_of_isClosed ht
  | compl t htm ih =>
    have : (fun P : PMB d => P.toMeasure tᶜ) = fun P => 1 - P.toMeasure t := by
      funext P; exact prob_compl_eq_one_sub htm
    rw [this]; exact ih.const_sub 1
  | iUnion f hdisj hfm ih =>
    have : (fun P : PMB d => P.toMeasure (⋃ i, f i)) = fun P => ∑' i, P.toMeasure (f i) := by
      funext P; exact measure_iUnion hdisj hfm
    rw [this]; exact Measurable.tsum ih

/-- The restriction map `PMB d → Measure ℝ^d` is measurable for the Giry σ-algebra. -/
theorem measurable_sphPull : Measurable (sphPull : PMB d → Measure (OneParticle d)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [sphPull_apply]
  exact measurable_apply ((measurableEmbedding_sphEmb d).measurableSet_image' hA)

/-- Extension by zero of a compactly supported continuous function through `sphEmb`. -/
theorem continuous_extend_sphEmb {φ : OneParticle d → ℝ} (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) : Continuous (Function.extend (sphEmb d) φ 0) := by
  have hemb := isOpenEmbedding_sphEmb d
  refine continuous_of_tsupport fun ω hω => ?_
  obtain ⟨x, -, rfl⟩ := hφs.tsupport_extend_zero_subset hemb.continuous hω
  rw [← hemb.continuousAt_iff, Function.extend_comp hemb.injective]
  exact hφc.continuousAt

theorem tagPairing_sphPull {φ : OneParticle d → ℝ} (hφ : CcNonneg φ) (P : PMB d) :
    tagPairing (sphPull P) φ = ∫ ω, Function.extend (sphEmb d) φ 0 ω ∂P.toMeasure := by
  obtain ⟨hφc, hφs, hφ0⟩ := hφ
  have hemb := measurableEmbedding_sphEmb d
  set ψ := Function.extend (sphEmb d) φ 0 with hψ
  have hψc : Continuous ψ := continuous_extend_sphEmb hφc hφs
  have hψ0 : ∀ ω, 0 ≤ ψ ω := fun ω => by
    rw [hψ]
    by_cases h : ∃ x, sphEmb d x = ω
    · obtain ⟨x, rfl⟩ := h; rw [hemb.injective.extend_apply]; exact hφ0 x
    · rw [Function.extend_apply' _ _ _ h]; rfl
  have hcomp : ψ ∘ sphEmb d = φ := Function.extend_comp hemb.injective _ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hψ0)
    hψc.measurable.aestronglyMeasurable, tagPairing]
  congr 1
  calc ∫⁻ x, ENNReal.ofReal (φ x) ∂sphPull P
      = ∫⁻ x, ENNReal.ofReal (ψ (sphEmb d x)) ∂sphPull P := by
        rw [← hcomp]; rfl
    _ = ∫⁻ ω, ENNReal.ofReal (ψ ω) ∂(sphPull P).map (sphEmb d) :=
        (hemb.lintegral_map (fun ω => ENNReal.ofReal (ψ ω))).symm
    _ = ∫⁻ ω in range (sphEmb d), ENNReal.ofReal (ψ ω) ∂P.toMeasure := by
        rw [sphPull, hemb.map_comap]
    _ = ∫⁻ ω, ENNReal.ofReal (ψ ω) ∂P.toMeasure := by
        refine setLIntegral_eq_of_support_subset fun ω hω => ?_
        by_contra h
        apply hω
        simp only [hψ, Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => h ⟨x, hx⟩), Pi.zero_apply,
          ENNReal.ofReal_zero]

/-- The pairing with a nonnegative `C_c` test is weakly continuous on `PMB d`. -/
theorem continuous_tagPairing_sphPull {φ : OneParticle d → ℝ} (hφ : CcNonneg φ) :
    Continuous fun P : PMB d => tagPairing (sphPull P) φ := by
  simp_rw [tagPairing_sphPull hφ]
  have h := ProbabilityMeasure.continuous_integral_continuousMap (X := Sph d)
    (⟨_, continuous_extend_sphEmb hφ.1 hφ.2.1⟩ : C(Sph d, ℝ))
  exact h

end RieszPoincare.Providers.BPCompact

end
