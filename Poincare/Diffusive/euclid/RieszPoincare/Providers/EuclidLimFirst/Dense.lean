import RieszPoincare.Providers.EuclidLimFirst.Identify
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A countable `C¹`-dense family of test fields (source L2791–L2793)

"A countable dense family of vector fields in `C¹` on each compact set yields the identity for
every such `v` on one full-measure set."  `exists_countable_dense_fields`: there is a countable
family `𝒱` of compactly supported smooth fields such that every compactly supported smooth `v`
is a uniform `C¹` limit of members of `𝒱`, all supported in one fixed ball.  Proof: the maps
`v ↦ (v, Dv)` land in `C(ℝ^d, ℝ^d × L(ℝ^d,ℝ^d))`, which is second countable in the compact-open
topology; compact-open convergence is uniform on the fixed ball, and all maps vanish outside it.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore

variable {d : ℕ}


/-- Smooth fields supported in the closed ball of radius `R`. -/
def fieldSet (R : ℕ) : Set ((OneParticle d) → (OneParticle d)) :=
  {v | ContDiff ℝ ∞ v ∧ tsupport v ⊆ closedBall (0 : (OneParticle d)) R}

/-- `v ↦ (v, Dv)` as a continuous map. -/
noncomputable def jet {v : (OneParticle d) → (OneParticle d)} (hv : ContDiff ℝ ∞ v) : C((OneParticle d), (OneParticle d × (OneParticle d →L[ℝ] OneParticle d))) :=
  ⟨fun x => (v x, fderiv ℝ v x), hv.continuous.prodMk (hv.continuous_fderiv (by simp))⟩

/-- The image of `fieldSet R` in `C((OneParticle d), (OneParticle d × (OneParticle d →L[ℝ] OneParticle d)))`. -/
def jetSet (R : ℕ) : Set C((OneParticle d), (OneParticle d × (OneParticle d →L[ℝ] OneParticle d))) :=
  {g | ∃ v, ∃ hv : v ∈ fieldSet (d := d) R, g = jet hv.1}

lemma fderiv_eq_zero_of_notMem {v : (OneParticle d) → (OneParticle d)} {x : (OneParticle d)} (hx : x ∉ tsupport v) : fderiv ℝ v x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)

theorem exists_countable_dense_fields :
    ∃ 𝒱 : Set ((OneParticle d) → (OneParticle d)), 𝒱.Countable ∧ (∀ u ∈ 𝒱, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
      ∀ (R : ℕ) (v : (OneParticle d) → (OneParticle d)), ContDiff ℝ ∞ v → tsupport v ⊆ closedBall (0 : (OneParticle d)) R →
        ∃ u : ℕ → (OneParticle d) → (OneParticle d), (∀ m, u m ∈ 𝒱) ∧
          (∀ m, tsupport (u m) ⊆ closedBall (0 : (OneParticle d)) R) ∧
          ∀ ε > 0, ∀ᶠ m in atTop, ∀ x, ‖u m x - v x‖ ≤ ε ∧
            ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε := by
  -- countable dense subsets of each `jetSet R`
  have hD : ∀ R : ℕ, ∃ D : Set (jetSet (d := d) R), D.Countable ∧ Dense D := fun R =>
    TopologicalSpace.exists_countable_dense _
  choose D hDc hDd using hD
  -- a field for every element of `jetSet R`
  have hpick : ∀ R : ℕ, ∀ g : jetSet (d := d) R, ∃ v, ∃ hv : v ∈ fieldSet (d := d) R,
      (g : C((OneParticle d), (OneParticle d × (OneParticle d →L[ℝ] OneParticle d)))) = jet hv.1 := fun R g => g.2
  choose pick hpickS hpickE using hpick
  set 𝒱 : Set ((OneParticle d) → (OneParticle d)) := ⋃ R : ℕ, (fun g => pick R g) '' D R
  refine ⟨𝒱, Set.countable_iUnion fun R => (hDc R).image _, ?_, ?_⟩
  · intro u hu
    simp only [𝒱, mem_iUnion, mem_image] at hu
    obtain ⟨R, g, -, rfl⟩ := hu
    obtain ⟨h1, h2⟩ := hpickS R g
    exact ⟨h1, (isCompact_closedBall (0 : (OneParticle d)) R).of_isClosed_subset (isClosed_tsupport _) h2⟩
  · intro R v hv hvR
    have hvS : v ∈ fieldSet (d := d) R := ⟨hv, hvR⟩
    set g0 : jetSet (d := d) R := ⟨jet hv, v, hvS, rfl⟩
    obtain ⟨a, haD, ha⟩ := mem_closure_iff_seq_limit.1 ((hDd R).closure_eq.symm ▸ mem_univ g0)
    refine ⟨fun m => pick R (a m), fun m => ?_, fun m => (hpickS R (a m)).2, ?_⟩
    · exact mem_iUnion.2 ⟨R, mem_image_of_mem _ (haD m)⟩
    intro ε hε
    have ht : Tendsto (fun m => ((a m : jetSet (d := d) R) : C((OneParticle d), (OneParticle d × (OneParticle d →L[ℝ] OneParticle d))))) atTop (𝓝 (jet hv)) :=
      (continuous_subtype_val.tendsto _).comp ha
    have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 ht)
      (closedBall 0 R) (isCompact_closedBall 0 R)
    rw [Metric.tendstoUniformlyOn_iff] at hU
    filter_upwards [hU ε hε] with m hm x
    have hjm : ((a m : jetSet (d := d) R) : C((OneParticle d), (OneParticle d × (OneParticle d →L[ℝ] OneParticle d)))) = jet (hpickS R (a m)).1 := hpickE R (a m)
    by_cases hx : x ∈ closedBall (0 : (OneParticle d)) R
    · have h := hm x hx
      rw [hjm] at h
      simp only [jet, ContinuousMap.coe_mk, Prod.dist_eq, dist_eq_norm] at h
      exact ⟨by rw [norm_sub_rev]; exact (le_max_left _ _).trans h.le,
        by rw [norm_sub_rev]; exact (le_max_right _ _).trans h.le⟩
    · have h1 : x ∉ tsupport v := fun h => hx (hvS.2 h)
      have h2 : x ∉ tsupport (pick R (a m)) := fun h => hx ((hpickS R (a m)).2 h)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
        fderiv_eq_zero_of_notMem h1, fderiv_eq_zero_of_notMem h2]
      simp [hε.le]

end RieszPoincare.EuclidLimFirst
