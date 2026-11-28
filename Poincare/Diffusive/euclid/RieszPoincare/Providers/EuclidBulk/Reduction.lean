import RieszPoincare.Providers.EuclidBulk.AdmissibilityMain
import RieszPoincare.Providers.EuclidBulk.Closure
import RieszPoincare.Providers.Norm.Normalization

/-!
# Reduction of `pr:euclidean-bulk` to its centered `C_c^∞` core

`EuclideanCenteredCore` is the second assertion of `pr:euclidean-bulk` (L2260–L2261) restricted
to `C_c^∞` tests: for sufficiently large fixed `K, M` (either may be increased) there is `C_{K,M}`
with `∫_{G_N} |f - E_P[f|G_N]|² dP ≤ C_{K,M} ℰ_P(f)` for all `N ≥ 2`, `β ∈ [0,B]`, `q` in the
family and `f ∈ C_c^∞`.  It is NOT a source node by itself: it is exactly the part of the
proposition not yet proved here (graph node `pr:euclidean-bulk#centered-bulk-assembly` applied to
`Ω = Ω_N`, multiplied by `P(Ω_N^N)`, together with the small-`N` case via `lem:periodic-bulk-cube`).

`euclideanBulk_of_core : EuclideanCenteredCore → EuclideanBulkStmt` combines it with the proved
first assertion (`bulk_admissibility`) and the closure step (`centered_closure`).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace RieszPoincare.Providers.EuclidBulk

open RieszPoincare.Providers.TagEuclid

/-- The `C_c^∞` half of the second assertion of `pr:euclidean-bulk` (the open residual). -/
def EuclideanCenteredCore : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ), 2 ≤ d → 0 < s → s < d → 0 < b → s < u → u < d →
  ∀ (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ), 0 < m →
    BulkReferenceFamily d 𝒬 qh Cg CP m →
  ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ X in bulkGood d s K u M N,
            (f X - (∫ Y in bulkGood d s K u M N, f Y ∂bulkLaw d N s b β q) /
              (bulkLaw d N s b β q).real (bulkGood d s K u M N)) ^ 2 ∂bulkLaw d N s b β q ≤
          C * PhysicalEnergy (bulkLaw d N s b β q) f

lemma measurableSet_count_le {d n : ℕ} {S : Set (OneParticle d)} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (k : ℕ) : MeasurableSet {X : ParticleConfig d n |
      (Finset.univ.filter fun l => ParticlePosition X l ∈ S).card ≤ k} := by
  have hset : {X : ParticleConfig d n | (Finset.univ.filter fun l => ParticlePosition X l ∈ S).card ≤ k} =
      (⋃ T ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
        ⋂ l ∈ T, (fun X : ParticleConfig d n => ParticlePosition X l) ⁻¹' S)ᶜ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, exists_prop, not_exists, not_and]
    constructor
    · intro hX T hT hTS
      have hcard := (Finset.mem_powersetCard.mp hT).2
      have hsub : T ⊆ Finset.univ.filter fun l => ParticlePosition X l ∈ S := fun l hl =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTS l hl⟩
      have := Finset.card_le_card hsub
      omega
    · intro h
      by_contra hX
      push Not at hX
      obtain ⟨T, hT, hTS⟩ := count_gt_subset (S := S) k (fun l => ParticlePosition X l) hX
      exact h T hT hTS
  rw [hset]
  refine (Finset.measurableSet_biUnion _ fun T _ => ?_).compl
  exact Finset.measurableSet_biInter _ fun l _ => measurable_particlePosition l hS

lemma measurableSet_bulkGood (d : ℕ) (s K u : ℝ) (M N : ℕ) :
    MeasurableSet (bulkGood d s K u M N) := by
  have hΩ : MeasurableSet (openCube d (bulkRadius N : ℝ)) := by
    have : openCube d (bulkRadius N : ℝ) =
        ⋂ k, (fun x : OneParticle d => x k) ⁻¹' Set.Ioo (-(bulkRadius N : ℝ)) (bulkRadius N) := by
      ext x; simp [openCube, abs_lt]
    rw [this]
    exact MeasurableSet.iInter fun k =>
      ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable) measurableSet_Ioo
  have hA : MeasurableSet {X : ParticleConfig d N | BulkAdmissible s K u M N X} := by
    have : {X : ParticleConfig d N | BulkAdmissible s K u M N X} =
        ⋂ j : ℕ, ⋂ (_ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹), ⋂ κ : Fin d → ℤ,
          {X : ParticleConfig d N | cellCount j κ X ≤ bulkCap K u M N j} := by
      ext X; simp [BulkAdmissible]
    rw [this]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun κ => ?_
    have h := measurableSet_count_le (n := N) (measurableSet_dyadicCell d j κ) (bulkCap K u M N j)
    exact h
  have : bulkGood d s K u M N = {X : ParticleConfig d N | BulkAdmissible s K u M N X} ∩
      ⋂ i, (fun X : ParticleConfig d N => ParticlePosition X i) ⁻¹' openCube d (bulkRadius N : ℝ) := by
    ext X; simp [bulkGood]
  rw [this]
  exact hA.inter (MeasurableSet.iInter fun i => measurable_particlePosition i hΩ)

/-- **Reduction**: the centered `C_c^∞` core implies `pr:euclidean-bulk` (both assertions, the
second also on the closed form domain). -/
theorem euclideanBulk_of_core (h : EuclideanCenteredCore) : EuclideanBulkStmt := by
  intro d s b B u hd hs hsd hb hsu hud 𝒬 qh Cg CP m hm hF
  obtain ⟨K₁, M₁, h1⟩ := bulk_admissibility d s b B u hd hs hsd hb hsu hud 𝒬 qh Cg CP m hF
  obtain ⟨K₂, M₂, h2⟩ := h d s b B u hd hs hsd hb hsu hud 𝒬 qh Cg CP m hm hF
  refine ⟨max K₁ K₂, max M₁ M₂, fun K hK M hM =>
    ⟨h1 K (le_of_max_le_left hK) M (le_of_max_le_left hM), ?_⟩⟩
  obtain ⟨C, hC, hcore⟩ := h2 K (le_of_max_le_right hK) M (le_of_max_le_right hM)
  refine ⟨C, hC, fun N hN β hβ hβB q hq => ⟨hcore N hN β hβ hβB q hq, ?_⟩⟩
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have : IsProbabilityMeasure (bulkLaw d N s b β q) :=
    (RieszPoincare.Providers.Norm.gibbsLaw_density_isProbability (N := N) (by omega) hs
      (by positivity) q (fun x => (hq0 x).le) hq1).1
  exact fun p hp => centered_closure _ _ (measurableSet_bulkGood d s K u M N) C hC
    (hcore N hN β hβ hβB q hq) p hp

end RieszPoincare.Providers.EuclidBulk
