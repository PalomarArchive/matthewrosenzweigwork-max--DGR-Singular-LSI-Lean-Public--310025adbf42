module

public import Mathlib
public import UniformLSI.Lib.Sparse.Fiber

/-!
# Slices of a configuration along a set of labels

For an injective label map `τ : Fin m → Fin N`, `slice τ X u` replaces the labels `τ l` of `X` by
`u l`.  The pushforward of `m^{⊗N} ⊗ m^{⊗m}` under `(X, u) ↦ slice τ X u` is `m^{⊗N}`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Forms

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState

noncomputable section

variable {d m N : ℕ}

open Classical in
/-- the label substitution of `τ` -/
def sigmaOf (τ : Fin m → Fin N) : Fin N → Option (Fin m) :=
  fun k => if h : ∃ l, τ l = k then some (Classical.choose h) else none

/-- `X` with the labels `τ l` moved to `u l` -/
def slice (τ : Fin m → Fin N) (X : Config d N) (u : Config d m) : Config d N :=
  Sparse.subst X (sigmaOf τ) u

theorem sigmaOf_tau {τ : Fin m → Fin N} (hτ : Function.Injective τ) (l : Fin m) :
    sigmaOf τ (τ l) = some l := by
  classical
  have h : ∃ l', τ l' = τ l := ⟨l, rfl⟩
  simp only [sigmaOf, h, ↓reduceDIte]
  congr 1
  exact hτ (Classical.choose_spec h)

theorem tau_of_sigmaOf_eq_some {τ : Fin m → Fin N} {k : Fin N} {l : Fin m}
    (hs : sigmaOf τ k = some l) : τ l = k := by
  classical
  unfold sigmaOf at hs
  split_ifs at hs with h
  · have := Option.some_injective _ hs
    rw [← this]
    exact Classical.choose_spec h

theorem sigmaOf_none {τ : Fin m → Fin N} {k : Fin N} (hk : ∀ l, τ l ≠ k) :
    sigmaOf τ k = none := by
  classical
  have h : ¬∃ l, τ l = k := by push Not; exact hk
  simp only [sigmaOf, h, ↓reduceDIte]

theorem slice_tau {τ : Fin m → Fin N} (hτ : Function.Injective τ) (X : Config d N)
    (u : Config d m) (l : Fin m) : slice τ X u (τ l) = u l := by
  simp [slice, Sparse.subst, sigmaOf_tau hτ]

theorem slice_not {τ : Fin m → Fin N} {k : Fin N} (hk : ∀ l, τ l ≠ k) (X : Config d N)
    (u : Config d m) : slice τ X u k = X k := by
  simp [slice, Sparse.subst, sigmaOf_none hk]

theorem measurable_slice (τ : Fin m → Fin N) :
    Measurable fun p : Config d N × Config d m => slice τ p.1 p.2 :=
  Sparse.measurable_subst _

theorem isSmoothTest_slice {τ : Fin m → Fin N} {F : Config d N → ℝ} (hF : IsSmoothTest F)
    (X : Config d N) : IsSmoothTest fun u : Config d m => F (slice τ X u) :=
  Sparse.isSmoothTest_comp_subst hF X _

theorem gradEntry_slice {τ : Fin m → Fin N} (hτ : Function.Injective τ) {F : Config d N → ℝ}
    (hF : IsSmoothTest F) (X : Config d N) (u : Config d m) (l : Fin m) (p : Fin d) :
    gradEntry (fun u : Config d m => F (slice τ X u)) u (l, p) =
      gradEntry F (slice τ X u) (τ l, p) :=
  Sparse.gradEntry_comp_subst_of_unique hF X _ u (sigmaOf_tau hτ l)
    (fun _ hk' => (tau_of_sigmaOf_eq_some hk').symm) p

theorem measurePreserving_slice {τ : Fin m → Fin N} (hτ : Function.Injective τ) :
    MeasureTheory.MeasurePreserving (fun p : Config d N × Config d m => slice τ p.1 p.2)
      ((configHaar d N).prod (configHaar d m)) (configHaar d N) := by
  classical
  refine ⟨measurable_slice τ, ?_⟩
  unfold configHaar
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_slice τ) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : Config d N × Config d m => slice τ p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => if k ∈ Set.range τ then Set.univ else s k) ×ˢ
        Set.univ.pi fun l => s (τ l) := by
    ext ⟨X, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, fun l => ?_⟩
      · by_cases hk : k ∈ Set.range τ
        · simp [hk]
        · have hk' : ∀ l, τ l ≠ k := fun l hl => hk ⟨l, hl⟩
          have := h k
          rw [slice_not hk'] at this
          simpa [hk] using this
      · have := h (τ l)
        rwa [slice_tau hτ] at this
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k ∈ Set.range τ
      · obtain ⟨l, rfl⟩ := hk
        rw [slice_tau hτ]
        exact h2 l
      · have hk' : ∀ l, τ l ≠ k := fun l hl => hk ⟨l, hl⟩
        rw [slice_not hk']
        simpa [hk] using h1 k
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hmu : ∀ k : Fin N, torusHaar d (if k ∈ Set.range τ then Set.univ else s k) =
      if k ∈ Set.range τ then 1 else torusHaar d (s k) := by
    intro k
    split_ifs <;> simp
  simp_rw [hmu]
  set f : Fin N → ℝ≥0∞ := fun k => torusHaar d (s k) with hf
  have hA : ∏ k : Fin N, (if k ∈ Set.range τ then (1 : ℝ≥0∞) else f k) =
      ∏ k ∈ Finset.univ.filter (fun k => k ∉ Set.range τ), f k := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ Set.range τ <;> simp [hk]
  have hB : ∏ l : Fin m, f (τ l) = ∏ k ∈ Finset.univ.filter (fun k => k ∈ Set.range τ), f k := by
    have : Finset.univ.filter (fun k => k ∈ Set.range τ) = Finset.univ.image τ := by
      ext k; simp
    rw [this, Finset.prod_image (fun x _ y _ h => hτ h)]
  show (∏ k : Fin N, (if k ∈ Set.range τ then (1 : ℝ≥0∞) else f k)) * ∏ l : Fin m, f (τ l) = _
  rw [hA, hB, mul_comm, Finset.prod_filter_mul_prod_filter_not]

theorem integral_slice {τ : Fin m → Fin N} (hτ : Function.Injective τ) {F : Config d N → ℝ}
    (hF : BM F) :
    ∫ X, F X ∂configHaar d N =
      ∫ X, ∫ u, F (slice τ X u) ∂configHaar d m ∂configHaar d N := by
  have hmp := measurePreserving_slice (d := d) hτ
  have hint : Integrable (fun p : Config d N × Config d m => F (slice τ p.1 p.2))
      ((configHaar d N).prod (configHaar d m)) :=
    (hF.comp (measurable_slice τ)).integrable
  calc ∫ X, F X ∂configHaar d N
      = ∫ X, F X ∂(Measure.map (fun p : Config d N × Config d m => slice τ p.1 p.2)
          ((configHaar d N).prod (configHaar d m))) := by rw [hmp.map_eq]
    _ = ∫ p, F (slice τ p.1 p.2) ∂((configHaar d N).prod (configHaar d m)) :=
        integral_map (measurable_slice τ).aemeasurable hF.1.aestronglyMeasurable
    _ = _ := integral_prod _ hint

end

end UniformLSI.Lib.Forms
