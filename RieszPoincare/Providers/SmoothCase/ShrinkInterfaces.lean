module

public import RieszPoincare.Providers.SmoothCase.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# Interfaces for the shrinking scales: `eq:middle` and `eq:microsum`

Throughout `u = (d+s)/2`, `θ = d - u`, `δ = θ/2` (L282–L283, L921), `A = 2s + 3` and
`α_mic = z/η` (`eq:exponents`, L1406–L1416), `r = 2^{-j}`.

* `MiddleStmt` — **`eq:middle`** (L918–L924; constants L1199, node `eq:middle`).
* `MicrosumStmt` — **`eq:microsum`** (L1528–L1545, with `a_M = (1-α_mic)(d-u)M - d > 0`).
* `microViol` — `⋃_{r ≤ N^{-η}} F(r)` over the retained levels (L1418, L1541).
* `measurableSet_firstViol`, `shrinkViol_subset`: the measurable decomposition of
  `⋃_{r ≤ r₀} F(r)` into microscopic and intermediate levels (L1560–L1564).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase

open RieszPoincare.Providers.PeriodicBulk

/-- `⋃_{r ≤ N^{-η}} F(r)` over the retained levels `j ≤ hLevel s N`. -/
def microViol (d : ℕ) (s K : ℝ) (M : ℕ) (u : ℝ) (N : ℕ) (η : ℝ) : Set (Configuration d N) :=
  {X | ∃ j ≤ hLevel s N, ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) ∧ X ∈ firstViol d K M N u j}

/-- **`eq:middle`** (source L918–L924).  Fix `0 < η < 1/u`.  For fixed large `K, M` there are
`r₀ > 0` and `C_{K,M}` (depending only on the data, `η`, `K`, `M`) such that for all `N ≥ 2`,
`β ∈ [0, B]`, references in the smooth class, normalized smooth `f` (`E_P[f²] = 1`) and all
retained levels `j` with `N^{-η} ≤ r = 2^{-j} ≤ r₀`:
`E_P[f² 1_{F(r)}] ≤ C_{K,M} [(1+j)^{-2} + r^δ + (1+j)^6/(N r^u) + r² E_P(f)]`, `δ = θ/2`. -/
def MiddleStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
          SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
        ∀ f ∈ SmoothCore d N, ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1 →
        ∀ j : ℕ, j ≤ hLevel s N → (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ → ((2 : ℝ) ^ j)⁻¹ ≤ r₀ →
          ∫ X in firstViol d K M N ((d + s) / 2) j, f X ^ 2 ∂(smoothLaw d s a N β b) ≤
            C * (((1 + (j : ℝ)) ^ 2)⁻¹ + (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
              (1 + (j : ℝ)) ^ 6 / ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2)) +
              (((2 : ℝ) ^ j)⁻¹) ^ 2 * energy f (smoothLaw d s a N β b))

/-- **`eq:microsum`** (source L1528–L1545).  With `z, η` as in `eq:exponents`
(`A/((A+1)u - s) < z < η < 1/u`, `A = 2s+3`), `α_mic = z/η`, fixed large `K, M` and `M` with
`a_M = (1-α_mic)(d-u)M - d > 0`: for all large `N`, uniformly in `β ∈ [0,B]` and the reference,
every symmetric smooth `f` satisfies
`E_P[f² 1_{⋃_{r ≤ N^{-η}} F(r)}] ≤ C N^{-2 α_mic η} E_P(f) + C N^{-η a_M} E_P[f²]`. -/
def MicrosumStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ z η : ℝ, (2 * s + 3) / ((2 * s + 3 + 1) * ((d + s) / 2) - s) < z → z < η →
      η < 1 / ((d + s) / 2) →
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      0 < (1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
          SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
        ∀ f ∈ SmoothCore d N, (∀ (σ : Equiv.Perm (Fin N)) (X : Configuration d N),
          f (X ∘ σ) = f X) →
          ∫ X in microViol d s K M ((d + s) / 2) N η, f X ^ 2 ∂(smoothLaw d s a N β b) ≤
            C * (N : ℝ) ^ (-(2 * (z / η) * η)) * energy f (smoothLaw d s a N β b) +
            C * (N : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d))) *
              ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b)

/-! ### Measurability and the decomposition of `⋃_{r ≤ r₀} F(r)` -/

variable {d : ℕ} {K : ℝ} {M N : ℕ} {u : ℝ}

theorem measurableSet_levelViol (j : ℕ) :
    MeasurableSet {X : Configuration d N | levelViol d K M N u j X} := by
  have : {X : Configuration d N | levelViol d K M N u j X} =
      ⋃ κ : Fin d → ℤ, {X | torusCap K M N u j < cellCount (torusIdx d) j X κ} := by
    ext X; simp [levelViol]
  rw [this]
  exact MeasurableSet.iUnion fun κ =>
    (measurable_cellCount (torusIdx d) (measurable_torusIdx d) N j κ)
      (Set.to_countable _).measurableSet

theorem measurableSet_firstViol (j : ℕ) :
    MeasurableSet (firstViol d K M N u j : Set (Configuration d N)) := by
  have : (firstViol d K M N u j : Set (Configuration d N)) =
      {X | levelViol d K M N u j X} ∩
        ⋂ i ∈ Finset.range j, {X | levelViol d K M N u i X}ᶜ := by
    ext X; simp [firstViol]
  rw [this]
  exact (measurableSet_levelViol j).inter
    (Finset.measurableSet_biInter _ fun i _ => (measurableSet_levelViol i).compl)

/-- `⋃_{r ≤ r₀} F(r) ⊆ ⋃_{r ≤ N^{-η}} F(r) ∪ ⋃_{N^{-η} ≤ r ≤ r₀} F(r)`. -/
theorem shrinkViol_subset (s : ℝ) (η r₀ : ℝ) :
    shrinkViol d s K M u N r₀ ⊆ microViol d s K M u N η ∪
      ⋃ j ∈ (Finset.range (hLevel s N + 1)).filter
        (fun j => (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀),
        firstViol d K M N u j := by
  rintro X ⟨j, hj, hr, hF⟩
  rcases le_or_gt (((2 : ℝ) ^ j)⁻¹) ((N : ℝ) ^ (-η)) with h | h
  · exact Or.inl ⟨j, hj, h, hF⟩
  · refine Or.inr (Set.mem_iUnion₂.mpr ⟨j, ?_, hF⟩)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.le, hr⟩

/-- Union bound for the decomposition, for `g ≥ 0` integrable. -/
theorem setIntegral_shrinkViol_le {μ : Measure (Configuration d N)}
    {g : Configuration d N → ℝ} (hg : Integrable g μ) (hg0 : ∀ X, 0 ≤ g X) (s η r₀ : ℝ) :
    ∫ X in shrinkViol d s K M u N r₀, g X ∂μ ≤
      ∫ X in microViol d s K M u N η, g X ∂μ +
        ∑ j ∈ (Finset.range (hLevel s N + 1)).filter
          (fun j => (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀),
          ∫ X in firstViol d K M N u j, g X ∂μ := by
  set S := (Finset.range (hLevel s N + 1)).filter
    (fun j => (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀)
  set A := microViol d s K M u N η
  set B := ⋃ j ∈ S, (firstViol d K M N u j : Set (Configuration d N))
  calc ∫ X in shrinkViol d s K M u N r₀, g X ∂μ ≤ ∫ X in A ∪ B, g X ∂μ :=
        setIntegral_mono_set hg.integrableOn (ae_of_all _ fun X => hg0 X)
          (shrinkViol_subset s η r₀).eventuallyLE
    _ ≤ ∫ X, g X ∂(μ.restrict A + μ.restrict B) :=
        integral_mono_measure (Measure.restrict_union_le A B) (ae_of_all _ fun X => hg0 X)
          (hg.restrict.add_measure hg.restrict)
    _ = ∫ X in A, g X ∂μ + ∫ X in B, g X ∂μ := integral_add_measure hg.restrict hg.restrict
    _ = _ := by
        rw [integral_biUnion_finset S (fun j _ => measurableSet_firstViol j)
          (fun i _ j _ hij => firstViol_disjoint hij) (fun j _ => hg.integrableOn)]

end RieszPoincare.Providers.SmoothCase
