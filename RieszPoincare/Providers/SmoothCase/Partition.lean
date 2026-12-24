module

public import RieszPoincare.Providers.SmoothCase.Defs

@[expose] public section

set_option autoImplicit false

/-!
# `eq:hscale` and `sec:reduction#scale-partition`

* `hLevel_spec` (`eq:hscale`, L284–L289): `N^{-1/s} ≤ 2^{-hLevel s N} < 2 N^{-1/s}`.
* `compl_goodSet_eq_iUnion`, `firstViol_disjoint` (`sec:reduction#scale-partition`, L338): the
  events `F(r)` over the retained levels are disjoint and partition `𝒢_N^c`.
* `compl_goodSet_subset`, `setIntegral_compl_goodSet_le`: consequence used in the conclusion
  (L1564–L1565): every violation lies above `r₀` or in `⋃_{r ≤ r₀} F(r)`.
-/

open MeasureTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase

open RieszPoincare.Providers.PeriodicBulk

/-- **`eq:hscale`** (L284–L289): `h_N = 2^{-hLevel s N}` satisfies
`N^{-1/s} ≤ h_N < 2 N^{-1/s}`. -/
theorem hLevel_spec {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-1 / s) ≤ ((2 : ℝ) ^ hLevel s N)⁻¹ ∧
      ((2 : ℝ) ^ hLevel s N)⁻¹ < 2 * (N : ℝ) ^ (-1 / s) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := Real.logb 2 N / s with hx
  have hx0 : 0 ≤ x := div_nonneg (Real.logb_nonneg (by norm_num) hN1) hs.le
  have hJ1 : (hLevel s N : ℝ) ≤ x := Nat.floor_le hx0
  have hJ2 : x < (hLevel s N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpow : (N : ℝ) ^ (-1 / s) = (2 : ℝ) ^ (-x) := by
    conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hN0]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    rw [hx]
    ring
  have hJ : ((2 : ℝ) ^ hLevel s N)⁻¹ = (2 : ℝ) ^ (-(hLevel s N : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hpow, hJ]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have : (2 : ℝ) * (2 : ℝ) ^ (-x) = (2 : ℝ) ^ (-x + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    rw [this]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

variable {d : ℕ} {s K : ℝ} {M : ℕ} {u : ℝ} {N : ℕ}

theorem mem_goodSet_iff (X : Configuration d N) :
    X ∈ goodSet d s K M u N ↔ ∀ j ≤ hLevel s N, ¬ levelViol d K M N u j X := by
  simp only [goodSet, torusAdm, occAdm, levelViol, Set.mem_ofPred_eq, not_exists, not_lt]

/-- **`sec:reduction#scale-partition`** (L338), covering: `𝒢_N^c = ⋃_{j ≤ J} F(2^{-j})`. -/
theorem compl_goodSet_eq_iUnion :
    (goodSet d s K M u N)ᶜ =
      ⋃ j ∈ Finset.range (hLevel s N + 1), firstViol d K M N u j := by
  classical
  ext X
  simp only [Set.mem_compl_iff, mem_goodSet_iff, not_forall, not_not, Set.mem_iUnion,
    Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, hj, hv⟩
    have hex : ∃ i, levelViol d K M N u i X := ⟨j, hv⟩
    refine ⟨Nat.find hex, by have := Nat.find_min' hex hv; omega, Nat.find_spec hex,
      fun i hi => Nat.find_min hex hi⟩
  · rintro ⟨j, hj, hv, -⟩
    exact ⟨j, by omega, hv⟩

/-- **`sec:reduction#scale-partition`** (L338), disjointness of the `F(r)`. -/
theorem firstViol_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (firstViol d K M N u i : Set (Configuration d N)) (firstViol d K M N u j) := by
  rw [Set.disjoint_left]
  rintro X ⟨hi, hi'⟩ ⟨hj, hj'⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj' i h hi
  · exact hi' j h hj

/-- Every violation is above `r₀` or lies in `⋃_{r ≤ r₀} F(r)` (L1553–L1565). -/
theorem compl_goodSet_subset (r₀ : ℝ) :
    (goodSet d s K M u N)ᶜ ⊆ macroViol d s K M u N r₀ ∪ shrinkViol d s K M u N r₀ := by
  intro X hX
  rw [compl_goodSet_eq_iUnion] at hX
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hX
  obtain ⟨j, hj, hF⟩ := hX
  rcases lt_or_ge r₀ ((2 : ℝ) ^ j)⁻¹ with h | h
  · exact Or.inl ⟨j, by omega, h, hF.1⟩
  · exact Or.inr ⟨j, by omega, h, hF⟩

/-- The squared mass on `𝒢_N^c` splits over the levels above and below `r₀`. -/
theorem setIntegral_compl_goodSet_le {μ : Measure (Configuration d N)}
    {g : Configuration d N → ℝ} (hg : Integrable g μ) (hg0 : ∀ X, 0 ≤ g X) (r₀ : ℝ) :
    ∫ X in (goodSet d s K M u N)ᶜ, g X ∂μ ≤
      ∫ X in macroViol d s K M u N r₀, g X ∂μ + ∫ X in shrinkViol d s K M u N r₀, g X ∂μ := by
  set A := macroViol d s K M u N r₀
  set B := shrinkViol d s K M u N r₀
  calc ∫ X in (goodSet d s K M u N)ᶜ, g X ∂μ ≤ ∫ X in A ∪ B, g X ∂μ :=
        setIntegral_mono_set hg.integrableOn (ae_of_all _ fun X => hg0 X)
          (compl_goodSet_subset r₀).eventuallyLE
    _ ≤ ∫ X, g X ∂(μ.restrict A + μ.restrict B) :=
        integral_mono_measure (Measure.restrict_union_le A B) (ae_of_all _ fun X => hg0 X)
          (hg.restrict.add_measure hg.restrict)
    _ = ∫ X in A, g X ∂μ + ∫ X in B, g X ∂μ := integral_add_measure hg.restrict hg.restrict

end RieszPoincare.Providers.SmoothCase
