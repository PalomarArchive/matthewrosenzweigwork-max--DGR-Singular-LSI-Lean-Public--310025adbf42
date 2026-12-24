module

public import RieszPoincare.Providers.SmoothCase.ShrinkInterfaces
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum`: summation over the microscopic levels (source L1519–L1545)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

The last two displays before `eq:microsum` (L1521–L1540): once, for every retained microscopic
level `r = 2^{-j} ≤ N^{-η}`, the per-level estimate
`E_P[f² 1_{F(r)}] ≤ C r^{2α_mic} E_P(f) + C r^{a_M} E_P[f²]` (L1521–L1530, after
`ℓ² ≤ 4 r^{2α_mic}` and `r^{-d}[C(r/ℓ)^{d-u}]^M ≤ C^M r^{a_M}`) is known, the geometric sums
`∑_{r ≤ N^{-η}} r^{2α_mic} ≤ C N^{-2α_mic η}`, `∑_{r ≤ N^{-η}} r^{a_M} ≤ C N^{-η a_M}`
(L1533–L1538) give `eq:microsum` (L1541–L1545).

* `sum_dyadic_rpow_le` — the geometric sums (`eq:microsum#unconditioning`, last step).
* `MicroLevelStmt` — the per-level estimate (L1521–L1530), quantified exactly as `MicrosumStmt`
  (helper, distinct name; it is NOT the source node `eq:microsum`).
* `microsum_of_level : MicroLevelStmt → MicrosumStmt` — the summation (L1530–L1545).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase.Micro

open RieszPoincare.Providers.SmoothCase

/-- `((2^j)⁻¹)^p = (2^{-p})^j`. -/
theorem inv_two_pow_rpow' (j : ℕ) (p : ℝ) :
    (((2 : ℝ) ^ j)⁻¹) ^ p = ((2 : ℝ) ^ (-p)) ^ j := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast 2 j,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- Geometric sum over dyadic scales `r = 2^{-j} ≤ R` (L1533–L1538):
`∑_{r ≤ R} r^p ≤ R^p / (1 - 2^{-p})` for `p > 0`. -/
theorem sum_dyadic_rpow_le (S : Finset ℕ) {R p : ℝ} (hR : 0 ≤ R) (hp : 0 < p)
    (hS : ∀ j ∈ S, ((2 : ℝ) ^ j)⁻¹ ≤ R) :
    ∑ j ∈ S, (((2 : ℝ) ^ j)⁻¹) ^ p ≤ R ^ p / (1 - (2 : ℝ) ^ (-p)) := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-p) := by positivity
  have hρ1 : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]; positivity
  set j₁ := S.min' hne
  have hj₁ : ∀ j ∈ S, j₁ ≤ j := fun j hj => S.min'_le j hj
  obtain ⟨n, hn⟩ : ∃ n, ∀ j ∈ S, j < n :=
    ⟨S.sup id + 1, fun j hj => by have := Finset.le_sup (f := id) hj; simp at this; omega⟩
  simp_rw [inv_two_pow_rpow']
  calc ∑ j ∈ S, ((2 : ℝ) ^ (-p)) ^ j ≤ ∑ j ∈ Finset.Ico j₁ n, ((2 : ℝ) ^ (-p)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_Ico.mpr ⟨hj₁ j hj, hn j hj⟩) fun j _ _ => pow_nonneg hρ0 j
    _ ≤ ((2 : ℝ) ^ (-p)) ^ j₁ / (1 - (2 : ℝ) ^ (-p)) := geom_sum_Ico_le_of_lt_one hρ0 hρ1
    _ ≤ R ^ p / (1 - (2 : ℝ) ^ (-p)) := by
        refine div_le_div_of_nonneg_right ?_ hden.le
        rw [← inv_two_pow_rpow']
        exact Real.rpow_le_rpow (by positivity) (hS j₁ (S.min'_mem hne)) hp.le

/-- **Per-level microscopic estimate** (source L1521–L1530; helper with a distinct name, NOT the
source node `eq:microsum`).  Same quantifiers as `MicrosumStmt`; for every retained level
`r = 2^{-j} ≤ N^{-η}`:
`E_P[f² 1_{F(r)}] ≤ C r^{2α_mic} E_P(f) + C r^{a_M} E_P[f²]`, `α_mic = z/η`,
`a_M = (1-α_mic)(d-u)M - d`. -/
def MicroLevelStmt : Prop :=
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
        ∀ j : ℕ, j ≤ hLevel s N → ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) →
          ∫ X in firstViol d K M N ((d + s) / 2) j, f X ^ 2 ∂(smoothLaw d s a N β b) ≤
            C * (((2 : ℝ) ^ j)⁻¹) ^ (2 * (z / η)) * energy f (smoothLaw d s a N β b) +
            C * (((2 : ℝ) ^ j)⁻¹) ^ ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d) *
              ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b)

/-- `⋃_{r ≤ N^{-η}} F(r)` is the disjoint union of the `F(r)` over the retained microscopic
levels. -/
theorem setIntegral_microViol_eq {d N : ℕ} {s K : ℝ} {M : ℕ} {u η : ℝ}
    {μ : Measure (Configuration d N)} {g : Configuration d N → ℝ} (hg : Integrable g μ) :
    ∫ X in microViol d s K M u N η, g X ∂μ =
      ∑ j ∈ (Finset.range (hLevel s N + 1)).filter
          (fun j => ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η)),
        ∫ X in firstViol d K M N u j, g X ∂μ := by
  have hset : microViol d s K M u N η = ⋃ j ∈ (Finset.range (hLevel s N + 1)).filter
      (fun j => ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η)), firstViol d K M N u j := by
    ext X
    simp only [microViol, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨j, hj, hr, hF⟩; exact ⟨j, ⟨by omega, hr⟩, hF⟩
    · rintro ⟨j, ⟨hj, hr⟩, hF⟩; exact ⟨j, by omega, hr, hF⟩
  rw [hset, integral_biUnion_finset _ (fun j _ => measurableSet_firstViol j)
    (fun i _ j _ hij => firstViol_disjoint hij) (fun j _ => hg.integrableOn)]

/-- **`eq:microsum` from the per-level estimate** (summation, L1530–L1545). -/
theorem microsum_of_level (h : MicroLevelStmt) : MicrosumStmt := by
  intro d hd s a B L κ α hs hsd ha hL z η hz hzη hηu
  obtain ⟨K₀, M₀, hKM⟩ := h d hd s a B L κ α hs hsd ha hL z η hz hzη hηu
  refine ⟨K₀, M₀, fun K hK M hM haM => ?_⟩
  obtain ⟨C, hC0, N₀, hN⟩ := hKM K hK M hM haM
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < ((d : ℝ) + s) / 2 := by linarith
  have hden : 0 < (2 * s + 3 + 1) * (((d : ℝ) + s) / 2) - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hden) hz
  have hη0 : 0 < η := hz0.trans hzη
  set α' := z / η with hα'
  set aM := (1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d with haMdef
  have hα0 : 0 < 2 * α' := by positivity
  set c₁ := 1 / (1 - (2 : ℝ) ^ (-(2 * α')))
  set c₂ := 1 / (1 - (2 : ℝ) ^ (-aM))
  have hc₁ : 0 ≤ c₁ := by
    have : (2 : ℝ) ^ (-(2 * α')) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_nonneg zero_le_one (by linarith)
  have hc₂ : 0 ≤ c₂ := by
    have : (2 : ℝ) ^ (-aM) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_nonneg zero_le_one (by linarith)
  refine ⟨C * (c₁ + c₂), mul_nonneg hC0 (add_nonneg hc₁ hc₂), N₀, ?_⟩
  intro N hN₀ hN2 β hβ hβB b b₁ b₂ b₃ c₀ hr f hf hsym
  have hb : ∫ x, Real.exp (b x) = 1 := hr.1
  have := smoothLaw_isProbability hd hs hsd ha (N := N) hβ hb
  set P := smoothLaw d s a N β b
  have hint := integrable_sq_of_smoothCore hf P
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set S := (Finset.range (hLevel s N + 1)).filter (fun j => ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η))
  have hmemS : ∀ j ∈ S, j ≤ hLevel s N ∧ ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) := fun j hj => by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hE : 0 ≤ energy f P := integral_nonneg fun X => by positivity
  have hF : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => by positivity
  have hR : 0 ≤ (N : ℝ) ^ (-η) := by positivity
  have s1 := sum_dyadic_rpow_le S hR hα0 fun j hj => (hmemS j hj).2
  have s2 := sum_dyadic_rpow_le S hR haM fun j hj => (hmemS j hj).2
  have e1 : ((N : ℝ) ^ (-η)) ^ (2 * α') = (N : ℝ) ^ (-(2 * (z / η) * η)) := by
    rw [← Real.rpow_mul hNpos.le]; congr 1; rw [hα']; ring
  have e2 : ((N : ℝ) ^ (-η)) ^ aM =
      (N : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d))) := by
    rw [← Real.rpow_mul hNpos.le]; congr 1; rw [haMdef]; ring
  rw [setIntegral_microViol_eq hint]
  calc ∑ j ∈ S, ∫ X in firstViol d K M N ((d + s) / 2) j, f X ^ 2 ∂P
      ≤ ∑ j ∈ S, (C * (((2 : ℝ) ^ j)⁻¹) ^ (2 * α') * energy f P +
          C * (((2 : ℝ) ^ j)⁻¹) ^ aM * ∫ X, f X ^ 2 ∂P) :=
        Finset.sum_le_sum fun j hj =>
          hN N hN₀ hN2 β hβ hβB b b₁ b₂ b₃ c₀ hr f hf hsym j (hmemS j hj).1 (hmemS j hj).2
    _ = C * energy f P * ∑ j ∈ S, (((2 : ℝ) ^ j)⁻¹) ^ (2 * α') +
          C * (∫ X, f X ^ 2 ∂P) * ∑ j ∈ S, (((2 : ℝ) ^ j)⁻¹) ^ aM := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C * energy f P * (((N : ℝ) ^ (-η)) ^ (2 * α') * c₁) +
          C * (∫ X, f X ^ 2 ∂P) * (((N : ℝ) ^ (-η)) ^ aM * c₂) := by
        gcongr
        · rw [div_eq_mul_one_div] at s1; exact s1
        · rw [div_eq_mul_one_div] at s2; exact s2
    _ ≤ C * (c₁ + c₂) * (N : ℝ) ^ (-(2 * (z / η) * η)) * energy f P +
          C * (c₁ + c₂) * (N : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d))) *
            ∫ X, f X ^ 2 ∂P := by
        rw [e1, e2]
        have h1 : 0 ≤ (N : ℝ) ^ (-(2 * (z / η) * η)) := by positivity
        have h2 : 0 ≤ (N : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d))) := by
          positivity
        have k1 : C * energy f P * ((N : ℝ) ^ (-(2 * (z / η) * η)) * c₁) ≤
            C * (c₁ + c₂) * (N : ℝ) ^ (-(2 * (z / η) * η)) * energy f P := by
          have : C * energy f P * (N : ℝ) ^ (-(2 * (z / η) * η)) * c₂ ≥ 0 := by positivity
          nlinarith
        have k2 : C * (∫ X, f X ^ 2 ∂P) *
              ((N : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d))) * c₂) ≤
            C * (c₁ + c₂) *
              (N : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d))) *
              ∫ X, f X ^ 2 ∂P := by
          have : C * (∫ X, f X ^ 2 ∂P) *
              (N : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - (d + s) / 2) * M - d))) * c₁ ≥ 0 := by
            positivity
          nlinarith
        exact add_le_add k1 k2

end RieszPoincare.Providers.SmoothCase.Micro
