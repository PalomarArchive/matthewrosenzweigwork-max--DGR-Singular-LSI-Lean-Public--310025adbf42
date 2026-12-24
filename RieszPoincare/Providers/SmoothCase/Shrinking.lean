module

public import RieszPoincare.Providers.SmoothCase.ShrinkInterfaces
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

set_option autoImplicit false

/-!
# `thm:scoreextension#shrinking-levels` from `eq:middle` and `eq:microsum` (source L1560–L1564)

`shrinkingLevels_of_parts : MiddleStmt → MicrosumStmt → ShrinkingLevelsStmt`, by the source
route: choose `z, η` as in `eq:exponents` (L1406–L1416), fix `M` with `a_M > 0`
(`thm:scoreextension#parameter-choice`, L1549–L1553), split `⋃_{r ≤ r₀} F(r)` into the
microscopic levels `r ≤ N^{-η}` (`eq:microsum`) and the intermediate levels
`N^{-η} ≤ r ≤ r₀` (`eq:middle`), and sum (`eq:middle#dyadic-summation`, L1308–L1319):
`∑ (1+j)^{-2} ≤ 2/(j₁+1)`, `∑ r^δ ≤ 2^{-δ j₁}/(1-2^{-δ})`, `∑ r² ≤ 4/3`, and
`∑ (1+j)^6/(N r^u) ≤ (1+J)^7 N^{-(1-ηu)} → 0` (`J = hLevel s N ≤ C log N`).  Take `N → ∞`, then
`r₀ ↓ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase

/-! ### Real-analysis lemmas for the dyadic sums -/

theorem inv_two_pow_rpow (j : ℕ) (δ : ℝ) :
    (((2 : ℝ) ^ j)⁻¹) ^ δ = ((2 : ℝ) ^ (-δ)) ^ j := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast 2 j,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

theorem inv_two_pow_sq (j : ℕ) : (((2 : ℝ) ^ j)⁻¹) ^ 2 = (1 / 4 : ℝ) ^ j := by
  rw [inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]
  norm_num

theorem le_of_inv_two_pow_le {i j : ℕ} (h : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ i)⁻¹) : i ≤ j := by
  rw [inv_le_inv₀ (by positivity) (by positivity)] at h
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h

/-- `∑_{j ∈ S} (1+j)^{-2} ≤ 2/(j₁+1)` for `S ⊆ [j₁, ∞)`. -/
theorem sum_inv_sq_le (S : Finset ℕ) (j₁ : ℕ) (hS : ∀ j ∈ S, j₁ ≤ j) :
    ∑ j ∈ S, ((1 + (j : ℝ)) ^ 2)⁻¹ ≤ 2 / ((j₁ : ℝ) + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ j ∈ S, j + 1 < n :=
    ⟨S.sup id + 2, fun j hj => by have := Finset.le_sup (f := id) hj; simp at this; omega⟩
  have e : ∑ j ∈ S, ((1 + (j : ℝ)) ^ 2)⁻¹ =
      ∑ i ∈ S.map ⟨Nat.succ, Nat.succ_injective⟩, (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [add_comm]
  rw [e]
  calc _ ≤ ∑ i ∈ Finset.Ioo j₁ n, (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
        intro i hi
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        simp only [Finset.mem_Ioo]
        exact ⟨Nat.lt_succ_of_le (hS j hj), hn j hj⟩
    _ ≤ 2 / ((j₁ : ℝ) + 1) := sum_Ioo_inv_sq_le j₁ n

/-- Geometric tail: `∑_{j ∈ S} ρ^j ≤ ρ^{j₁}/(1-ρ)` for `S ⊆ [j₁, ∞)`, `0 ≤ ρ < 1`. -/
theorem sum_geom_le (S : Finset ℕ) (j₁ : ℕ) (hS : ∀ j ∈ S, j₁ ≤ j) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : ∑ j ∈ S, ρ ^ j ≤ ρ ^ j₁ / (1 - ρ) := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ j ∈ S, j < n :=
    ⟨S.sup id + 1, fun j hj => by have := Finset.le_sup (f := id) hj; simp at this; omega⟩
  calc ∑ j ∈ S, ρ ^ j ≤ ∑ j ∈ Finset.Ico j₁ n, ρ ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Ico.mpr ⟨hS j hj, hn j hj⟩)
          fun j _ _ => pow_nonneg hρ0 j
    _ ≤ ρ ^ j₁ / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0 hρ1

/-- `(J_N + 1)^7 N^{-γ} → 0` for `γ > 0` (`J_N = hLevel s N ≤ C log N`, L1310–L1313). -/
theorem tendsto_hLevel_pow {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (((hLevel s n : ℝ) + 1) ^ 7) * (n : ℝ) ^ (-γ)) atTop (𝓝 0) := by
  set ρ : ℝ := γ / 14 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 1 + 1 / (ρ * s * Real.log 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hlim : Tendsto (fun n : ℕ => c ^ 7 * (n : ℝ) ^ (-(γ / 2))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : 0 < γ / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (c ^ 7)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- `J + 1 ≤ c n^ρ`
  have hJ : (hLevel s n : ℝ) ≤ Real.log n / (s * Real.log 2) := by
    have hx0 : 0 ≤ Real.logb 2 n / s :=
      div_nonneg (Real.logb_nonneg (by norm_num) hn1) hs.le
    have := Nat.floor_le hx0
    rw [Real.logb, div_div, mul_comm (Real.log 2)] at this
    simpa [hLevel, Real.logb, div_div, mul_comm (Real.log 2)] using this
  have hlog : Real.log n ≤ (n : ℝ) ^ ρ / ρ := Real.log_le_rpow_div hn0.le hρ0
  have hnρ : 1 ≤ (n : ℝ) ^ ρ := Real.one_le_rpow hn1 hρ0.le
  have hJ1 : (hLevel s n : ℝ) + 1 ≤ c * (n : ℝ) ^ ρ := by
    have h1 : Real.log n / (s * Real.log 2) ≤ (n : ℝ) ^ ρ / (ρ * s * Real.log 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ ρ * s * Real.log 2)
      calc Real.log n * (ρ * s * Real.log 2) ≤ (n : ℝ) ^ ρ / ρ * (ρ * s * Real.log 2) := this
        _ = (n : ℝ) ^ ρ * (s * Real.log 2) := by field_simp
    have h2 : (n : ℝ) ^ ρ / (ρ * s * Real.log 2) = 1 / (ρ * s * Real.log 2) * (n : ℝ) ^ ρ := by
      ring
    rw [hc]
    nlinarith
  have hpow : ((hLevel s n : ℝ) + 1) ^ 7 ≤ c ^ 7 * (n : ℝ) ^ (7 * ρ) := by
    calc ((hLevel s n : ℝ) + 1) ^ 7 ≤ (c * (n : ℝ) ^ ρ) ^ 7 :=
          pow_le_pow_left₀ (by positivity) hJ1 7
      _ = c ^ 7 * (n : ℝ) ^ (7 * ρ) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]
          ring_nf
  calc ((hLevel s n : ℝ) + 1) ^ 7 * (n : ℝ) ^ (-γ) ≤ c ^ 7 * (n : ℝ) ^ (7 * ρ) * (n : ℝ) ^ (-γ) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = c ^ 7 * (n : ℝ) ^ (-(γ / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hn0]
        congr 2
        rw [hρ]; ring

/-! ### The summation for one `N` -/

/-- Summation of `eq:middle` over `N^{-η} ≤ 2^{-j} ≤ r₀` plus `eq:microsum` (L1308–L1319). -/
theorem setIntegral_shrinkViol_bound {d N : ℕ} {s K : ℝ} {M : ℕ} {u η δ r₀ r₀s C₁ E m : ℝ}
    {μ : Measure (Configuration d N)} {g : Configuration d N → ℝ} (hg : Integrable g μ)
    (hg0 : ∀ X, 0 ≤ g X) (hN : 1 ≤ N) (hu0 : 0 < u) (hδ : 0 < δ) (hC₁ : 0 ≤ C₁)
    (hE : 0 ≤ E) (j₁ : ℕ) (hr₀ : r₀ ≤ ((2 : ℝ) ^ j₁)⁻¹) (hr₀s : r₀ ≤ r₀s)
    (hmic : ∫ X in microViol d s K M u N η, g X ∂μ ≤ m)
    (hmid : ∀ j : ℕ, j ≤ hLevel s N → (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ →
      ((2 : ℝ) ^ j)⁻¹ ≤ r₀s →
      ∫ X in firstViol d K M N u j, g X ∂μ ≤
        C₁ * (((1 + (j : ℝ)) ^ 2)⁻¹ + (((2 : ℝ) ^ j)⁻¹) ^ δ +
          (1 + (j : ℝ)) ^ 6 / ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ u) + (((2 : ℝ) ^ j)⁻¹) ^ 2 * E)) :
    ∫ X in shrinkViol d s K M u N r₀, g X ∂μ ≤
      m + C₁ * (2 / ((j₁ : ℝ) + 1) + ((2 : ℝ) ^ (-δ)) ^ j₁ / (1 - (2 : ℝ) ^ (-δ)) +
        ((hLevel s N : ℝ) + 1) ^ 7 * (N : ℝ) ^ (-(1 - η * u)) + 4 / 3 * E) := by
  set J := hLevel s N
  set S := (Finset.range (J + 1)).filter
    (fun j => (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀) with hSdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmemS : ∀ j ∈ S, j ≤ J ∧ (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀ :=
    fun j hj => by
      simp only [hSdef, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨by omega, hj.2.1, hj.2.2⟩
  have hj₁ : ∀ j ∈ S, j₁ ≤ j := fun j hj => le_of_inv_two_pow_le ((hmemS j hj).2.2.trans hr₀)
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-δ) := by positivity
  have hρ1 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- the four sums
  have s1 := sum_inv_sq_le S j₁ hj₁
  have s2 : ∑ j ∈ S, (((2 : ℝ) ^ j)⁻¹) ^ δ ≤ ((2 : ℝ) ^ (-δ)) ^ j₁ / (1 - (2 : ℝ) ^ (-δ)) := by
    simp_rw [inv_two_pow_rpow]
    exact sum_geom_le S j₁ hj₁ hρ0 hρ1
  have s4 : ∑ j ∈ S, (((2 : ℝ) ^ j)⁻¹) ^ 2 ≤ 4 / 3 := by
    simp_rw [inv_two_pow_sq]
    have := sum_geom_le S 0 (fun j _ => Nat.zero_le j) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)
    norm_num at this ⊢
    exact this
  have s3 : ∑ j ∈ S, (1 + (j : ℝ)) ^ 6 / ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ u) ≤
      ((J : ℝ) + 1) ^ 7 * (N : ℝ) ^ (-(1 - η * u)) := by
    have hterm : ∀ j ∈ S, (1 + (j : ℝ)) ^ 6 / ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ u) ≤
        ((J : ℝ) + 1) ^ 6 * (N : ℝ) ^ (-(1 - η * u)) := by
      intro j hj
      obtain ⟨hjJ, hlo, -⟩ := hmemS j hj
      have hru : (N : ℝ) ^ (-(η * u)) ≤ (((2 : ℝ) ^ j)⁻¹) ^ u := by
        rw [show -(η * u) = -η * u by ring, Real.rpow_mul hN0.le]
        exact Real.rpow_le_rpow (by positivity) hlo hu0.le
      have hden : (N : ℝ) ^ (1 - η * u) ≤ (N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ u := by
        rw [show (1 - η * u) = 1 + -(η * u) by ring, Real.rpow_add hN0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hru hN0.le
      have hJj : (1 + (j : ℝ)) ^ 6 ≤ ((J : ℝ) + 1) ^ 6 := by
        have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
        exact pow_le_pow_left₀ (by positivity) (by linarith) 6
      rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv]
      calc (1 + (j : ℝ)) ^ 6 / ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ u)
          ≤ (1 + (j : ℝ)) ^ 6 / (N : ℝ) ^ (1 - η * u) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ ≤ ((J : ℝ) + 1) ^ 6 / (N : ℝ) ^ (1 - η * u) :=
            div_le_div_of_nonneg_right hJj (by positivity)
    have hcard : (S.card : ℝ) ≤ (J : ℝ) + 1 := by
      have : S.card ≤ J + 1 := (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    calc _ ≤ ∑ j ∈ S, ((J : ℝ) + 1) ^ 6 * (N : ℝ) ^ (-(1 - η * u)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (((J : ℝ) + 1) ^ 6 * (N : ℝ) ^ (-(1 - η * u))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((J : ℝ) + 1) * (((J : ℝ) + 1) ^ 6 * (N : ℝ) ^ (-(1 - η * u))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((J : ℝ) + 1) ^ 7 * (N : ℝ) ^ (-(1 - η * u)) := by ring
  -- assemble
  calc ∫ X in shrinkViol d s K M u N r₀, g X ∂μ
      ≤ ∫ X in microViol d s K M u N η, g X ∂μ +
          ∑ j ∈ S, ∫ X in firstViol d K M N u j, g X ∂μ := setIntegral_shrinkViol_le hg hg0 s η r₀
    _ ≤ m + ∑ j ∈ S, C₁ * (((1 + (j : ℝ)) ^ 2)⁻¹ + (((2 : ℝ) ^ j)⁻¹) ^ δ +
          (1 + (j : ℝ)) ^ 6 / ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ u) +
          (((2 : ℝ) ^ j)⁻¹) ^ 2 * E) := by
        refine add_le_add hmic (Finset.sum_le_sum fun j hj => ?_)
        obtain ⟨hjJ, hlo, hhi⟩ := hmemS j hj
        exact hmid j hjJ hlo (hhi.trans hr₀s)
    _ = m + C₁ * (∑ j ∈ S, ((1 + (j : ℝ)) ^ 2)⁻¹ + ∑ j ∈ S, (((2 : ℝ) ^ j)⁻¹) ^ δ +
          ∑ j ∈ S, (1 + (j : ℝ)) ^ 6 / ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ u) +
          (∑ j ∈ S, (((2 : ℝ) ^ j)⁻¹) ^ 2) * E) := by
        rw [← Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ ≤ _ := by
        gcongr

end RieszPoincare.Providers.SmoothCase
