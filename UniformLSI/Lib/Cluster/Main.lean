module

public import Mathlib
public import UniformLSI.Lib.Cluster.Defs
public import UniformLSI.Lib.Cluster.Cover
public import UniformLSI.Lib.Cluster.Radii
public import UniformLSI.Lib.Cluster.RowBound
public import UniformLSI.Lib.Cluster.Ball
public import UniformLSI.Lib.Cluster.ExpMoment
public import UniformLSI.Lib.Cluster.Activity

/-!
# `prop:large-cluster-moments`

For `0 < s < d`, `K ≥ 2`, `(d/s - 1)(K - 1) ≥ 1`, `0 ≤ β ≤ B` and a law `P` with `j`-label
marginals of density at most `L^j`, there are `T₀, C` depending only on `(d, s, K, L, B, b)` with
`P(e^{b M_T}) ≤ C` for all `T ≥ T₀` and all `N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Cluster

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem rad_nonneg {s a β T : ℝ} {K N : ℕ} (ha1 : a < 1) (hβ : 0 < β) (hT : 0 < T) (n : ℕ) :
    0 ≤ rad s K N a β T n := by
  unfold rad
  refine Real.rpow_nonneg ?_ _
  unfold radS
  have : 0 < 1 - a := by linarith
  split_ifs <;> positivity

theorem marginalBound_mono {d N : ℕ} {L L' : ℝ} (h : |L| ≤ L') {P : Measure (Config d N)}
    (hP : MarginalBound L P) : MarginalBound L' P := by
  intro I
  refine (hP I).trans ?_
  rw [Measure.le_iff']
  intro A
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc L ^ I.card ≤ |L ^ I.card| := le_abs_self _
    _ = |L| ^ I.card := abs_pow _ _
    _ ≤ L' ^ I.card := pow_le_pow_left₀ (abs_nonneg _) h _

/-- **Large-cluster moments** (`prop:large-cluster-moments`). -/
theorem large_cluster_moments (d : ℕ) (s : ℝ) (hs : 0 < s) (hsd : s < d) (K : ℕ) (hK : 2 ≤ K)
    (hKd : 1 ≤ ((d : ℝ) / s - 1) * ((K : ℝ) - 1)) (L B b : ℝ) :
    ∃ T₀ C : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B →
      ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P], MarginalBound L P →
        ∫⁻ X, ENNReal.ofReal (Real.exp (b * (clusterCount s β T K X : ℝ))) ∂P ≤
          ENNReal.ofReal C := by
  have hd : 0 < d := by
    have : (0 : ℝ) < d := hs.trans hsd
    exact_mod_cast this
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  -- the exponent `a`
  set a0 : ℝ := s / d * (1 + 1 / K) with ha0def
  have hDs : 1 < (d : ℝ) / s := by
    have : (d : ℝ) / s - 1 ≥ 0 := by
      by_contra h
      push Not at h
      have hK' : (1 : ℝ) ≤ (K : ℝ) - 1 := by
        have : (2 : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      nlinarith
    rw [lt_div_iff₀ hs]
    linarith
  have hKd' : 1 / (K : ℝ) < (d : ℝ) / s - 1 := by
    have hK' : (1 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [div_lt_iff₀ hK0]
    nlinarith
  have ha0lt : a0 < 1 := by
    rw [ha0def, div_mul_eq_mul_div, div_lt_one hd0]
    have : s * (1 + 1 / (K : ℝ)) < d := by
      have h1 : (1 : ℝ) + 1 / K < (d : ℝ) / s := by linarith
      rwa [lt_div_iff₀ hs, mul_comm] at h1
    exact this
  have ha0pos : 0 < a0 := by positivity
  set a : ℝ := (1 + a0) / 2 with hadef
  have ha1 : a < 1 := by rw [hadef]; linarith
  have ha0' : 0 < a := by rw [hadef]; linarith
  have haa0 : a0 < a := by rw [hadef]; linarith
  have hθ : 1 ≤ (a * d / s - 1) * K := by
    have h1 : 1 + 1 / (K : ℝ) < a * d / s := by
      have : a0 * d / s = 1 + 1 / K := by
        rw [ha0def]; field_simp
      have h2 : a0 * d / s < a * d / s := by gcongr
      linarith
    have h3 : 1 / (K : ℝ) < a * d / s - 1 := by linarith
    rw [div_lt_iff₀ hK0] at h3
    linarith
  -- constants
  set L' : ℝ := max |L| 1 with hL'
  have hL'1 : 1 ≤ L' := le_max_right _ _
  set b' : ℝ := max b 0 with hb'
  set c : ℝ := (2 : ℝ) ^ (s / a) with hc
  set lam : ℝ := Real.exp (b' * c) * L' with hlam
  have hlam0 : 0 < lam := by positivity
  refine ⟨actT d s a B lam, max 1 (Real.exp (actC d K s B lam)), ?_⟩
  intro T hT N β hβ hβB P _ hP
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hC1 : (1 : ℝ) ≤ max 1 (Real.exp (actC d K s B lam)) := le_max_left _ _
  -- trivial cases: no bad labels
  by_cases hbad : N < K ∨ β = 0
  · have hnone : ∀ X : Config d N, clusterCount s β T K X = 0 := by
      intro X
      unfold clusterCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rw [not_lt]
      rcases hbad with h | h
      · have : rowSum s K X i = 0 := by
          unfold rowSum
          refine Finset.sum_eq_zero fun n hn => ?_
          have := (Finset.mem_filter.1 hn).2
          have := n.2
          omega
        rw [this, mul_zero]; linarith
      · rw [h]; simp; linarith
    simp only [hnone, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one]
    simp
  push Not at hbad
  obtain ⟨hNK, hβ0⟩ := hbad
  have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
  have hKN : K ≤ N := hNK
  have hN : 0 < N := by omega
  have hB : 0 < B := lt_of_lt_of_le hβpos hβB
  have hP' : MarginalBound L' P := marginalBound_mono (le_max_left _ _) hP
  set r : ℕ → ℝ := rad s K N a β T with hr
  have hK1 : 1 ≤ K := by omega
  have hcov : ∀ X : Config d N, ∃ 𝒜 : Finset (Finset (Fin N)),
      (𝒜 : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ A ∈ 𝒜, K ≤ A.card ∧ ∀ a ∈ A, ∀ a' ∈ A, torusDist (X a - X a') ≤ 2 * r A.card) ∧
      (clusterCount s β T K X : ℝ) ≤ c * ∑ A ∈ 𝒜, (A.card : ℝ) := by
    intro X
    obtain ⟨𝒜, hd', hA, hcnt⟩ := cover_exists (D := lDist X) (r := r) (K := K) (ρ := a / s) hK1
      (by positivity) (fun n hn => rad_pos (s := s) ha1 hβpos hT0 hN hK1 hn)
      (fun m n hn hnm => rad_rat hs ha0' ha1 hβpos hT0 hN hK1 m n hn hnm)
      (lDist_self X) (lDist_symm X) (lDist_tri X)
    refine ⟨𝒜, hd', hA, ?_⟩
    have h := hcnt (Finset.univ.filter fun i : Fin N => T / 2 < β / N * rowSum s K X i) (by
      intro i hi
      by_contra hno
      have h1 := noQual_rowSum_le hs ha0' ha1 hβpos hT0 hN hK1 X i hno
      have h2 := (Finset.mem_filter.1 hi).2
      linarith)
    unfold clusterCount
    rw [hc, ← one_div_div s a] at *
    simpa using h
  have hrn : ∀ n, 0 ≤ r n := fun n => rad_nonneg ha1 hβpos hT0 n
  have hv : ∀ n (y : Torus d),
      ∫⁻ z, (if torusDist (y - z) ≤ 2 * r n then (1 : ℝ≥0∞) else 0) ∂torusHaar d ≤
        ENNReal.ofReal ((2 * (2 * r n)) ^ d) :=
    fun n y => torusHaar_near_le y (by have := hrn n; positivity)
  have hexp := exp_moment_le (L := L') (by linarith) hP' (K := K) hK1 (r := r)
    (v := fun n => (2 * (2 * r n)) ^ d) (fun n => pow_nonneg (by have := hrn n; positivity) _) hv
    (b := b') (c := c) (le_max_right b 0) (fun X => (clusterCount s β T K X : ℝ)) hcov
  have hact := activity_le (s := s) (d := d) (K := K) (N := N) hs hd ha0' ha1 hθ hKd hK hKN
    hβpos hβB hlam0 hT
  calc ∫⁻ X, ENNReal.ofReal (Real.exp (b * (clusterCount s β T K X : ℝ))) ∂P
      ≤ ∫⁻ X, ENNReal.ofReal (Real.exp (b' * (clusterCount s β T K X : ℝ))) ∂P := by
        refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left b 0) (Nat.cast_nonneg _)
    _ ≤ _ := hexp
    _ ≤ ENNReal.ofReal (Real.exp (actC d K s B lam)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hact)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)

end

end UniformLSI.Lib.Cluster

end
