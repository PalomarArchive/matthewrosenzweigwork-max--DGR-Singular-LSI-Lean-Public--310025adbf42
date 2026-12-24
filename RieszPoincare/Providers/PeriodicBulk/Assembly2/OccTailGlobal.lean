module

/-
`prop:periodic-bulk#occupation-tail`, global part (App. A, L4384–L4390): `P(𝒢_N^c) = o(1)`.

> Choose `K ≥ 2eD₀`. For `r > N^{-1/(2u)}` this probability is at most `2^{-K√N}`. At other
> scales it is at most `N^{-M(d-u)/(2u)}`. The total number of retained cubes is at most
> `C N^{d/s}`, which gives the first assertion upon choosing `M`.

INTERNAL PROVIDER STATEMENT, with an explicit rate (stronger than `o(1)`):
`occupation_tail_rate`: if `0 < u < d`, `K > 0`, `K ≥ 2eD₀` and `(d-u)(M+1) > d + u/2`, then for
every `N ≥ 1`, every grid depth `J` and every `0 ≤ β ≤ B`, `q` as in `tagLaw_le_smul`,
`P(𝒢_N^c) ≤ (KN)^{-1/2} / (1 - 2^{-γ})`, `γ = (d-u)(M+1) - d - u/2 > 0`.

PROOF-ROUTE DEVIATION (bookkeeping only): instead of splitting the scales at `N^{-1/(2u)}` and
counting `C N^{d/s}` cubes, each level `j` is bounded by
`2^{jd} binom(N,k+1)(D₀ 2^{-jd})^{k+1} ≤ 2^{jd} (2^{-j(d-u)})^{M+1} min(1, 1/(KN2^{-ju}))
 ≤ (KN)^{-1/2} 2^{-jγ}` and summed geometrically; this uses the same inputs
(`prob_count_gt_le`, `occupation_tail_binomial`, `K ≥ 2eD₀`, `k(r) ≥ max(M, K N r^u)`), does not
need the relation between `J` and `N`, and gives the uniform rate `O(N^{-1/2})`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OccTail
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.Field
public import RieszPoincare.Providers.Planar.OccupationTail

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly2

open MeasureTheory Finset
open scoped ENNReal

/-- **Per-level bound** (pure arithmetic). -/
lemma level_bound (d : ℕ) {u K D₀ : ℝ} (hud : u < d) (hK : 0 < K) (hD₀ : 0 ≤ D₀)
    (hKD : 2 * Real.exp 1 * D₀ ≤ K) (M N k j : ℕ) (hN : 0 < N) (hkM : M ≤ k)
    (hkK : K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ k) :
    ((2 : ℝ) ^ j) ^ d * ((N.choose (k + 1) : ℝ) * (D₀ * (((2 : ℝ) ^ j)⁻¹) ^ d) ^ (k + 1)) ≤
      (K * N) ^ (-(1 / 2 : ℝ)) *
        ((2 : ℝ) ^ (-((d - u) * (M + 1) - d - u / 2))) ^ j := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hKN : 0 < K * N := mul_pos hK hNr
  have hdu : (0 : ℝ) ≤ d - u := by linarith
  set ρ : ℝ := r ^ ((d : ℝ) - u) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hr0.le hr1 hdu
  -- binomial step
  have h1 : (N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1) ≤
      (Real.exp 1 * D₀ * ρ / K) ^ (k + 1) := by
    have := RieszPoincare.Providers.Planar.occupation_tail_binomial N (k + 1) (Nat.succ_pos k) D₀ r
      d u K hD₀ hr0 hK (by push_cast; linarith)
    simpa [Real.rpow_natCast] using this
  have h2 : Real.exp 1 * D₀ * ρ / K ≤ ρ * (1 / 2) := by
    rw [div_le_iff₀ hK]
    nlinarith
  have h3 : (ρ * (1 / 2)) ^ (k + 1) ≤ ρ ^ (M + 1) * (1 / 2) ^ (k + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (by positivity)
  -- `(1/2)^{k+1} ≤ (K N r^u)^{-1/2}`
  have hx1 : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx2 : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 / (K * N * r ^ u) := by
    have hpos : 0 < K * N * r ^ u := by positivity
    rw [le_div_iff₀ hpos]
    have hk2 : ((k : ℝ) + 1) ≤ 2 ^ (k + 1) := by
      have := Nat.lt_two_pow_self (n := k + 1); exact_mod_cast this.le
    calc ((1 : ℝ) / 2) ^ (k + 1) * (K * N * r ^ u) ≤ ((1 : ℝ) / 2) ^ (k + 1) * (k + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((1 : ℝ) / 2) ^ (k + 1) * 2 ^ (k + 1) := mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have h4 : ((1 : ℝ) / 2) ^ (k + 1) ≤ (K * N) ^ (-(1 / 2 : ℝ)) * r ^ (-(u / 2)) := by
    have hsq : (((1 : ℝ) / 2) ^ (k + 1)) ^ 2 ≤ 1 / (K * N * r ^ u) := by
      rw [sq]; exact (mul_le_of_le_one_right (by positivity) hx1).trans hx2
    have := Real.le_sqrt' (x := ((1 : ℝ) / 2) ^ (k + 1)) (y := 1 / (K * N * r ^ u))
      (by positivity)
    refine (this.2 hsq).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
      Real.mul_rpow hKN.le (by positivity), ← Real.rpow_mul hr0.le, Real.rpow_neg hKN.le,
      Real.rpow_neg hr0.le, mul_inv]
    ring_nf
  -- exponent bookkeeping
  have h5 : ((2 : ℝ) ^ j) ^ d * ρ ^ (M + 1) * r ^ (-(u / 2)) =
      ((2 : ℝ) ^ (-((d - u) * (M + 1) - d - u / 2))) ^ j := by
    have e1 : ((2 : ℝ) ^ j) ^ d = r ^ (-(d : ℝ)) := by
      rw [hr, inv_rpow_neg (by positivity), Real.rpow_natCast]
    have e2 : ρ ^ (M + 1) = r ^ (((d : ℝ) - u) * (M + 1)) := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; push_cast; ring_nf
    rw [e1, e2, ← Real.rpow_add hr0, ← Real.rpow_add hr0, hr, Real.inv_rpow (by positivity),
      two_pow_rpow, ← inv_pow, Real.rpow_neg (by norm_num)]
    ring_nf
  calc ((2 : ℝ) ^ j) ^ d * ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1))
      ≤ ((2 : ℝ) ^ j) ^ d * (ρ ^ (M + 1) * ((K * N) ^ (-(1 / 2 : ℝ)) * r ^ (-(u / 2)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 _).trans (h3.trans ?_))
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (K * N) ^ (-(1 / 2 : ℝ)) * (((2 : ℝ) ^ j) ^ d * ρ ^ (M + 1) * r ^ (-(u / 2))) := by ring
    _ = _ := by rw [h5]


/-- Level-`j` circle indices lie in `[1, 2^j]`. -/
lemma circIdx_mem_Icc (j : ℕ) (θ : UnitAddCircle) : circIdx j θ ∈ Finset.Icc (1 : ℤ) (2 ^ j) := by
  obtain ⟨h0, h1⟩ := circRep_mem θ
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [Finset.mem_Icc]
  constructor
  · exact Int.one_le_ceil_iff.2 (mul_pos h2 h0)
  · refine Int.ceil_le.2 ?_
    push_cast
    nlinarith

lemma card_cellBox (d j : ℕ) :
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (1 : ℤ) (2 ^ j)).card = (2 ^ j) ^ d := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc,
    add_sub_cancel_right]
  congr 1

variable {d N : ℕ}

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (hg : ∀ x, g (-x) = g x)
  (hgi : Integrable g (volume : Measure (UnitAddTorus (Fin d)))) (c : ℝ) (hc : 0 ≤ c)
  (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (qh : ℝ) (hqh : ∀ x, q x ≤ qh)
  (hq1 : ∫ x, q x = 1) (Kq : ℝ) (hKq : ∀ y, ∫ x, (g (x - y) + c) * q x ≤ Kq)
  (B β : ℝ) (hβ : 0 ≤ β) (hβB : β ≤ B)

include hgm hg hgi hc hgl hqm hq0 hqh hq1 hKq hβ hβB in
/-- **`prop:periodic-bulk#occupation-tail`** (L4370–L4390), with an explicit uniform rate:
for `0 < u < d`, `K > 0`, `K ≥ 2eD₀` (`D₀ = q₊ e^{Bc} e^{BK_q}`) and `(d-u)(M+1) > d + u/2`,
every `N ≥ 1`, grid depth `J` and `0 ≤ β ≤ B`:
`P(𝒢_N^c) ≤ (KN)^{-1/2} / (1 - 2^{-γ})`, `γ = (d-u)(M+1) - d - u/2`. -/
theorem occupation_tail_rate {u : ℝ} (hud : u < d) {K : ℝ} (hK : 0 < K)
    (hKD : 2 * Real.exp 1 * (qh * Real.exp (B * c) * Real.exp (B * Kq)) ≤ K) {M : ℕ}
    (hM : (d : ℝ) + u / 2 < (d - u) * (M + 1)) (hN : 0 < N) (J : ℕ) :
    CanonicalLaw (N := N) g q β {X | ¬ torusAdm d J K M N u N X} ≤
      ENNReal.ofReal ((K * N) ^ (-(1 / 2 : ℝ)) /
        (1 - (2 : ℝ) ^ (-((d - u) * (M + 1) - d - u / 2)))) := by
  classical
  set D₀ := qh * Real.exp (B * c) * Real.exp (B * Kq) with hD₀def
  have hqh0 : 0 ≤ qh := (hq0 0).trans (hqh 0)
  have hD₀ : 0 ≤ D₀ := by positivity
  set γ : ℝ := (d - u) * (M + 1) - d - u / 2 with hγ
  have hγ0 : 0 < γ := by linarith
  have hρ0 : 0 < (2 : ℝ) ^ (-γ) := by positivity
  have hρ1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set box : ℕ → Finset (Fin d → ℤ) := fun j => Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) (2 ^ j)
  set cell : ℕ → (Fin d → ℤ) → Set (UnitAddTorus (Fin d)) := fun j κ => torusIdx d j ⁻¹' {κ}
  have hcell : ∀ j κ, MeasurableSet (cell j κ) := fun j κ =>
    measurable_torusIdx d j (measurableSet_singleton κ)
  -- the complement of `𝒢_N` is covered by the over-occupied cells
  have hsub : {X : Configuration d N | ¬ torusAdm d J K M N u N X} ⊆
      ⋃ j ∈ range (J + 1), ⋃ κ ∈ box j,
        {X | torusCap K M N u j < (Finset.univ.filter fun l => X l ∈ cell j κ).card} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, torusAdm, occAdm, not_forall, not_le] at hX
    obtain ⟨j, hj, κ, hκ⟩ := hX
    have hcount : cellCount (torusIdx d) j X κ = (Finset.univ.filter fun l => X l ∈ cell j κ).card := by
      unfold cellCount; rw [card_filter]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : torusIdx d j (X l) = κ <;> simp [cell, h]
    rw [hcount] at hκ
    obtain ⟨l, hl⟩ : (Finset.univ.filter fun l => X l ∈ cell j κ).Nonempty :=
      Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hκ)
    have hlκ : torusIdx d j (X l) = κ := (mem_filter.1 hl).2
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_range]
    refine ⟨j, by omega, κ, ?_, hκ⟩
    rw [← hlκ]
    exact Fintype.mem_piFinset.2 fun k => circIdx_mem_Icc j _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hlev : ∀ j ∈ range (J + 1), ∑ κ ∈ box j, CanonicalLaw (N := N) g q β
      {X | torusCap K M N u j < (Finset.univ.filter fun l => X l ∈ cell j κ).card} ≤
      ENNReal.ofReal ((K * N) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ j) := by
    intro j _
    set k := torusCap K M N u j
    set r : ℝ := ((2 : ℝ) ^ j)⁻¹
    have hone : ∀ κ, CanonicalLaw (N := N) g q β
        {X | k < (Finset.univ.filter fun l => X l ∈ cell j κ).card} ≤
        ENNReal.ofReal ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1)) := by
      intro κ
      refine (prob_count_gt_le g q hgm hg hgi c hc hgl hqm hq0 qh hqh hq1 Kq hKq B β hβ hβB
        (cell j κ) (hcell j κ) k).trans ?_
      have e : ENNReal.ofReal ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1)) =
          (N.choose (k + 1) : ℝ≥0∞) * (ENNReal.ofReal D₀ * ENNReal.ofReal (r ^ d)) ^ (k + 1) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow
          (by positivity), ENNReal.ofReal_mul hD₀]
      rw [e]
      gcongr
      exact volume_torusIdx_le d j κ
    calc ∑ κ ∈ box j, CanonicalLaw (N := N) g q β
          {X | k < (Finset.univ.filter fun l => X l ∈ cell j κ).card}
        ≤ ∑ _κ ∈ box j, ENNReal.ofReal ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1)) :=
          sum_le_sum fun κ _ => hone κ
      _ = ENNReal.ofReal (((2 : ℝ) ^ j) ^ d * ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1))) := by
          rw [sum_const, card_cellBox, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          push_cast; rfl
      _ ≤ _ := ENNReal.ofReal_le_ofReal (level_bound d hud hK hD₀ hKD M N k j hN
          (le_max_left _ _) (torusCap_ge K M N u j))
  refine (sum_le_sum fun j _ => measure_biUnion_finset_le _ _).trans ((sum_le_sum hlev).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sum, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J + 1) hρ0.le hρ1
  rw [Finset.range_eq_Ico]
  refine this.trans (le_of_eq ?_)
  rw [pow_zero, one_div]

end RieszPoincare.Providers.PeriodicBulk.Assembly2
