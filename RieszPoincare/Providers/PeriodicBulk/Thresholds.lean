module

/-
Threshold bounds for the torus occupation limits (App. A, L4421–L4438 and L4446–L4466:
"once `K` and then `N` are sufficiently large"), with `k_j = torusCap K M N u j ≥ K N 2^{-ju}`:

* `torusCap_ge`: `K N 2^{-ju} ≤ k_j`;
* `forbidden_geom_le`: `∑_{j ≤ J} (N/k_j) Q 2^{-jd} ≤ (Q/K) / (1 - 2^{-(d-u)})` (`u < d`);
* `sat_geom_le`: if `N' ≤ t K N` then `∑_{j ≤ J, k_j ≤ N'} Q 2^{-jd} ≤ 2 Q t^{d/u}`;
* `torus_thresholds`: under the explicit "K large, then N large" conditions
  `4 (Q/K)/(1 - 2^{-(d-u)}) ≤ e^{-BΓ}`, `32 Q (2/K)^{d/u} ≤ e^{-BΓ}`, `16 B Γ ≤ N e^{-BΓ}`,
  for every `0 ≤ β ≤ B` and `a = β/N` the premises `hz₀`, `hsmall` of `torus_diagonal` hold, and
  `z_* / 2 ≤ z₀(a)` with `z_* = e^{-BΓ}`;
* `torus_thresholds_eventually`: such `K` (resp. `N`) exist, for all large `K` (resp. `N`).
-/
public import RieszPoincare.Providers.PeriodicBulk.TorusDiagonal
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open Finset Filter Topology

/-- `K N 2^{-ju} ≤ k_j`. -/
lemma torusCap_ge (K : ℝ) (M N : ℕ) (u : ℝ) (j : ℕ) :
    K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ torusCap K M N u j := by
  unfold torusCap
  calc K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ (⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast le_max_right _ _

/-- `y_j^e = (2^{-e})^j` for `y_j = 2^{-j}`. -/
lemma inv_two_pow_rpow (j : ℕ) (e : ℝ) :
    (((2 : ℝ) ^ j)⁻¹) ^ e = (((2 : ℝ) ^ e)⁻¹) ^ j := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num), inv_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_comm]

/-- **Forbidden-mass sum** (L4421–L4432): `∑_{j ≤ J} (N/k_j) Q 2^{-jd} ≤ (Q/K)/(1 - 2^{-(d-u)})`. -/
lemma forbidden_geom_le (d : ℕ) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N) (u : ℝ)
    (hud : u < d) (Q : ℝ) (hQ : 0 ≤ Q) (J : ℕ) :
    ∑ j ∈ range (J + 1), (N : ℝ) / torusCap K M N u j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ≤
      Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹) := by
  set r : ℝ := ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ j ∈ range (J + 1),
      (N : ℝ) / torusCap K M N u j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ≤ Q / K * r ^ j := by
    intro j _
    set y : ℝ := ((2 : ℝ) ^ j)⁻¹ with hy
    have hy0 : 0 < y := by positivity
    have hyu : 0 < y ^ u := Real.rpow_pos_of_pos hy0 u
    have hk := torusCap_ge K M N u j
    have hkpos : 0 < K * N * y ^ u := by positivity
    have h1 : (N : ℝ) / torusCap K M N u j ≤ 1 / (K * y ^ u) := by
      rw [div_le_div_iff₀ (hkpos.trans_le hk) (by positivity)]
      nlinarith
    have hyd : y ^ d = y ^ u * y ^ ((d : ℝ) - u) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hy0]; ring_nf
    have hyr : y ^ ((d : ℝ) - u) = r ^ j := by rw [hy, inv_two_pow_rpow]
    calc (N : ℝ) / torusCap K M N u j * (Q * y ^ d) ≤ 1 / (K * y ^ u) * (Q * y ^ d) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Q / K * r ^ j := by
          rw [hyd, ← hyr]; field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, div_eq_mul_inv (Q / K)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hQ hK.le)
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J + 1) hr0 hr1
  rw [Finset.range_eq_Ico]
  simpa [div_eq_mul_inv] using this

/-- **Saturated-cell sum** (L4446–L4454): if `N' ≤ t K N`, the levels with `k_j ≤ N'` have
`2^{-ju} ≤ t`, and `∑_{j ≤ J, k_j ≤ N'} Q 2^{-jd} ≤ 2 Q t^{d/u}`. -/
lemma sat_geom_le (d : ℕ) (hd : 1 ≤ d) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N) (u : ℝ)
    (hu : 0 < u) (Q : ℝ) (hQ : 0 ≤ Q) (J N' : ℕ) (t : ℝ) (ht : (N' : ℝ) ≤ t * (K * N)) :
    ∑ j ∈ (range (J + 1)).filter (fun j => torusCap K M N u j ≤ N'),
        Q * ((2 : ℝ) ^ j)⁻¹ ^ d ≤ 2 * Q * t ^ ((d : ℝ) / u) := by
  set S := (range (J + 1)).filter (fun j => torusCap K M N u j ≤ N')
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- every level in `S` has `2^{-j} ≤ t^{1/u}`
  have hlev : ∀ j ∈ S, ((2 : ℝ) ^ j)⁻¹ ^ d ≤ t ^ ((d : ℝ) / u) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    set y : ℝ := ((2 : ℝ) ^ j)⁻¹
    have hy0 : 0 < y := by positivity
    have hk := torusCap_ge K M N u j
    have h1 : K * N * y ^ u ≤ t * (K * N) :=
      hk.trans ((by exact_mod_cast hj' : (torusCap K M N u j : ℝ) ≤ N').trans ht)
    have hKN : 0 < K * N := by positivity
    have h2 : y ^ u ≤ t := by nlinarith [Real.rpow_pos_of_pos hy0 u]
    have ht0 : 0 ≤ t := (Real.rpow_pos_of_pos hy0 u).le.trans h2
    have h3 : y ≤ t ^ (1 / u) := by
      have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hy0 u).le h2 (by positivity : 0 ≤ 1 / u)
      rwa [← Real.rpow_mul hy0.le, mul_one_div_cancel hu.ne', Real.rpow_one] at this
    calc y ^ d ≤ (t ^ (1 / u)) ^ d := pow_le_pow_left₀ hy0.le h3 d
      _ = t ^ ((d : ℝ) / u) := by
          rw [← Real.rpow_mul_natCast ht0]; ring_nf
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    have : 0 ≤ t ^ ((d : ℝ) / u) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · positivity
      · exfalso
        have : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
        nlinarith [mul_pos hK hNr]
    positivity
  set j₀ := S.min' hS
  have hj₀ : j₀ ∈ S := S.min'_mem hS
  set r : ℝ := ((2 : ℝ) ^ d)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd)
  have hpow : ∀ j, ((2 : ℝ) ^ j)⁻¹ ^ d = r ^ j := by
    intro j; rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hsub : S ⊆ Ico j₀ (J + 1) := by
    intro j hj
    have := S.min'_le j hj
    have hjJ := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    exact Finset.mem_Ico.2 ⟨this, hjJ⟩
  calc ∑ j ∈ S, Q * ((2 : ℝ) ^ j)⁻¹ ^ d = Q * ∑ j ∈ S, r ^ j := by
        rw [Finset.mul_sum]; simp_rw [hpow]
    _ ≤ Q * ∑ j ∈ Ico j₀ (J + 1), r ^ j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun j _ _ => pow_nonneg hr0 j) hQ
    _ ≤ Q * (r ^ j₀ / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 (by linarith)) hQ
    _ ≤ Q * (2 * r ^ j₀) := by
        refine mul_le_mul_of_nonneg_left ?_ hQ
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hr0 j₀]
    _ ≤ 2 * Q * t ^ ((d : ℝ) / u) := by
        rw [← hpow]
        nlinarith [hlev j₀ hj₀]

/-- **Numeric thresholds** ("`K` and then `N` sufficiently large", L4438 and L4466): under
explicit lower bounds on `K` and `N`, for all `0 ≤ β ≤ B` and `a = β/N`,
`z_*/2 ≤ z₀(a) = e^{-aNΓ} - ∑_j (N/k_j) Q 2^{-jd}` and `4 (aΓ + ∑_{k_j ≤ N} Q 2^{-jd}) ≤ z_*/2`,
where `z_* = e^{-BΓ}`. -/
lemma torus_thresholds (d : ℕ) (hd : 1 ≤ d) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N)
    (u : ℝ) (hu : 0 < u) (hud : u < d) (Q : ℝ) (hQ : 0 ≤ Q) (J : ℕ) (Γ B β : ℝ) (hΓ : 0 ≤ Γ)
    (hβB : β ≤ B)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ Real.exp (-(B * Γ)))
    (hK2 : 32 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * Γ)))
    (hN1 : 16 * B * Γ ≤ N * Real.exp (-(B * Γ))) :
    Real.exp (-(B * Γ)) / 2 ≤ Real.exp (-(β / N) * N * Γ) -
        ∑ j ∈ range (J + 1), (N : ℝ) / torusCap K M N u j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ∧
      4 * (β / N * Γ + ∑ j ∈ (range (J + 1)).filter (fun j => torusCap K M N u j ≤ N),
        Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ≤ Real.exp (-(B * Γ)) / 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set e := Real.exp (-(B * Γ))
  have he : 0 < e := Real.exp_pos _
  have e1 : e ≤ Real.exp (-(β / N) * N * Γ) := by
    apply Real.exp_le_exp.2
    rw [neg_mul, neg_mul, div_mul_cancel₀ β hNr.ne', neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hβB hΓ
  have e2 := forbidden_geom_le d K hK M N hN u hud Q hQ J
  have e3 := sat_geom_le d hd K hK M N hN u hu Q hQ J N (2 / K)
    (by rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK.ne']; linarith)
  have e4 : β / N * Γ ≤ B * Γ / N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβB hΓ) hNr.le
  have e5 : 4 * (B * Γ / N) ≤ e / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hNr (by norm_num)]; linarith
  constructor <;> linarith

/-- The `K`-thresholds of `torus_thresholds` hold for all large `K`. -/
lemma torus_K_eventually (d : ℕ) (u : ℝ) (hu : 0 < u) (hud : u < d) (Q e : ℝ) (he : 0 < e) :
    ∀ᶠ K : ℝ in atTop, 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ e ∧
      32 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ e := by
  have hdu : 0 < (d : ℝ) / u := div_pos (hu.trans hud) hu
  have h1 : Tendsto (fun K : ℝ => 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹))) atTop (𝓝 0) := by
    have : Tendsto (fun K : ℝ => Q / K) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (this.div_const (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)).const_mul 4
  have h2 : Tendsto (fun K : ℝ => 32 * Q * (2 / K) ^ ((d : ℝ) / u)) atTop (𝓝 0) := by
    have hK : Tendsto (fun K : ℝ => 2 ^ ((d : ℝ) / u) * K ^ (-((d : ℝ) / u))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hdu).const_mul (2 ^ ((d : ℝ) / u))
    have heq : ∀ᶠ K : ℝ in atTop, 2 ^ ((d : ℝ) / u) * K ^ (-((d : ℝ) / u)) =
        (2 / K) ^ ((d : ℝ) / u) := by
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [Real.div_rpow (by norm_num) hK.le, Real.rpow_neg hK.le]
      exact (div_eq_mul_inv _ _).symm
    simpa using (hK.congr' heq).const_mul (32 * Q)
  filter_upwards [h1.eventually (ge_mem_nhds he), h2.eventually (ge_mem_nhds he)] with K hK1 hK2
  exact ⟨hK1, hK2⟩

/-- The `N`-threshold of `torus_thresholds` holds for all large `N`. -/
lemma torus_N_eventually (B Γ e : ℝ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, 16 * B * Γ ≤ N * e := by
  have : Tendsto (fun N : ℕ => (N : ℝ) * e) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const he
  exact this.eventually_ge_atTop _

end RieszPoincare.Providers.PeriodicBulk
