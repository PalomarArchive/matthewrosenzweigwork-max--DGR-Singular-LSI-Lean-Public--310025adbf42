module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Interfaces
public import RieszPoincare.Providers.SmoothCase.Middle.Population

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middle#weighted-shell-sum` (source L1018–L1028)

* `chiP_le` — the upper half of `χ ≍ (r/R_x)^d` (`eq:middle#cutoff-profile`, L986):
  `χ(x) ≤ 2^d (r/R_x)^d`, from Jordan's inequality `sin(πθ) ≥ 2θ` on `[0, 1/2]`.
* `weightedShellSum : WeightedShellSumStmt` — `∑_i χ_i R_i^σ ≤ C_σ L_{X_N} m_r r^σ` for
  `0 ≤ σ < d - u`: dyadic shells `R_i < 2^{n+1} r`, the ball populations `card_ball_le_Lx`
  (L939–L941), and the geometric series `∑ 2^{n(u-d+σ)}`.
-/

open Finset Real

namespace RieszPoincare.Providers.SmoothCase.MiddleCore

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle

variable {d : ℕ}

lemma tnorm_nonneg (z : UnitAddTorus (Fin d)) : 0 ≤ tnorm z := Real.sqrt_nonneg _

lemma norm_le_tnorm (z : UnitAddTorus (Fin d)) : ‖z‖ ≤ tnorm z := by
  refine (pi_norm_le_iff_of_nonneg (tnorm_nonneg z)).2 fun a => ?_
  rw [← Real.sqrt_sq (norm_nonneg (z a))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => ‖z a‖ ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ a))

lemma norm_circle_le_half (t : UnitAddCircle) : ‖t‖ ≤ 1 / 2 := by
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := t) one_ne_zero
  simpa using this

lemma tnorm_le_sqrt (z : UnitAddTorus (Fin d)) : tnorm z ≤ √(d : ℝ) := by
  unfold tnorm
  refine Real.sqrt_le_sqrt ?_
  calc ∑ a, ‖z a‖ ^ 2 ≤ ∑ _a : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => by
          have h0 := norm_nonneg (z a)
          have h1 := norm_circle_le_half (z a)
          nlinarith
    _ = d := by simp

/-- Jordan: `4 θ² ≤ sin²(π θ)` for `θ = ‖t‖ ∈ [0, 1/2]`. -/
lemma four_sq_le_sin_sq (t : UnitAddCircle) : 4 * ‖t‖ ^ 2 ≤ Real.sin (π * ‖t‖) ^ 2 := by
  have h0 := norm_nonneg t
  have h1 := norm_circle_le_half t
  have hj := Real.mul_le_sin (x := π * ‖t‖) (by positivity) (by nlinarith [Real.pi_pos])
  have h2 : 2 * ‖t‖ ≤ Real.sin (π * ‖t‖) := by
    have : 2 / π * (π * ‖t‖) = 2 * ‖t‖ := by field_simp
    linarith
  nlinarith

/-- **`χ(x) ≤ 2^d (r/R_x)^d`** (upper half of `eq:middle#cutoff-profile`). -/
theorem chiP_le (j : ℕ) (c x : UnitAddTorus (Fin d)) :
    chiP d j c x ≤ 2 ^ d * (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ d := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set T := tnorm (x - c) with hT
  have hT0 : 0 ≤ T := tnorm_nonneg _
  set S := ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 with hS
  have hTS : 4 * T ^ 2 ≤ S := by
    rw [hT, tnorm, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => four_sq_le_sin_sq (x a - c a)
  set y := T * (2 : ℝ) ^ j with hy
  have hy0 : 0 ≤ y := by positivity
  set base := 1 + ((2 : ℝ) ^ j) ^ 2 * S with hbase
  have hb : ((1 + y) / 2) ^ 2 ≤ base := by
    have h1 : 4 * y ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 * S := by
      rw [hy, mul_pow]
      have := mul_le_mul_of_nonneg_left hTS (sq_nonneg ((2 : ℝ) ^ j))
      linarith
    nlinarith
  have hb0 : 0 < base := lt_of_lt_of_le (by positivity) hb
  -- `χ = ((base^{-1/4})²)^d`
  have hχ : chiP d j c x = ((base ^ (-(1 / 4 : ℝ))) ^ 2) ^ d := by
    unfold chiP profH
    rw [← hS, ← hbase]
    have e : -((d : ℝ) / 4) = -(1 / 4 : ℝ) * d := by ring
    rw [e, Real.rpow_mul_natCast hb0.le, ← pow_mul, ← pow_mul, mul_comm]
  have hq : (base ^ (-(1 / 4 : ℝ))) ^ 2 = (√base)⁻¹ := by
    rw [← Real.rpow_mul_natCast hb0.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hb0.le]
    norm_num
  have hsq : (1 + y) / 2 ≤ √base := Real.le_sqrt_of_sq_le hb
  have hle : (√base)⁻¹ ≤ 2 * (r / RX j c x) := by
    have hR : RX j c x = r * (1 + y) := by
      unfold RX; rw [← hr, ← hT, hy, hr]; field_simp
    rw [hR]
    have h1y : 0 < 1 + y := by linarith
    rw [show 2 * (r / (r * (1 + y))) = ((1 + y) / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hsq
  rw [hχ, hq, ← mul_pow]
  exact pow_le_pow_left₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) hle d

lemma r_le_RX (j : ℕ) (c x : UnitAddTorus (Fin d)) : ((2 : ℝ) ^ j)⁻¹ ≤ RX j c x := by
  unfold RX; linarith [tnorm_nonneg (x - c)]

/-- Dyadic shell bound: `(r/R)^a ≤ ∑_{n<M} 1[R < 2^{n+1} r] 2^{-na}` when `r ≤ R < 2^M r`. -/
lemma shell_pointwise {r R a : ℝ} (hr : 0 < r) (hrR : r ≤ R) (ha : 0 ≤ a) {M : ℕ}
    (hM : R < 2 ^ M * r) :
    (r / R) ^ a ≤ ∑ n ∈ Finset.range M,
      (if R < 2 ^ (n + 1) * r then (((2 : ℝ) ^ n)⁻¹) ^ a else 0) := by
  have hex : ∃ n, R < 2 ^ (n + 1) * r := ⟨M, by
    calc R < 2 ^ M * r := hM
      _ ≤ 2 ^ (M + 1) * r := by gcongr <;> norm_num⟩
  classical
  set n₀ := Nat.find hex with hn₀
  have hspec : R < 2 ^ (n₀ + 1) * r := Nat.find_spec hex
  have hlow : 2 ^ n₀ * r ≤ R := by
    rcases Nat.eq_zero_or_pos n₀ with h | h
    · rw [h, pow_zero, one_mul]; exact hrR
    · have := Nat.find_min hex (show n₀ - 1 < n₀ by omega)
      rw [show n₀ - 1 + 1 = n₀ by omega] at this
      exact not_lt.1 this
  have hlt : n₀ < M := by
    by_contra h
    push_neg at h
    have h1 : (2 : ℝ) ^ M * r ≤ 2 ^ n₀ * r := by gcongr; norm_num
    linarith
  have hR0 : 0 < R := lt_of_lt_of_le hr hrR
  have hterm : (r / R) ^ a ≤ (((2 : ℝ) ^ n₀)⁻¹) ^ a := by
    refine Real.rpow_le_rpow (by positivity) ?_ ha
    rw [div_le_iff₀ hR0]
    calc r = ((2 : ℝ) ^ n₀)⁻¹ * (2 ^ n₀ * r) := by field_simp
      _ ≤ ((2 : ℝ) ^ n₀)⁻¹ * R := by gcongr
  refine hterm.trans ?_
  have := Finset.single_le_sum (f := fun n => if R < 2 ^ (n + 1) * r then
      (((2 : ℝ) ^ n)⁻¹) ^ a else 0) (fun n _ => by split_ifs <;> positivity)
    (Finset.mem_range.2 hlt)
  simp only [hspec, if_true] at this
  exact this

/-- **`eq:middle#weighted-shell-sum`** (L1018–L1028). -/
theorem weightedShellSum : WeightedShellSumStmt := by
  intro d hd u σ hu hσ hσd
  set a : ℝ := (d : ℝ) - σ with ha
  have ha0 : 0 ≤ a := by linarith
  have hua : u - a < 0 := by linarith
  set q : ℝ := (2 : ℝ) ^ (u - a) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hua
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 + √(d : ℝ)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 ^ d * (9 ^ d * 2 ^ u * 2 ^ u / (1 - q)), by
    have : 0 < 1 - q := by linarith
    positivity, ?_⟩
  intro N j c X
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set L := Lx d u j X
  have hL1 : 1 ≤ L := one_le_Lx u j X
  set M := j + K
  have hM : ∀ i, RX j c (X i) < 2 ^ M * r := by
    intro i
    have h1 : RX j c (X i) ≤ 1 + √(d : ℝ) := by
      unfold RX; linarith [tnorm_le_sqrt (X i - c)]
    have h2 : (2 : ℝ) ^ M * r = 2 ^ K := by
      rw [hr, show M = K + j by omega, pow_add]; field_simp
    rw [h2]; linarith
  -- pointwise reduction to `(r/R)^a`
  have hpt : ∀ i, chiP d j c (X i) * RX j c (X i) ^ σ ≤
      2 ^ d * r ^ σ * (r / RX j c (X i)) ^ a := by
    intro i
    set R := RX j c (X i)
    have hR0 : 0 < R := lt_of_lt_of_le hr0 (r_le_RX j c (X i))
    have hχ := chiP_le (d := d) j c (X i)
    have hRσ : 0 ≤ R ^ σ := by positivity
    have e : (r / R) ^ d * R ^ σ = r ^ σ * (r / R) ^ a := by
      rw [← Real.rpow_natCast, show ((d : ℕ) : ℝ) = a + σ by rw [ha]; ring,
        Real.rpow_add (by positivity), Real.div_rpow hr0.le hR0.le σ]
      field_simp
    calc chiP d j c (X i) * R ^ σ ≤ 2 ^ d * (r / R) ^ d * R ^ σ :=
          mul_le_mul_of_nonneg_right hχ hRσ
      _ = 2 ^ d * ((r / R) ^ d * R ^ σ) := by ring
      _ = 2 ^ d * r ^ σ * (r / R) ^ a := by rw [e]; ring
  -- shell counting
  have hcount : ∀ n : ℕ, (((univ : Finset (Fin N)).filter
      fun i => RX j c (X i) < 2 ^ (n + 1) * r).card : ℝ) ≤
      9 ^ d * 2 ^ u * L * N * (2 ^ (n + 1) * r) ^ u := by
    intro n
    have hv : r ≤ 2 ^ (n + 1) * r := le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num))
    refine le_trans ?_ (card_ball_le_Lx hu X c hv)
    exact_mod_cast Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt ((norm_le_tnorm _).trans (by unfold RX at hi ⊢; linarith [hr0])) hi
  have hsum : ∑ i, (r / RX j c (X i)) ^ a ≤
      ∑ n ∈ Finset.range M, (((2 : ℝ) ^ n)⁻¹) ^ a *
        (9 ^ d * 2 ^ u * L * N * (2 ^ (n + 1) * r) ^ u) := by
    calc ∑ i, (r / RX j c (X i)) ^ a
        ≤ ∑ i, ∑ n ∈ Finset.range M, (if RX j c (X i) < 2 ^ (n + 1) * r then
            (((2 : ℝ) ^ n)⁻¹) ^ a else 0) :=
          Finset.sum_le_sum fun i _ =>
            shell_pointwise hr0 (r_le_RX j c (X i)) ha0 (hM i)
      _ = ∑ n ∈ Finset.range M, ∑ i, (if RX j c (X i) < 2 ^ (n + 1) * r then
            (((2 : ℝ) ^ n)⁻¹) ^ a else 0) := Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
          exact mul_le_mul_of_nonneg_left (hcount n) (by positivity)
  -- geometric series
  have hgeom : ∀ n : ℕ, (((2 : ℝ) ^ n)⁻¹) ^ a * (2 ^ (n + 1) * r) ^ u =
      2 ^ u * r ^ u * q ^ n := by
    intro n
    have e1 : ((2 : ℝ) ^ n) ^ u = (2 : ℝ) ^ ((n : ℝ) * u) :=
      (Real.rpow_natCast_mul (by norm_num) n u).symm
    have e2 : ((2 : ℝ) ^ n) ^ a = (2 : ℝ) ^ ((n : ℝ) * a) :=
      (Real.rpow_natCast_mul (by norm_num) n a).symm
    have e3 : q ^ n = (2 : ℝ) ^ ((n : ℝ) * u) / (2 : ℝ) ^ ((n : ℝ) * a) := by
      rw [hq, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    rw [Real.inv_rpow (by positivity), e2, Real.mul_rpow (by positivity) hr0.le, pow_succ,
      Real.mul_rpow (by positivity) (by norm_num), e1, e3]
    have : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * a) := by positivity
    field_simp
  have h1q : 0 < 1 - q := by linarith
  have hgs : ∑ n ∈ Finset.range M, q ^ n ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne M]
    have e : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
      rw [← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le M]) h1q.le
  have hfin : ∑ n ∈ Finset.range M, (((2 : ℝ) ^ n)⁻¹) ^ a *
      (9 ^ d * 2 ^ u * L * N * (2 ^ (n + 1) * r) ^ u) =
      9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) * ∑ n ∈ Finset.range M, q ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    calc (((2 : ℝ) ^ n)⁻¹) ^ a * (9 ^ d * 2 ^ u * L * N * (2 ^ (n + 1) * r) ^ u)
        = 9 ^ d * 2 ^ u * L * N * ((((2 : ℝ) ^ n)⁻¹) ^ a * (2 ^ (n + 1) * r) ^ u) := by ring
      _ = _ := by rw [hgeom n]; ring
  have hK0 : 0 ≤ 9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) := by
    have : (0 : ℝ) ≤ L := by linarith
    positivity
  have hmain : ∑ i, (r / RX j c (X i)) ^ a ≤
      9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) * (1 / (1 - q)) :=
    (hsum.trans (le_of_eq hfin)).trans (mul_le_mul_of_nonneg_left hgs hK0)
  calc ∑ i, chiP d j c (X i) * RX j c (X i) ^ σ
      ≤ ∑ i, 2 ^ d * r ^ σ * (r / RX j c (X i)) ^ a := Finset.sum_le_sum fun i _ => hpt i
    _ = 2 ^ d * r ^ σ * ∑ i, (r / RX j c (X i)) ^ a := by rw [Finset.mul_sum]
    _ ≤ 2 ^ d * r ^ σ * (9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) * (1 / (1 - q))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 2 ^ d * (9 ^ d * 2 ^ u * 2 ^ u / (1 - q)) * L * mr N u j * r ^ σ := by
        unfold mr; rw [← hr]; field_simp

end RieszPoincare.Providers.SmoothCase.MiddleCore
