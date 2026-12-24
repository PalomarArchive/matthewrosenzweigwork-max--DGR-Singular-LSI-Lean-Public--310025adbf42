module

public import RieszPoincare.Providers.SmoothCase.MicroDilute.Field

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#exterior-field` (source L1458–L1472)

INTERNAL PROVIDER STATEMENT (proof of the interface `MicroLevel.ExteriorFieldStmt`).

> The near exterior therefore contributes at most `C D^{s+1}/(N ℓ^s)` ... For sites outside `U_T`
> sum `|∇g| ≤ C v^{-s-1}` on dyadic shells of radius `v ≥ c_d ℓ`. Since `u - s < 1`,
> multiplication by `diam(J_w)` gives `osc_{J_w} V^far_ext ≤ C((Nℓ^s)^{-1} + ℓ^{u-s}) = C D/(Nℓ^s)`.

* `far_shell_bound`: `∑_{k : ‖X_k - c‖ > C_U ℓ/2} ‖X_k - c‖^{-(s+1)} ≤ C ℓ^{-(s+1)} (1 + N ℓ^u)`
  from the exterior caps of the levels `≤ i` (`ℓ = 2^{-i}`), by dyadic shells.
* `exteriorField : ExteriorFieldStmt`. Route: the near part is bounded termwise in absolute value
  (`|g| ≤ C_g(1 + δ^{-s})`, at most `C D` near exterior labels); the far part by the mean value
  theorem (`Kernel.gLift_sub_le`) and `far_shell_bound`. No largeness of `N` is needed (`N₀ = 0`).
-/

open MeasureTheory Finset
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly RieszPoincare.Providers.PeriodicBulk.Assembly3
  RieszPoincare.Providers.PeriodicBulk.Assembly4 RieszPoincare.Providers.PeriodicBulk.Assembly5
  RieszPoincare.Providers.SmoothCase.MicroLevel

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

variable {d N : ℕ}

/-- Dyadic-shell bound for the far exterior sites. -/
lemma far_shell_bound {s u K : ℝ} {M : ℕ} (hs : 0 < s) (hu : 0 < u) (hus : u - (s + 1) < 0)
    (hK : 0 ≤ K) {C_U : ℝ} (hCU : 5 ≤ C_U) (X : Configuration d N) (c : UnitAddTorus (Fin d))
    (ρ : ℝ) (i : ℕ) (hρ : ρ ≤ C_U * ((2 : ℝ) ^ i)⁻¹ / 2)
    (hcap : ∀ n ≤ i, ∀ κ : Fin d → ℤ,
      (by classical exact (univ.filter fun k => ρ < ‖X k - c‖ ∧ torusIdx d n (X k) = κ).card)
        ≤ torusCap K M N u n) :
    ∑ k ∈ univ.filter (fun k => C_U * ((2 : ℝ) ^ i)⁻¹ / 2 < ‖X k - c‖), ‖X k - c‖ ^ (-(s + 1)) ≤
      (2 * (1 + C_U) + 2) ^ d * (C_U / 2) ^ (-(s + 1)) *
        (2 * ((M : ℝ) + 1) + K / (1 - (2 : ℝ) ^ (u - (s + 1)))) *
        (((2 : ℝ) ^ i)⁻¹) ^ (-(s + 1)) * (1 + N * (((2 : ℝ) ^ i)⁻¹) ^ u) := by
  classical
  set ℓ : ℝ := ((2 : ℝ) ^ i)⁻¹ with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set r₀ : ℝ := C_U * ℓ / 2 with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  set p : ℝ := s + 1 with hp
  have hp0 : 0 ≤ p := by linarith
  set ε₂ : ℝ := (2 : ℝ) ^ (u - p) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₂1 : ε₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hus
  set ε₁ : ℝ := (2 : ℝ) ^ (-p) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁h : ε₁ ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at this
    simpa [hε₁] using this
  set Cf : ℝ := (2 * (1 + C_U) + 2) ^ d with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set S := univ.filter (fun k => r₀ < ‖X k - c‖) with hS
  have hi2 : (2 : ℝ) ^ i * ℓ = 1 := by rw [hℓ]; field_simp
  -- the shells
  have h1 := shell_sum_le S (fun k => ‖X k - c‖) hr₀0 hp0 i (fun k hk => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨hk, (norm_torus_le_half _).trans ?_⟩
    have : (2 : ℝ) ^ (i + 1) * r₀ = C_U := by
      rw [hr₀, pow_succ]
      calc (2 : ℝ) ^ i * 2 * (C_U * ℓ / 2) = C_U * ((2 : ℝ) ^ i * ℓ) := by ring
        _ = C_U := by rw [hi2, mul_one]
    rw [this]; linarith)
  -- each shell
  have hterm : ∀ m ∈ range (i + 1),
      ((S.filter fun k => ‖X k - c‖ ≤ 2 ^ (m + 1) * r₀).card : ℝ) * (2 ^ m * r₀) ^ (-p) ≤
        Cf * r₀ ^ (-p) * (((M : ℝ) + 1) * (1 / 2) ^ m + K * N * ℓ ^ u * ε₂ ^ m) := by
    intro m hm
    have hmi : m ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have h2m : (2 : ℝ) ^ m * ℓ = ((2 : ℝ) ^ (i - m))⁻¹ := by
      have e : (2 : ℝ) ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← pow_add, Nat.add_sub_cancel' hmi]
      rw [hℓ, e]; field_simp
    -- the count
    have hcnt : ((S.filter fun k => ‖X k - c‖ ≤ 2 ^ (m + 1) * r₀).card : ℝ) ≤
        Cf * ((M : ℝ) + 1 + K * N * ((2 : ℝ) ^ m * ℓ) ^ u) := by
      have hsub : (S.filter fun k => ‖X k - c‖ ≤ 2 ^ (m + 1) * r₀) ⊆
          univ.filter fun k => ρ < ‖X k - c‖ ∧ ‖X k - c‖ ≤ 2 ^ (m + 1) * r₀ := by
        intro k hk
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨lt_of_le_of_lt (hρ.trans (le_of_eq rfl)) hk.1, hk.2⟩
      have hv : (2 : ℝ) ^ (m + 1) * r₀ ≤ C_U * ((2 : ℝ) ^ (i - m))⁻¹ := by
        rw [← h2m, hr₀, pow_succ]; apply le_of_eq; ring
      have hball := card_ext_ball_le (i - m) X c c ρ (v := 2 ^ (m + 1) * r₀) (R := C_U)
        (by positivity) (by linarith) hv (hcap (i - m) (Nat.sub_le i m))
      have hcapb := torusCap_le K hK M N u (i - m)
      rw [← h2m] at hcapb
      calc ((S.filter fun k => ‖X k - c‖ ≤ 2 ^ (m + 1) * r₀).card : ℝ)
          ≤ ((univ.filter fun k => ρ < ‖X k - c‖ ∧ ‖X k - c‖ ≤ 2 ^ (m + 1) * r₀).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ Cf * (torusCap K M N u (i - m) : ℝ) := hball
        _ ≤ Cf * ((M : ℝ) + 1 + K * N * ((2 : ℝ) ^ m * ℓ) ^ u) :=
            mul_le_mul_of_nonneg_left hcapb hCf0
    have hpw : ((2 : ℝ) ^ m * r₀) ^ (-p) = ε₁ ^ m * r₀ ^ (-p) := by
      rw [Real.mul_rpow (by positivity) hr₀0.le, two_pow_rpow]
    have hpu : ((2 : ℝ) ^ m * ℓ) ^ u = ((2 : ℝ) ^ u) ^ m * ℓ ^ u := by
      rw [Real.mul_rpow (by positivity) hℓ0.le, two_pow_rpow]
    have hεε : ((2 : ℝ) ^ u) ^ m * ε₁ ^ m = ε₂ ^ m := by
      rw [← mul_pow, hε₁, hε₂, ← Real.rpow_add (by norm_num)]; ring_nf
    have hε₁m : ε₁ ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ hε₁0.le hε₁h m
    have hr0p : 0 ≤ r₀ ^ (-p) := by positivity
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc ((S.filter fun k => ‖X k - c‖ ≤ 2 ^ (m + 1) * r₀).card : ℝ) * (2 ^ m * r₀) ^ (-p)
        ≤ Cf * ((M : ℝ) + 1 + K * N * ((2 : ℝ) ^ m * ℓ) ^ u) * (ε₁ ^ m * r₀ ^ (-p)) := by
          rw [hpw]; exact mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = Cf * r₀ ^ (-p) * (((M : ℝ) + 1) * ε₁ ^ m +
            K * N * ℓ ^ u * (((2 : ℝ) ^ u) ^ m * ε₁ ^ m)) := by rw [hpu]; ring
      _ ≤ Cf * r₀ ^ (-p) * (((M : ℝ) + 1) * (1 / 2) ^ m + K * N * ℓ ^ u * ε₂ ^ m) := by
          rw [hεε]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 ≤ (M : ℝ) + 1 := by positivity
          nlinarith
  have hg1 : ∑ m ∈ range (i + 1), (1 / 2 : ℝ) ^ m ≤ 2 := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := i + 1) (x := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    rw [← Finset.range_eq_Ico] at this
    norm_num at this ⊢; linarith
  have hg2 : ∑ m ∈ range (i + 1), ε₂ ^ m ≤ 1 / (1 - ε₂) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := i + 1) hε₂0.le hε₂1
    rw [← Finset.range_eq_Ico] at this
    simpa using this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKu : 0 ≤ K * N * ℓ ^ u := by positivity
  have h1ε : 0 < 1 - ε₂ := by linarith
  have hr₀p : r₀ ^ (-p) = (C_U / 2) ^ (-p) * ℓ ^ (-p) := by
    rw [hr₀, show C_U * ℓ / 2 = C_U / 2 * ℓ by ring, Real.mul_rpow (by positivity) hℓ0.le]
  have hsum : ∑ m ∈ range (i + 1), Cf * r₀ ^ (-p) *
      (((M : ℝ) + 1) * (1 / 2) ^ m + K * N * ℓ ^ u * ε₂ ^ m) ≤
      Cf * r₀ ^ (-p) * (((M : ℝ) + 1) * 2 + K * N * ℓ ^ u * (1 / (1 - ε₂))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ (M : ℝ) + 1 := by positivity
    nlinarith
  have hfin : ((M : ℝ) + 1) * 2 + K * N * ℓ ^ u * (1 / (1 - ε₂)) ≤
      (2 * ((M : ℝ) + 1) + K / (1 - ε₂)) * (1 + N * ℓ ^ u) := by
    have e : K * N * ℓ ^ u * (1 / (1 - ε₂)) = K / (1 - ε₂) * (N * ℓ ^ u) := by
      field_simp
    rw [e]
    have : 0 ≤ (M : ℝ) + 1 := by positivity
    have : 0 ≤ (N : ℝ) * ℓ ^ u := by positivity
    have : 0 ≤ K / (1 - ε₂) := by positivity
    nlinarith
  calc _ ≤ _ := h1
    _ ≤ _ := Finset.sum_le_sum hterm
    _ ≤ _ := hsum
    _ ≤ Cf * r₀ ^ (-p) * ((2 * ((M : ℝ) + 1) + K / (1 - ε₂)) * (1 + N * ℓ ^ u)) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by rw [hr₀p]; ring

/-- The near exterior sum (labels with `ρ < ‖X_k - c‖ ≤ ρU`). -/
lemma near_sum_le {s a Cg : ℝ} (hs0 : 0 < s)
    (hCg : ∀ z : UnitAddTorus (Fin d), |RieszKernel d s a 0 z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    (hCg0 : 0 ≤ Cg) (X : Configuration d N) (c y y' : UnitAddTorus (Fin d)) {ρ ρU δ : ℝ}
    (hδ0 : 0 < δ) (hy : ‖y - c‖ ≤ ρ) (hy' : ‖y' - c‖ ≤ ρ)
    (hii : ∀ k, ρ < ‖X k - c‖ → ‖X k - c‖ ≤ ρU → ρ + δ ≤ ‖X k - c‖)
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (hρU0 : 0 ≤ ρU) (hv : ρU ≤ R * ((2 : ℝ) ^ n)⁻¹) {m : ℕ}
    (hcap : ∀ κ : Fin d → ℤ,
      (by classical exact (univ.filter fun k => ρ < ‖X k - c‖ ∧ torusIdx d n (X k) = κ).card)
        ≤ m) {Mb : ℝ} (hMb : (m : ℝ) ≤ Mb) :
    ∑ k ∈ (univ.filter fun k => ρ < ‖X k - c‖).filter (fun k => ‖X k - c‖ ≤ ρU),
        (RieszKernel d s a 0 (y - X k) - RieszKernel d s a 0 (y' - X k)) ≤
      (2 * (1 + R) + 2) ^ d * Mb * (2 * Cg * (1 + δ ^ (-s))) := by
  classical
  set T := (univ.filter fun k => ρ < ‖X k - c‖).filter (fun k => ‖X k - c‖ ≤ ρU) with hT
  have hpt : ∀ k ∈ T, RieszKernel d s a 0 (y - X k) - RieszKernel d s a 0 (y' - X k) ≤
      2 * Cg * (1 + δ ^ (-s)) := by
    intro k hk
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hx := hii k hk.1 hk.2
    have h1 := (abs_le.1 (near_term_le hs0 hCg hCg0 hδ0 hy hx)).2
    have h2 := (abs_le.1 (near_term_le hs0 hCg hCg0 hδ0 hy' hx)).1
    linarith
  have hcard : (T.card : ℝ) ≤ (2 * (1 + R) + 2) ^ d * Mb := by
    have heq : T = univ.filter (fun k => ρ < ‖X k - c‖ ∧ ‖X k - c‖ ≤ ρU) := by
      rw [hT, Finset.filter_filter]
    rw [heq]
    exact (card_ext_ball_le n X c c ρ hρU0 hR hv hcap).trans
      (mul_le_mul_of_nonneg_left hMb (by positivity))
  have hc0 : 0 ≤ 2 * Cg * (1 + δ ^ (-s)) := by positivity
  calc _ ≤ ∑ k ∈ T, 2 * Cg * (1 + δ ^ (-s)) := Finset.sum_le_sum hpt
    _ = (T.card : ℝ) * (2 * Cg * (1 + δ ^ (-s))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hc0

/-- The far exterior sum (labels with `‖X_k - c‖ > r`), reduced to `∑ ‖X_k - c‖^{-(s+1)}`. -/
lemma far_sum_le (hd : 2 ≤ d) {s a Cm : ℝ} (hs0 : 0 < s)
    (hCm : ∀ (q₀ q₁ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ ≤ ‖TorusLift d (q₀ + t • (q₁ - q₀))‖) →
      |gLift d s a q₁ - gLift d s a q₀| ≤ Cm * ‖q₁ - q₀‖ * ρ ^ (-s - 1))
    (hCm0 : 0 ≤ Cm) (X : Configuration d N) (c y y' : UnitAddTorus (Fin d)) {ρ r : ℝ}
    (hρ0 : 0 < ρ) (hy : ‖y - c‖ ≤ ρ) (hy' : ‖y' - c‖ ≤ ρ) (hρr : ρ ≤ r) (h5 : 5 * ρ ≤ 4 * r) :
    ∑ k ∈ (univ.filter fun k => ρ < ‖X k - c‖).filter (fun k => ¬ ‖X k - c‖ ≤ r),
        (RieszKernel d s a 0 (y - X k) - RieszKernel d s a 0 (y' - X k)) ≤
      Cm * (2 * d * ρ) * 5 ^ (s + 1) *
        ∑ k ∈ univ.filter (fun k => r < ‖X k - c‖), ‖X k - c‖ ^ (-(s + 1)) := by
  classical
  have heq : (univ.filter fun k => ρ < ‖X k - c‖).filter (fun k => ¬ ‖X k - c‖ ≤ r) =
      univ.filter (fun k => r < ‖X k - c‖) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun k _ => ?_
    constructor
    · rintro ⟨-, h⟩; exact not_le.1 h
    · intro h; exact ⟨lt_of_le_of_lt hρr h, not_le.2 h⟩
  rw [heq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hx0 : 0 < ‖X k - c‖ := by linarith
  have h5' : 5 * ρ ≤ 4 * ‖X k - c‖ := by linarith
  exact (le_abs_self _).trans (far_term_le hd hs0 hCm hCm0 hρ0.le hy hy' hx0 h5')

/-- The final arithmetic of `eq:microsum#exterior-field`. -/
lemma exterior_arith {s ℓ D c₀ Cn Cg Cm Csh w dd N A B : ℝ} (hs0 : 0 < s) (hℓ0 : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hD1 : 1 ≤ D) (hc₀ : 0 < c₀) (hCn0 : 0 ≤ Cn) (hCg0 : 0 ≤ Cg) (hCm0 : 0 ≤ Cm)
    (hCsh0 : 0 ≤ Csh) (hdd : 0 ≤ dd) (hw0 : 0 ≤ w) (hw : w ≤ 4 * ℓ) (hN : 0 < N)
    (hA : A ≤ Cn * D * (2 * Cg * (1 + (c₀ * ℓ / D) ^ (-s))))
    (hB : B ≤ Cm * (2 * dd * (w / 2)) * 5 ^ (s + 1) * (Csh * ℓ ^ (-(s + 1)) * D)) :
    N⁻¹ * (A + B) ≤ (2 * Cn * Cg * (1 + c₀ ^ (-s)) + 4 * dd * 5 ^ (s + 1) * Cm * Csh) *
      (D ^ (s + 1) + D) / (N * ℓ ^ s) := by
  have hD0 : 0 < D := by linarith
  set P : ℝ := ℓ ^ (-s) with hP
  set Q : ℝ := D ^ s with hQ
  have hP1 : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hℓ0 hℓ1 (by linarith)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hD1 hs0.le
  have hδs : (c₀ * ℓ / D) ^ (-s) = c₀ ^ (-s) * P * Q := by
    rw [Real.div_rpow (by positivity) hD0.le, Real.mul_rpow hc₀.le hℓ0.le,
      Real.rpow_neg hD0.le s, hP, hQ]
    field_simp
  have hDs1 : D ^ (s + 1) = D * Q := by rw [Real.rpow_add_one hD0.ne', hQ]; ring
  have hℓs1 : ℓ * ℓ ^ (-(s + 1)) = P := by
    rw [hP, show -(s + 1) = -s + -1 by ring, Real.rpow_add hℓ0, Real.rpow_neg_one]
    field_simp
  have hℓs : (ℓ ^ s)⁻¹ = P := by rw [hP, Real.rpow_neg hℓ0.le]
  have hc₀s : 0 ≤ c₀ ^ (-s) := by positivity
  set K1 : ℝ := 2 * Cn * Cg * (1 + c₀ ^ (-s)) with hK1
  set K2 : ℝ := 4 * dd * 5 ^ (s + 1) * Cm * Csh with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hnear : A ≤ K1 * (D * Q) * P := by
    refine hA.trans ?_
    rw [hδs]
    have hQP : 1 ≤ Q * P := one_le_mul_of_one_le_of_one_le hQ1 hP1
    have hA0 : 0 ≤ Cn * Cg := mul_nonneg hCn0 hCg0
    have h1 : Cn * D * (2 * Cg * (1 + c₀ ^ (-s) * P * Q)) =
        2 * (Cn * Cg) * D + 2 * (Cn * Cg * c₀ ^ (-s)) * (D * Q * P) := by ring
    have h2 : K1 * (D * Q) * P = 2 * (Cn * Cg) * (D * Q * P) +
        2 * (Cn * Cg * c₀ ^ (-s)) * (D * Q * P) := by rw [hK1]; ring
    rw [h1, h2]
    have h3 : D ≤ D * Q * P := by
      calc D = D * 1 := (mul_one D).symm
        _ ≤ D * (Q * P) := mul_le_mul_of_nonneg_left hQP hD0.le
        _ = D * Q * P := by ring
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (Cn * Cg))
    linarith
  have hfar : B ≤ K2 * D * P := by
    refine hB.trans ?_
    have hp0 : 0 ≤ ℓ ^ (-(s + 1)) := by positivity
    have hX : 0 ≤ Cm * dd * 5 ^ (s + 1) * Csh * ℓ ^ (-(s + 1)) * D := by positivity
    have e1 : Cm * (2 * dd * (w / 2)) * 5 ^ (s + 1) * (Csh * ℓ ^ (-(s + 1)) * D) =
        w * (Cm * dd * 5 ^ (s + 1) * Csh * ℓ ^ (-(s + 1)) * D) := by ring
    have e2 : K2 * D * P = (4 * ℓ) * (Cm * dd * 5 ^ (s + 1) * Csh * ℓ ^ (-(s + 1)) * D) := by
      rw [← hℓs1, hK2]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hw hX
  have e : (K1 + K2) * (D ^ (s + 1) + D) / (N * ℓ ^ s) =
      N⁻¹ * ((K1 + K2) * (D * Q + D) * P) := by
    rw [hDs1, ← hℓs]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hx1 : 0 ≤ K1 * D * P := by positivity
  have hx2 : 0 ≤ K2 * (D * Q) * P := by positivity
  have e3 : (K1 + K2) * (D * Q + D) * P = K1 * (D * Q) * P + K2 * D * P +
      (K1 * D * P + K2 * (D * Q) * P) := by ring
  rw [e3]
  linarith

lemma torusCap_le_mul_D (K : ℝ) (hK : 0 ≤ K) (M N : ℕ) (u : ℝ) (n : ℕ) :
    (torusCap K M N u n : ℝ) ≤ ((M : ℝ) + 1 + K) * (1 + N * (((2 : ℝ) ^ n)⁻¹) ^ u) := by
  have h := torusCap_le K hK M N u n
  have h0 : 0 ≤ (N : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ u := by positivity
  have hM : 0 ≤ (M : ℝ) + 1 := by positivity
  have e : ((M : ℝ) + 1 + K) * (1 + N * (((2 : ℝ) ^ n)⁻¹) ^ u) =
      (M + 1 + K * N * (((2 : ℝ) ^ n)⁻¹) ^ u) +
        (K + ((M : ℝ) + 1) * (N * (((2 : ℝ) ^ n)⁻¹) ^ u)) := by ring
  rw [e]
  have : 0 ≤ K + ((M : ℝ) + 1) * (N * (((2 : ℝ) ^ n)⁻¹) ^ u) := by positivity
  linarith

/-- **`eq:microsum#exterior-field`** (L1458–L1472). -/
theorem exteriorField : ExteriorFieldStmt := by
  intro d hd s a K M hs hsd ha hK z η hz hzη hη c₀ C₁ C_U hc₀ hC₁ hCU
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < ((d : ℝ) + s) / 2 := by linarith
  have hus : ((d : ℝ) + s) / 2 - (s + 1) < 0 := by linarith
  obtain ⟨Cg, hCg0, hCg⟩ := rieszKernel_abs_le hd hs0 hsd ha
  obtain ⟨Cm, hCm0, hCm⟩ := gLift_sub_le hd hs0 hsd ha
  have hε₂1 : (2 : ℝ) ^ (((d : ℝ) + s) / 2 - (s + 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hus
  have h1ε : 0 < 1 - (2 : ℝ) ^ (((d : ℝ) + s) / 2 - (s + 1)) := by linarith
  have hCU0 : 0 < C_U := by linarith
  set Cn : ℝ := (2 * (1 + C_U / 2) + 2) ^ d * ((M : ℝ) + 1 + K) with hCn
  set Csh : ℝ := (2 * (1 + C_U) + 2) ^ d * (C_U / 2) ^ (-(s + 1)) *
    (2 * ((M : ℝ) + 1) + K / (1 - (2 : ℝ) ^ (((d : ℝ) + s) / 2 - (s + 1)))) with hCsh
  have hCn0 : 0 ≤ Cn := by positivity
  have hCsh0 : 0 ≤ Csh := by positivity
  refine ⟨2 * Cn * Cg * (1 + c₀ ^ (-s)) + 4 * d * 5 ^ (s + 1) * Cm * Csh, by positivity, 0, ?_⟩
  intro N _ hN2 j _ hjη x w hw X hperm y y' hy hy'
  have hη0 : 0 < η := by
    have hden : 0 < (2 * s + 3 + 1) * (((d : ℝ) + s) / 2) - s := by nlinarith
    exact (lt_trans (div_pos (by linarith) hden) hz).trans hzη
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) (by nlinarith)) hz
  have hα0 : 0 < z / η := div_pos hz0 hη0
  have hα1 : z / η < 1 := (div_lt_one hη0).2 hzη
  set ℓ := ell (z / η) j with hℓ
  have hℓdef : ℓ = ((2 : ℝ) ^ (tileLevel (z / η) j))⁻¹ := rfl
  have hℓ0 : 0 < ℓ := by rw [hℓdef]; positivity
  have hℓ1 : ℓ ≤ 1 := by rw [hℓdef]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set c := cen (tileLevel (z / η) j) (fun a => (x a : ℕ)) with hc
  set D := Dpop N (((d : ℝ) + s) / 2) ℓ with hD
  have hDdef : D = 1 + N * ℓ ^ (((d : ℝ) + s) / 2) := rfl
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hD1 : 1 ≤ D := by
    rw [hDdef]; linarith [show 0 ≤ (N : ℝ) * ℓ ^ (((d : ℝ) + s) / 2) by positivity]
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, inv_one] at hjη
    have := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith : -η < 0)
    linarith
  have hij : tileLevel (z / η) j < j := by
    have h1 : ((tileLevel (z / η) j : ℕ) : ℝ) ≤ z / η * j := Nat.floor_le (by positivity)
    have h2 : z / η * (j : ℝ) < j := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      nlinarith
    exact_mod_cast h1.trans_lt h2
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨-, hii, hiii⟩ := hperm
  have hρ0 : 0 < w / 2 := by linarith
  have hCUℓ : 5 * ℓ ≤ C_U * ℓ := mul_le_mul_of_nonneg_right hCU hℓ0.le
  have hρU : w / 2 ≤ C_U * ℓ / 2 := by linarith
  have h5 : 5 * (w / 2) ≤ 4 * (C_U * ℓ / 2) := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => ‖X k - c‖ ≤ C_U * ℓ / 2)]
  have hnear := near_sum_le hs0 hCg hCg0 X c y y' (ρU := C_U * ℓ / 2)
    (δ := c₀ * ℓ / D) (by positivity) hy hy' hii (tileLevel (z / η) j) (R := C_U / 2)
    (by positivity) (by positivity) (by rw [← hℓdef]; apply le_of_eq; ring)
    (hiii (tileLevel (z / η) j) hij) (torusCap_le_mul_D K hK M N _ (tileLevel (z / η) j))
  rw [← hℓdef, ← hDdef] at hnear
  have hfar := far_sum_le hd hs0 hCm hCm0 X c y y' hρ0 hy hy' hρU h5
  have hsh := far_shell_bound (N := N) hs0 hu0 hus hK hCU X c (w / 2) (tileLevel (z / η) j)
    (by rw [← hℓdef]; exact hρU) (fun n hn => hiii n (lt_of_le_of_lt hn hij))
  rw [← hℓdef, ← hDdef] at hsh
  have hfar' := hfar.trans (mul_le_mul_of_nonneg_left hsh (by positivity))
  refine exterior_arith hs0 hℓ0 hℓ1 hD1 hc₀ hCn0 hCg0 hCm0 hCsh0 (Nat.cast_nonneg d)
    (by linarith) hw2 (by linarith) (hnear.trans (le_of_eq ?_)) (hfar'.trans (le_of_eq ?_))
  · rw [hCn]; ring
  · rw [hCsh]

end RieszPoincare.Providers.SmoothCase.MicroDilute
