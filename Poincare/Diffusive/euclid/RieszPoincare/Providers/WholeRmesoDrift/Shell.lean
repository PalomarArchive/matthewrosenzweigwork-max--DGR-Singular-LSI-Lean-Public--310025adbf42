import RieszPoincare.Providers.WholeRmesoDrift.Steps

set_option autoImplicit false

/-!
# `sec:Rlocal#shell-sums` (source L3092–L3122): dyadic shell sums

Under `PopBound A r u X` (every ball of radius `v ∈ [r,4]` holds at most `A N v^u` particles):
* `neighborSumStep` — `∑_{a≤ρ_i≤b} ρ_i^{-p} ≤ C A N b^{u−p}` (`p < u`) and
  `∑_{ρ_i≥a} ρ_i^{-p} ≤ C A N a^{u−p}` (`p > u`), `r ≤ a ≤ b`;
* `shellSumStep` — `∑_i χ_i R_i^σ ≤ C A N r^u r^δ` (`0 < δ < σ ≤ 2`, `δ ≤ d − u`);
* `chiSumStep` — `∑_i χ_i ≤ C A N r^u`.

All by the dyadic decomposition `2^k a ≤ ρ < 2^{k+1} a` (`dyadic_sum_le`), with the source's
shell populations `≤ A N (2^{k+1}a)^u`, and the profile bound `χ ≤ 2^{d/2} r^d R^{-d}`.
-/

open Real

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeRmeso

/-! ### Real-power bookkeeping -/

lemma two_pow_rpow (k : ℕ) (u : ℝ) : ((2 : ℝ) ^ k) ^ u = ((2 : ℝ) ^ u) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- `(2^{k+1}a)^u (2^k a)^{-p} = 2^u a^{u−p} (2^{u−p})^k`. -/
lemma dyadic_term {a : ℝ} (ha : 0 < a) (u p : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (k + 1) * a) ^ u * ((2 : ℝ) ^ k * a) ^ (-p) =
      (2 : ℝ) ^ u * a ^ (u - p) * ((2 : ℝ) ^ (u - p)) ^ k := by
  have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
  rw [pow_succ, Real.mul_rpow (mul_nonneg h2k zero_le_two) ha.le,
    Real.mul_rpow h2k zero_le_two, Real.mul_rpow h2k ha.le, two_pow_rpow, two_pow_rpow,
    show u - p = u + -p by ring, Real.rpow_add ha, Real.rpow_add two_pos, mul_pow]
  ring

/-- Geometric sums with ratio `> 1`. -/
lemma geom_le_of_one_lt {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ q ^ n / (q - 1) := by
  rw [geom_sum_eq hq.ne' n]
  rw [div_le_div_iff_of_pos_right (by linarith)]; linarith

/-- Geometric sums with ratio in `(0,1)`. -/
lemma geom_le_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq.ne n]
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 ≤ q ^ n := by positivity
  rw [show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
    rw [← neg_sub, ← neg_sub 1 q, neg_div_neg_eq], inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-! ### The dyadic decomposition -/

/-- Dyadic decomposition: if `a ≤ ρ_i < 2^{K+1} a` on `S` and the populations of
`{ρ < 2^{k+1}a}` are at most `B k`, then `∑_S ρ_i^{-p} ≤ ∑_{k ≤ K} B_k (2^k a)^{-p}`. -/
lemma dyadic_sum_le {ι : Type*} (S : Finset ι) (ρ : ι → ℝ) {a : ℝ} (ha : 0 < a) (K : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (B : ℕ → ℝ)
    (hρ : ∀ i ∈ S, a ≤ ρ i ∧ ρ i < 2 ^ (K + 1) * a)
    (hpop : ∀ k ≤ K, ((S.filter fun i => ρ i < 2 ^ (k + 1) * a).card : ℝ) ≤ B k) :
    ∑ i ∈ S, ρ i ^ (-p) ≤ ∑ k ∈ Finset.range (K + 1), B k * ((2 : ℝ) ^ k * a) ^ (-p) := by
  classical
  have hex : ∀ i ∈ S, ∃ k : ℕ, ρ i < 2 ^ (k + 1) * a := fun i hi => ⟨K, (hρ i hi).2⟩
  let κ : ι → ℕ := fun i =>
    if h : ∃ k : ℕ, ρ i < 2 ^ (k + 1) * a then Nat.find h else 0
  have hκK : ∀ i ∈ S, κ i ∈ Finset.range (K + 1) := by
    intro i hi
    have h := hex i hi
    simp only [κ, dif_pos h, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.find_min' h (hρ i hi).2)
  have hκlow : ∀ i ∈ S, 2 ^ κ i * a ≤ ρ i := by
    intro i hi
    have h := hex i hi
    simp only [κ, dif_pos h]
    rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
    · rw [h0]; simpa using (hρ i hi).1
    · have hm := Nat.find_min h (Nat.sub_lt hpos one_pos)
      rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at hm
      exact not_lt.mp hm
  rw [← Finset.sum_fiberwise_of_maps_to hκK]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpos : (0 : ℝ) < 2 ^ k * a := by positivity
  calc ∑ i ∈ S.filter (fun i => κ i = k), ρ i ^ (-p)
      ≤ ∑ i ∈ S.filter (fun i => κ i = k), ((2 : ℝ) ^ k * a) ^ (-p) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        have h1 := hκlow i hi.1
        rw [hi.2] at h1
        exact Real.rpow_le_rpow_of_nonpos hpos h1 (by linarith)
    _ = ((S.filter fun i => κ i = k).card : ℝ) * ((2 : ℝ) ^ k * a) ^ (-p) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((S.filter fun i => ρ i < 2 ^ (k + 1) * a).card : ℝ) * ((2 : ℝ) ^ k * a) ^ (-p) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        have h := hex i hi.1
        have hs := Nat.find_spec h
        have hk' : κ i = Nat.find h := by simp only [κ, dif_pos h]
        rw [← hk', hi.2] at hs
        exact hs
    _ ≤ B k * ((2 : ℝ) ^ k * a) ^ (-p) :=
        mul_le_mul_of_nonneg_right (hpop k hkK) (by positivity)

/-- The first `K` with `b < 2^{K+1} a`; then `2^K a ≤ b` when `a ≤ b`. -/
lemma exists_dyadic_index {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℕ, (2 : ℝ) ^ K * a ≤ b ∧ b < 2 ^ (K + 1) * a := by
  classical
  have hex : ∃ K : ℕ, b < 2 ^ (K + 1) * a := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1 : ℝ) < 2)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ ha] at hm
    calc b < 2 ^ m * a := hm
      _ ≤ 2 ^ (m + 1) * a := by
        refine mul_le_mul_of_nonneg_right ?_ ha.le
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using hab
  · have hm := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hm
    exact not_lt.mp hm

/-- Populations of a sub-family with radii `ρ_i ≥ |x_i − y|`. -/
lemma pop_filter_le {d N : ℕ} {A r u : ℝ} {X : ParticleConfig d N} (hP : PopBound A r u X)
    (y : OneParticle d) (S : Finset (Fin N)) (ρ : Fin N → ℝ)
    (hρ : ∀ i, ‖ParticlePosition X i - y‖ ≤ ρ i) {v : ℝ} (hv1 : r ≤ v) (hv2 : v ≤ 4) :
    ((S.filter fun i => ρ i < v).card : ℝ) ≤ A * N * v ^ u := by
  refine le_trans ?_ (hP y v hv1 hv2)
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, lt_of_le_of_lt (hρ i) hi.2⟩

lemma card_le_N {N : ℕ} (S : Finset (Fin N)) : (S.card : ℝ) ≤ N := by
  have := Finset.card_le_univ S
  simp only [Fintype.card_fin] at this
  exact_mod_cast this

/-- The dyadic estimate with the population bound `A N (2^{k+1}a)^u`. -/
lemma dyadic_pop_sum_le {d N : ℕ} {A r u : ℝ} {X : ParticleConfig d N} (hP : PopBound A r u X)
    (y : OneParticle d) (S : Finset (Fin N)) (ρ : Fin N → ℝ)
    (hρ : ∀ i, ‖ParticlePosition X i - y‖ ≤ ρ i) {a : ℝ} (ha : 0 < a) (hra : r ≤ a) (K : ℕ)
    (hK : (2 : ℝ) ^ (K + 1) * a ≤ 4) {p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ i ∈ S, a ≤ ρ i ∧ ρ i < 2 ^ (K + 1) * a) :
    ∑ i ∈ S, ρ i ^ (-p) ≤
      A * N * (2 : ℝ) ^ u * a ^ (u - p) * ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ (u - p)) ^ k := by
  refine (dyadic_sum_le S ρ ha K hp (fun k => A * N * ((2 : ℝ) ^ (k + 1) * a) ^ u) hS
    fun k hk => ?_).trans (le_of_eq ?_)
  · refine pop_filter_le hP y S ρ hρ ?_ ?_
    · calc r ≤ a := hra
        _ ≤ 2 ^ (k + 1) * a := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
    · calc (2 : ℝ) ^ (k + 1) * a ≤ 2 ^ (K + 1) * a := by
            refine mul_le_mul_of_nonneg_right ?_ ha.le
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ 4 := hK
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, dyadic_term ha]
    ring

/-! ### Neighbour sums -/

lemma sum_le_card_mul {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ S, f i ≤ M) : ∑ i ∈ S, f i ≤ N * M :=
  (Finset.sum_le_sum hf).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_le_N S) hM)

/-- Part `p < u`. -/
lemma neighbor_lt {d N : ℕ} {A r u p : ℝ} {X : ParticleConfig d N} (hP : PopBound A r u X)
    (hA : 1 ≤ A) (hpu : p < u) (hp : 0 ≤ p) (y : OneParticle d) {a b : ℝ} (hr : 0 < r)
    (hra : r ≤ a) (hab : a ≤ b) :
    ∑ i ∈ Finset.univ.filter (fun i => a ≤ ‖ParticlePosition X i - y‖ ∧
        ‖ParticlePosition X i - y‖ ≤ b), ‖ParticlePosition X i - y‖ ^ (-p) ≤
      ((2 : ℝ) ^ u * ((2 : ℝ) ^ (u - p) / ((2 : ℝ) ^ (u - p) - 1)) + 1) * A * N * b ^ (u - p) := by
  classical
  set ρ : Fin N → ℝ := fun i => ‖ParticlePosition X i - y‖
  set q := (2 : ℝ) ^ (u - p)
  have ha : 0 < a := hr.trans_le hra
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hb1 : 0 ≤ b ^ (u - p) := Real.rpow_nonneg (ha.le.trans hab) _
  set S := Finset.univ.filter (fun i => a ≤ ρ i ∧ ρ i ≤ b)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => ρ i ≤ 2)]
  -- far part
  have h2 : ∑ i ∈ S.filter (fun i => ¬ ρ i ≤ 2), ρ i ^ (-p) ≤ N * b ^ (u - p) := by
    refine sum_le_card_mul _ _ hb1 fun i hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hρ1 : 1 ≤ ρ i := by linarith
    calc ρ i ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
      _ ≤ b ^ (u - p) := Real.one_le_rpow (by linarith) (by linarith)
  -- near part
  have h1 : ∑ i ∈ S.filter (fun i => ρ i ≤ 2), ρ i ^ (-p) ≤
      A * N * (2 : ℝ) ^ u * (q / (q - 1)) * b ^ (u - p) := by
    by_cases hab' : a ≤ min b 2
    · obtain ⟨K, hK1, hK2⟩ := exists_dyadic_index ha hab'
      have hKb : (2 : ℝ) ^ (K + 1) * a ≤ 4 := by
        rw [pow_succ]
        have := min_le_right b 2
        nlinarith
      refine (dyadic_pop_sum_le hP y _ ρ (fun i => le_rfl) ha hra K hKb hp fun i hi => ?_).trans ?_
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨hi.1.1, lt_of_le_of_lt (le_min hi.1.2 hi.2) hK2⟩
      · have hg := geom_le_of_one_lt hq (K + 1)
        have hqK : a ^ (u - p) * q ^ (K + 1) = q * ((2 : ℝ) ^ K * a) ^ (u - p) := by
          rw [Real.mul_rpow (by positivity) ha.le, two_pow_rpow, pow_succ]; ring
        have hmono : ((2 : ℝ) ^ K * a) ^ (u - p) ≤ b ^ (u - p) :=
          Real.rpow_le_rpow (by positivity) (hK1.trans (min_le_left _ _)) (by linarith)
        have hA0 : 0 ≤ A * N * (2 : ℝ) ^ u * a ^ (u - p) := by positivity
        calc A * N * (2 : ℝ) ^ u * a ^ (u - p) * ∑ k ∈ Finset.range (K + 1), q ^ k
            ≤ A * N * (2 : ℝ) ^ u * a ^ (u - p) * (q ^ (K + 1) / (q - 1)) :=
              mul_le_mul_of_nonneg_left hg hA0
          _ = A * N * (2 : ℝ) ^ u / (q - 1) * (a ^ (u - p) * q ^ (K + 1)) := by ring
          _ = A * N * (2 : ℝ) ^ u / (q - 1) * q * ((2 : ℝ) ^ K * a) ^ (u - p) := by
              rw [hqK]; ring
          _ ≤ A * N * (2 : ℝ) ^ u / (q - 1) * q * b ^ (u - p) := by
              have : 0 ≤ A * N * (2 : ℝ) ^ u / (q - 1) * q := by
                have : 0 < q - 1 := by linarith
                have : 0 ≤ A := by linarith
                positivity
              exact mul_le_mul_of_nonneg_left hmono this
          _ = A * N * (2 : ℝ) ^ u * (q / (q - 1)) * b ^ (u - p) := by ring
    · have : S.filter (fun i => ρ i ≤ 2) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi => hab' ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact le_min (hi.1.1.trans hi.1.2) (hi.1.1.trans hi.2)
      rw [this, Finset.sum_empty]
      have : 0 < q - 1 := by linarith
      have : 0 ≤ A := by linarith
      positivity
  have hAN : (N : ℝ) * b ^ (u - p) ≤ A * N * b ^ (u - p) := by
    have := mul_le_mul_of_nonneg_right hA (mul_nonneg hN hb1)
    linarith
  calc _ ≤ A * N * (2 : ℝ) ^ u * (q / (q - 1)) * b ^ (u - p) + N * b ^ (u - p) := add_le_add h1 h2
    _ ≤ A * N * (2 : ℝ) ^ u * (q / (q - 1)) * b ^ (u - p) + A * N * b ^ (u - p) := by linarith
    _ = _ := by ring

/-- Part `u < p`. -/
lemma neighbor_gt {d N : ℕ} {A r u p : ℝ} {X : ParticleConfig d N} (hP : PopBound A r u X)
    (hA : 1 ≤ A) (hu : 0 < u) (hup : u < p) (y : OneParticle d) {a : ℝ} (hr : 0 < r)
    (hra : r ≤ a) :
    ∑ i ∈ Finset.univ.filter (fun i => a ≤ ‖ParticlePosition X i - y‖),
        ‖ParticlePosition X i - y‖ ^ (-p) ≤
      ((2 : ℝ) ^ u * (1 - (2 : ℝ) ^ (u - p))⁻¹ + (2 : ℝ) ^ (p - u) + 1) * A * N * a ^ (u - p) := by
  classical
  set ρ : Fin N → ℝ := fun i => ‖ParticlePosition X i - y‖
  set q := (2 : ℝ) ^ (u - p)
  have ha : 0 < a := hr.trans_le hra
  have hp : 0 ≤ p := by linarith
  have hq0 : 0 < q := by positivity
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ A := by linarith
  have hau : 0 ≤ a ^ (u - p) := by positivity
  have hC0 : 0 ≤ (2 : ℝ) ^ u * (1 - q)⁻¹ := by
    have : 0 < 1 - q := by linarith
    positivity
  have hC1 : (0 : ℝ) ≤ 2 ^ (p - u) := by positivity
  set S := Finset.univ.filter (fun i => a ≤ ρ i)
  by_cases ha2 : a ≤ 2
  · obtain ⟨K, hK1, hK2⟩ := exists_dyadic_index ha ha2
    have hKb : (2 : ℝ) ^ (K + 1) * a ≤ 4 := by rw [pow_succ]; nlinarith
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => ρ i < 2 ^ (K + 1) * a)]
    have h1 : ∑ i ∈ S.filter (fun i => ρ i < 2 ^ (K + 1) * a), ρ i ^ (-p) ≤
        A * N * (2 : ℝ) ^ u * a ^ (u - p) * (1 - q)⁻¹ := by
      refine (dyadic_pop_sum_le hP y _ ρ (fun i => le_rfl) ha hra K hKb hp fun i hi => ?_).trans ?_
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨hi.1, hi.2⟩
      · exact mul_le_mul_of_nonneg_left (geom_le_of_lt_one hq0 hq _) (by positivity)
    have h2 : ∑ i ∈ S.filter (fun i => ¬ ρ i < 2 ^ (K + 1) * a), ρ i ^ (-p) ≤ N * 1 := by
      refine sum_le_card_mul _ _ zero_le_one fun i hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h3 : (1 : ℝ) ≤ 2 ^ (p - u) * a ^ (u - p) := by
      have hm : (2 : ℝ) ^ (u - p) ≤ a ^ (u - p) :=
        Real.rpow_le_rpow_of_nonpos ha ha2 (by linarith)
      have he : (2 : ℝ) ^ (p - u) * 2 ^ (u - p) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      calc (1 : ℝ) = 2 ^ (p - u) * 2 ^ (u - p) := he.symm
        _ ≤ 2 ^ (p - u) * a ^ (u - p) := mul_le_mul_of_nonneg_left hm hC1
    have h4 : (N : ℝ) * 1 ≤ 2 ^ (p - u) * A * N * a ^ (u - p) := by
      have := mul_le_mul_of_nonneg_left h3 hN
      have h5 : (N : ℝ) * (2 ^ (p - u) * a ^ (u - p)) ≤ A * (N * (2 ^ (p - u) * a ^ (u - p))) :=
        le_mul_of_one_le_left (by positivity) hA
      nlinarith
    have h6 : 0 ≤ A * N * a ^ (u - p) := by positivity
    nlinarith
  · push_neg at ha2
    have h2 : ∑ i ∈ S, ρ i ^ (-p) ≤ N * a ^ (u - p) := by
      refine sum_le_card_mul _ _ hau fun i hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      calc ρ i ^ (-p) ≤ a ^ (-p) := Real.rpow_le_rpow_of_nonpos ha hi (by linarith)
        _ ≤ a ^ (u - p) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h5 : (N : ℝ) * a ^ (u - p) ≤ A * N * a ^ (u - p) := by
      have := mul_le_mul_of_nonneg_right hA (mul_nonneg hN hau)
      linarith
    have h6 : 0 ≤ A * N * a ^ (u - p) := by positivity
    nlinarith

lemma side_pos (j : ℕ) : 0 < side j := by unfold side; positivity

theorem neighborSumStep : NeighborSumStep := by
  intro d u p hu hp
  set q := (2 : ℝ) ^ (u - p)
  refine ⟨((2 : ℝ) ^ u * |q / (q - 1)| + 1) + ((2 : ℝ) ^ u * |(1 - q)⁻¹| + (2 : ℝ) ^ (p - u) + 1),
    by positivity, ?_⟩
  intro N j A y X a b hA hP hra hab
  have hr := side_pos j
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ A := by linarith
  refine ⟨fun hpu => ?_, fun hup => ?_⟩
  · refine (neighbor_lt hP hA hpu hp y hr hra hab).trans ?_
    have hb : 0 ≤ A * N * b ^ (u - p) := by
      have : 0 ≤ b := (hr.trans_le (hra.trans hab)).le
      positivity
    have e1 : (2 : ℝ) ^ u * (q / (q - 1)) ≤ 2 ^ u * |q / (q - 1)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have e2 : 0 ≤ (2 : ℝ) ^ u * |(1 - q)⁻¹| + 2 ^ (p - u) + 1 := by positivity
    nlinarith
  · refine (neighbor_gt hP hA hu hup y hr hra).trans ?_
    have hb : 0 ≤ A * N * a ^ (u - p) := by
      have : 0 ≤ a := (hr.trans_le hra).le
      positivity
    have e1 : (2 : ℝ) ^ u * (1 - q)⁻¹ ≤ 2 ^ u * |(1 - q)⁻¹| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have e2 : 0 ≤ (2 : ℝ) ^ u * |q / (q - 1)| + 1 := by positivity
    nlinarith

/-! ### Profile bound `χ ≤ 2^{d/2} r^d R^{-d}` -/

lemma chiP_eq {d : ℕ} (j : ℕ) (c x : OneParticle d) :
    chiP j c x = (1 + ‖x - c‖ ^ 2 / side j ^ 2) ^ (-(d : ℝ) / 2) := by
  unfold chiP profH
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

lemma RX_pos {d : ℕ} (j : ℕ) (c x : OneParticle d) : 0 < RX j c x := by
  unfold RX; have := side_pos j; positivity

lemma side_le_RX {d : ℕ} (j : ℕ) (c x : OneParticle d) : side j ≤ RX j c x := by
  unfold RX; have := norm_nonneg (x - c); linarith

lemma chiP_nonneg {d : ℕ} (j : ℕ) (c x : OneParticle d) : 0 ≤ chiP j c x := by
  unfold chiP; positivity

/-- `χ(x) ≤ 2^{d/2} r^d R_x^{-d}`. -/
lemma chiP_le {d : ℕ} (j : ℕ) (c x : OneParticle d) :
    chiP j c x ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * side j ^ (d : ℝ) * RX j c x ^ (-(d : ℝ)) := by
  have hr := side_pos j
  have hR := RX_pos j c x
  set r := side j
  set ρ := ‖x - c‖
  have hRdef : RX j c x = r + ρ := rfl
  rw [chiP_eq]
  have hq : RX j c x ^ 2 / (2 * r ^ 2) ≤ 1 + ρ ^ 2 / r ^ 2 := by
    rw [hRdef, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_nonneg (r - ρ)]
  calc (1 + ρ ^ 2 / r ^ 2) ^ (-(d : ℝ) / 2)
      ≤ (RX j c x ^ 2 / (2 * r ^ 2)) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hq (by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith)
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * RX j c x ^ (-(d : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num)
          (by positivity)]
        have e1 : (RX j c x ^ 2) ^ (-(d : ℝ) / 2) = RX j c x ^ (-(d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; congr 1; push_cast; ring
        have e2 : (r ^ 2) ^ (-(d : ℝ) / 2) = (r ^ (d : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
          congr 1; push_cast; ring
        have e3 : (2 : ℝ) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
        rw [e1, e2, e3]
        have : 0 < r ^ (d : ℝ) := by positivity
        have : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
        field_simp

/-! ### Shell sums -/

lemma side_mul_two_pow (j : ℕ) : (2 : ℝ) ^ (j + 1) * side j = 2 := by
  unfold side; rw [pow_succ]; field_simp

lemma side_rpow_neg (j : ℕ) (e : ℝ) : ((2 : ℝ) ^ e) ^ j = side j ^ (-e) := by
  unfold side
  rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv, two_pow_rpow]

lemma side_le_one (j : ℕ) : side j ≤ 1 := by
  unfold side; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- Core shell estimate: `∑_i χ_i R_i^σ ≤ 2^{d/2}(A N 2^u r^{u+σ} ∑_{k≤j} (2^{u−d+σ})^k + N r^d)`. -/
lemma shell_core {d N : ℕ} {A u : ℝ} {j : ℕ} {X : ParticleConfig d N}
    (hP : PopBound A (side j) u X) (c : OneParticle d) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσd : σ ≤ d) :
    ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) ^ σ ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (A * N * (2 : ℝ) ^ u * side j ^ (u + σ) *
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (u - (d - σ))) ^ k + N * side j ^ (d : ℝ)) := by
  classical
  have hr := side_pos j
  set r := side j
  set R : Fin N → ℝ := fun i => RX j c (ParticlePosition X i)
  have hRpos : ∀ i, 0 < R i := fun i => RX_pos j c _
  have hterm : ∀ i, chiP j c (ParticlePosition X i) * R i ^ σ ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * R i ^ (-(d - σ)) := by
    intro i
    calc chiP j c (ParticlePosition X i) * R i ^ σ
        ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * R i ^ (-(d : ℝ)) * R i ^ σ :=
          mul_le_mul_of_nonneg_right (chiP_le j c _) (by have := hRpos i; positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * R i ^ (-(d - σ)) := by
          rw [mul_assoc, ← Real.rpow_add (hRpos i)]; congr 2; ring
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => R i < 2)]
  have hp : 0 ≤ (d : ℝ) - σ := by linarith
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => R i < 2), R i ^ (-(d - σ)) ≤
      A * N * (2 : ℝ) ^ u * r ^ (u - (d - σ)) *
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (u - (d - σ))) ^ k := by
    refine dyadic_pop_sum_le hP c _ R (fun i => ?_) hr le_rfl j ?_ hp fun i hi => ?_
    · show ‖ParticlePosition X i - c‖ ≤ side j + ‖ParticlePosition X i - c‖
      linarith
    · rw [side_mul_two_pow]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨side_le_RX j c _, ?_⟩
      rw [side_mul_two_pow]; exact hi
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ R i < 2), R i ^ (-(d - σ)) ≤ N * 1 := by
    refine sum_le_card_mul _ _ zero_le_one fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hC : (0 : ℝ) ≤ 2 ^ ((d : ℝ) / 2) * r ^ (d : ℝ) := by positivity
  calc (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * (∑ i ∈ Finset.univ.filter (fun i => R i < 2),
        R i ^ (-(d - σ)) + ∑ i ∈ Finset.univ.filter (fun i => ¬ R i < 2), R i ^ (-(d - σ)))
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ (d : ℝ) * (A * N * (2 : ℝ) ^ u * r ^ (u - (d - σ)) *
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (u - (d - σ))) ^ k + N * 1) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC
    _ = _ := by
        have e : r ^ (d : ℝ) * r ^ (u - (d - σ)) = r ^ (u + σ) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        rw [← e]; ring

theorem shellSumStep : ShellSumStep := by
  intro d hd u hu hud σ δ hδ hδσ hσ2 hδu
  set e' := σ - δ
  have he' : 0 < e' := by simp only [e']; linarith
  have hq : 1 < (2 : ℝ) ^ e' := Real.one_lt_rpow (by norm_num) he'
  refine ⟨(2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ u * ((2 : ℝ) ^ e' / ((2 : ℝ) ^ e' - 1)) + 1),
    by have : 0 < (2 : ℝ) ^ e' - 1 := by linarith
       positivity, ?_⟩
  intro N j A c X hA hP
  have hr := side_pos j
  have hr1 := side_le_one j
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ A := by linarith
  refine (shell_core hP c (by linarith) (by linarith)).trans ?_
  set r := side j
  -- geometric part
  have hg : ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (u - (d - σ))) ^ k ≤
      (2 : ℝ) ^ e' / ((2 : ℝ) ^ e' - 1) * r ^ (-e') := by
    calc ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (u - (d - σ))) ^ k
        ≤ ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ e') ^ k := by
          refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) ?_ k
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp only [e']; linarith)
      _ ≤ ((2 : ℝ) ^ e') ^ (j + 1) / ((2 : ℝ) ^ e' - 1) := geom_le_of_one_lt hq _
      _ = (2 : ℝ) ^ e' / ((2 : ℝ) ^ e' - 1) * r ^ (-e') := by
          rw [pow_succ, side_rpow_neg]; ring
  have hpart1 : A * N * (2 : ℝ) ^ u * r ^ (u + σ) *
      ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (u - (d - σ))) ^ k ≤
      A * N * (2 : ℝ) ^ u * ((2 : ℝ) ^ e' / ((2 : ℝ) ^ e' - 1)) * (r ^ u * r ^ δ) := by
    calc _ ≤ A * N * (2 : ℝ) ^ u * r ^ (u + σ) *
          ((2 : ℝ) ^ e' / ((2 : ℝ) ^ e' - 1) * r ^ (-e')) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = A * N * (2 : ℝ) ^ u * ((2 : ℝ) ^ e' / ((2 : ℝ) ^ e' - 1)) *
            (r ^ (u + σ) * r ^ (-e')) := by ring
      _ = _ := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 2; simp only [e']; ring
  have hpart2 : (N : ℝ) * r ^ (d : ℝ) ≤ A * N * (r ^ u * r ^ δ) := by
    rw [← Real.rpow_add hr]
    have : r ^ (d : ℝ) ≤ r ^ (u + δ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    have h0 : 0 ≤ r ^ (u + δ) := by positivity
    calc (N : ℝ) * r ^ (d : ℝ) ≤ N * r ^ (u + δ) := mul_le_mul_of_nonneg_left this hN
      _ ≤ A * N * r ^ (u + δ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hN h0)]
  have h2d : (0 : ℝ) ≤ 2 ^ ((d : ℝ) / 2) := by positivity
  calc (2 : ℝ) ^ ((d : ℝ) / 2) * (A * N * (2 : ℝ) ^ u * r ^ (u + σ) *
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (u - (d - σ))) ^ k + N * r ^ (d : ℝ))
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (A * N * (2 : ℝ) ^ u * ((2 : ℝ) ^ e' / ((2 : ℝ) ^ e' - 1)) *
          (r ^ u * r ^ δ) + A * N * (r ^ u * r ^ δ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) h2d
    _ = _ := by ring

theorem chiSumStep : ChiSumStep := by
  intro d hd u hu hud
  set q := (2 : ℝ) ^ (u - d)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨(2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ u * (1 - q)⁻¹ + 1),
    by have : 0 < 1 - q := by linarith
       positivity, ?_⟩
  intro N j A c X hA hP
  have hr := side_pos j
  have hr1 := side_le_one j
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ A := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h := shell_core hP c le_rfl hd0
  simp only [Real.rpow_zero, mul_one, sub_zero, add_zero] at h
  refine h.trans ?_
  set r := side j
  have hg : ∑ k ∈ Finset.range (j + 1), q ^ k ≤ (1 - q)⁻¹ := geom_le_of_lt_one hq0 hq1 _
  have hpart2 : (N : ℝ) * r ^ (d : ℝ) ≤ A * N * r ^ u := by
    have : r ^ (d : ℝ) ≤ r ^ u := Real.rpow_le_rpow_of_exponent_ge hr hr1 hud.le
    have h0 : 0 ≤ r ^ u := by positivity
    calc (N : ℝ) * r ^ (d : ℝ) ≤ N * r ^ u := mul_le_mul_of_nonneg_left this hN
      _ ≤ A * N * r ^ u := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hN h0)]
  have hpart1 : A * N * (2 : ℝ) ^ u * r ^ u * ∑ k ∈ Finset.range (j + 1), q ^ k ≤
      A * N * (2 : ℝ) ^ u * r ^ u * (1 - q)⁻¹ :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have h2d : (0 : ℝ) ≤ 2 ^ ((d : ℝ) / 2) := by positivity
  calc (2 : ℝ) ^ ((d : ℝ) / 2) * (A * N * (2 : ℝ) ^ u * r ^ u *
        ∑ k ∈ Finset.range (j + 1), q ^ k + N * r ^ (d : ℝ))
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (A * N * (2 : ℝ) ^ u * r ^ u * (1 - q)⁻¹ + A * N * r ^ u) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) h2d
    _ = _ := by ring

end RieszPoincare.Providers.WholeRmesoDrift
