import RieszPoincare.Providers.EuclidCondVar.WeightedGrid

/-!
# Local counts and truncated row sums for admissible exteriors (E-19)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2435–L2438
(first half of `pr:euclidean-bulk#admissible-local-bounds`):
`sup_x #(Y ∩ B(x,h)) ≤ M₁` and `sup_x N^{-1} ∑_{y ∈ Y} (|x - y| ∨ h)^{-s} ≤ C_{K,M}`.

The ball `B(x, 2^{-j})` meets at most `3^d` level-`j` cells, each with at most `k(2^{-j})` sites.
For the row sum, `(r ∨ h)^{-s} ≤ 1 + 2^s ∑_{j ≤ J_N} 2^{js} 1{r < 2^{-j}}` (dyadic shells), and the
caps `k(2^{-j}) ≤ M + 1 + K N 2^{-ju}` give two geometric sums bounded by `C N`, using
`2^{J_N s} ≤ N` and `u > s`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidCondVar

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

variable {d N : ℕ}

lemma card_nbhd_nat (c : Fin d → ℤ) : (nbhd c).card = 3 ^ d := by
  have h := card_nbhd c
  exact_mod_cast h

lemma floor_mem_nbhd {a b : ℝ} (h : |a - b| < 1) : ⌊a⌋ ∈ Finset.Icc (⌊b⌋ - 1) (⌊b⌋ + 1) := by
  rw [abs_lt] at h
  have f1 := Int.floor_le a
  have f2 := Int.lt_floor_add_one a
  have f3 := Int.floor_le b
  have f4 := Int.lt_floor_add_one b
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊b⌋ - 1 : ℤ) : ℝ) < ⌊a⌋ + 1 := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  · have : (⌊a⌋ : ℝ) < ((⌊b⌋ + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)

/-- A ball of radius `2^{-j}` meets at most `3^d` level-`j` cells. -/
lemma card_ball_le {s K u : ℝ} {M : ℕ} {i : Fin N} {X : Fin N → OneParticle d}
    (hX : extAdm s K u M i X) {j : ℕ} (hj : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹)
    (x : OneParticle d) :
    (Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < ((2 : ℝ) ^ j)⁻¹).card ≤
      3 ^ d * bulkCap K u M N j := by
  classical
  have hsub : (Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < ((2 : ℝ) ^ j)⁻¹) ⊆
      (nbhd (dyadicIndex j x)).biUnion fun κ =>
        Finset.univ.filter fun l => l ≠ i ∧ dyadicIndex j (X l) = κ := by
    intro l hl
    obtain ⟨-, hli, hlx⟩ := Finset.mem_filter.1 hl
    refine Finset.mem_biUnion.2 ⟨dyadicIndex j (X l), ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, rfl⟩⟩
    unfold nbhd
    rw [Fintype.mem_piFinset]
    intro k
    apply floor_mem_nbhd
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have hk : |X l k - x k| < ((2 : ℝ) ^ j)⁻¹ := by
      have := PiLp.norm_apply_le (X l - x) k
      rw [Real.norm_eq_abs] at this
      simp only [PiLp.sub_apply] at this
      exact this.trans_lt hlx
    have e : (2 : ℝ) ^ j * X l k - 2 ^ j * x k = 2 ^ j * (X l k - x k) := by ring
    rw [e, abs_mul, abs_of_pos h2]
    calc (2 : ℝ) ^ j * |X l k - x k| < 2 ^ j * ((2 : ℝ) ^ j)⁻¹ :=
          mul_lt_mul_of_pos_left hk h2
      _ = 1 := mul_inv_cancel₀ h2.ne'
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ κ ∈ nbhd (dyadicIndex j x), (Finset.univ.filter fun l => l ≠ i ∧ dyadicIndex j (X l) = κ).card
      ≤ ∑ _κ ∈ nbhd (dyadicIndex j x), bulkCap K u M N j :=
        Finset.sum_le_sum fun κ _ => hX j hj κ
    _ = 3 ^ d * bulkCap K u M N j := by rw [Finset.sum_const, card_nbhd_nat, smul_eq_mul]

/-! ### The finest retained level -/

section Level

variable {s : ℝ} (hs : 0 < s) (hN : 1 ≤ N)
include hs hN

lemma two_pow_gridLevel_le : (2 : ℝ) ^ gridLevel s N ≤ (N : ℝ) ^ (1 / s) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : 0 ≤ Real.logb 2 N / s := div_nonneg (Real.logb_nonneg (by norm_num) hN1) hs.le
  have key : (2 : ℝ) ^ (Real.logb 2 N / s) = (N : ℝ) ^ (1 / s) := by
    rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  rw [← key, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht0)

omit hs in
lemma lt_two_pow_gridLevel : (N : ℝ) ^ (1 / s) < 2 * 2 ^ gridLevel s N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key : (2 : ℝ) ^ (Real.logb 2 N / s) = (N : ℝ) ^ (1 / s) := by
    rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  rw [← key]
  calc (2 : ℝ) ^ (Real.logb 2 N / s) < 2 ^ ((gridLevel s N : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.lt_floor_add_one _)
    _ = 2 * 2 ^ gridLevel s N := by
        rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast]; ring

lemma retained_of_le_gridLevel {j : ℕ} (hj : j ≤ gridLevel s N) :
    (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_neg hN0.le]
  refine inv_anti₀ (by positivity) ?_
  exact (pow_le_pow_right₀ (by norm_num) hj).trans (two_pow_gridLevel_le hs hN)

lemma two_rpow_pow_gridLevel_le : ((2 : ℝ) ^ s) ^ gridLevel s N ≤ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← two_pow_rpow']
  calc ((2 : ℝ) ^ gridLevel s N) ^ s ≤ ((N : ℝ) ^ (1 / s)) ^ s :=
        Real.rpow_le_rpow (by positivity) (two_pow_gridLevel_le hs hN) hs.le
    _ = N := by rw [← Real.rpow_mul hN0.le, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one]

lemma mul_side_rpow_le {u : ℝ} (hsu : s ≤ u) :
    (N : ℝ) * (((2 : ℝ) ^ gridLevel s N)⁻¹) ^ u ≤ 2 ^ u := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : 0 < u := hs.trans_le hsu
  have h1 : ((2 : ℝ) ^ gridLevel s N)⁻¹ ≤ 2 * ((N : ℝ) ^ (1 / s))⁻¹ := by
    have := lt_two_pow_gridLevel (s := s) hN
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (N : ℝ) ^ (1 / s) * ((N : ℝ) ^ (1 / s))⁻¹ :=
          (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (2 * 2 ^ gridLevel s N) * ((N : ℝ) ^ (1 / s))⁻¹ := by gcongr
      _ = 2 * ((N : ℝ) ^ (1 / s))⁻¹ * 2 ^ gridLevel s N := by ring
  calc (N : ℝ) * (((2 : ℝ) ^ gridLevel s N)⁻¹) ^ u
      ≤ N * (2 * ((N : ℝ) ^ (1 / s))⁻¹) ^ u := by gcongr
    _ = 2 ^ u * (N : ℝ) ^ (1 - u / s) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le, Real.rpow_sub hN0, Real.rpow_one]
        rw [show -(1 / s * u) = -(u / s) by ring, Real.rpow_neg hN0.le]
        field_simp
    _ ≤ 2 ^ u * 1 := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
          rw [sub_nonpos, le_div_iff₀ hs]; linarith)
    _ = 2 ^ u := mul_one _

end Level

/-! ### Dyadic shells -/

lemma max_rpow_le_sum {s : ℝ} (hs : 0 < s) (r : ℝ) (J : ℕ) :
    (max r ((2 : ℝ) ^ J)⁻¹) ^ (-s) ≤
      1 + 2 ^ s * ∑ j ∈ Finset.range (J + 1),
        ((2 : ℝ) ^ s) ^ j * (if r < ((2 : ℝ) ^ j)⁻¹ then 1 else 0) := by
  have hterm : ∀ j : ℕ, 0 ≤ ((2 : ℝ) ^ s) ^ j * (if r < ((2 : ℝ) ^ j)⁻¹ then 1 else 0) :=
    fun j => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  induction J with
  | zero =>
    have h1 : (1 : ℝ) ≤ max r ((2 : ℝ) ^ 0)⁻¹ := by simp
    refine (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans ?_
    have : 0 ≤ 2 ^ s * ∑ j ∈ Finset.range (0 + 1),
        ((2 : ℝ) ^ s) ^ j * (if r < ((2 : ℝ) ^ j)⁻¹ then 1 else 0) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hterm j)
    linarith
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hS0 : 0 ≤ ∑ j ∈ Finset.range (J + 1),
        ((2 : ℝ) ^ s) ^ j * (if r < ((2 : ℝ) ^ j)⁻¹ then 1 else 0) :=
      Finset.sum_nonneg fun j _ => hterm j
    have h2 : (0 : ℝ) ≤ 2 ^ s := by positivity
    have hT := mul_nonneg h2 (hterm (J + 1))
    rw [mul_add]
    by_cases hr : r < ((2 : ℝ) ^ J)⁻¹
    · have hpos : (0 : ℝ) < ((2 : ℝ) ^ (J + 1))⁻¹ := by positivity
      have h1 : (max r ((2 : ℝ) ^ (J + 1))⁻¹) ^ (-s) ≤ (((2 : ℝ) ^ (J + 1))⁻¹) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos (le_max_right _ _) (by linarith)
      rw [inv_rpow_neg' (by positivity), two_pow_rpow'] at h1
      have hJ := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_range.2 (Nat.lt_succ_self J))
      simp only [if_pos hr, mul_one] at hJ
      have e : ((2 : ℝ) ^ s) ^ (J + 1) = 2 ^ s * ((2 : ℝ) ^ s) ^ J := by ring
      linarith [mul_le_mul_of_nonneg_left hJ h2]
    · push Not at hr
      have hle : ((2 : ℝ) ^ (J + 1))⁻¹ ≤ ((2 : ℝ) ^ J)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ J))
      have e : max r ((2 : ℝ) ^ (J + 1))⁻¹ = max r ((2 : ℝ) ^ J)⁻¹ := by
        rw [max_eq_left hr, max_eq_left (hle.trans hr)]
      rw [e]
      linarith

lemma geom_sum_le_of_one_lt {a : ℝ} (ha : 1 < a) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), a ^ j ≤ a ^ J * (a / (a - 1)) := by
  rw [geom_sum_eq ha.ne', div_le_iff₀ (by linarith)]
  have : a ^ J * (a / (a - 1)) * (a - 1) = a ^ (J + 1) := by
    field_simp [show a - 1 ≠ 0 by linarith]; ring
  rw [this]; linarith

lemma geom_sum_le_of_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ρ ^ j ≤ 1 / (1 - ρ) := by
  rw [geom_sum_eq hρ.ne, le_div_iff₀ (by linarith)]
  have : (ρ ^ n - 1) / (ρ - 1) * (1 - ρ) = 1 - ρ ^ n := by
    field_simp [show ρ - 1 ≠ 0 by linarith]; ring
  rw [this]
  have := pow_nonneg hρ0 n
  linarith

/-- The cap bound `k(2^{-j}) ≤ M + 1 + K N 2^{-ju}`. -/
lemma bulkCap_le {K u : ℝ} (hK : 0 ≤ K) (M N j : ℕ) :
    (bulkCap K u M N j : ℝ) ≤ M + 1 + K * N * (((2 : ℝ) ^ j)⁻¹) ^ u := by
  unfold bulkCap
  have h0 : 0 ≤ K * N * (((2 : ℝ) ^ j)⁻¹) ^ u := by positivity
  have hc := Nat.ceil_lt_add_one h0
  rcases le_total M ⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- **`#admissible-local-bounds`, first half** (L2435–L2438). -/
theorem admissible_local_counts {s K u : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 < K) (M : ℕ) :
    ∃ M₁ : ℕ, ∃ Cr : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ (i : Fin N) (X : Fin N → OneParticle d),
      extAdm s K u M i X →
      (∀ x : OneParticle d,
        (Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < side (gridLevel s N)).card ≤ M₁) ∧
      (∀ x : OneParticle d, (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
        (max ‖x - X l‖ (side (gridLevel s N))) ^ (-s) ≤ Cr) := by
  set a : ℝ := (2 : ℝ) ^ s with ha
  have ha1 : 1 < a := Real.one_lt_rpow (by norm_num) hs
  set ρ : ℝ := (2 : ℝ) ^ (s - u) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨3 ^ d * max M ⌈K * 2 ^ u⌉₊,
    1 + a * 3 ^ d * ((M + 1) * (a / (a - 1)) + K * (1 / (1 - ρ))), fun N hN i X hX => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set J := gridLevel s N with hJ
  refine ⟨fun x => ?_, fun x => ?_⟩
  · -- local count
    refine (card_ball_le hX (retained_of_le_gridLevel hs hN1 le_rfl) x).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    unfold bulkCap
    refine max_le_max le_rfl (Nat.ceil_mono ?_)
    have := mul_side_rpow_le hs hN1 hsu.le
    calc K * N * (((2 : ℝ) ^ J)⁻¹) ^ u = K * (N * (((2 : ℝ) ^ J)⁻¹) ^ u) := by ring
      _ ≤ K * 2 ^ u := mul_le_mul_of_nonneg_left this hK.le
  · -- truncated row sum
    set ind : ℕ → Fin N → ℝ := fun j l => if ‖x - X l‖ < ((2 : ℝ) ^ j)⁻¹ then 1 else 0 with hind
    have hpt : ∀ l, (max ‖x - X l‖ (side J)) ^ (-s) ≤
        1 + a * ∑ j ∈ Finset.range (J + 1), a ^ j * ind j l := fun l =>
      max_rpow_le_sum hs ‖x - X l‖ J
    have hcount : ∀ j ∈ Finset.range (J + 1), ∑ l ∈ Finset.univ.erase i, ind j l ≤
        3 ^ d * (M + 1 + K * N * (((2 : ℝ) ^ j)⁻¹) ^ u) := by
      intro j hj
      have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hc := card_ball_le hX (retained_of_le_gridLevel hs hN1 hjJ) x
      have e : ∑ l ∈ Finset.univ.erase i, ind j l =
          ((Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < ((2 : ℝ) ^ j)⁻¹).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 2
        ext l
        simp [norm_sub_rev, and_comm]
      rw [e]
      calc ((Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < ((2 : ℝ) ^ j)⁻¹).card : ℝ)
          ≤ ((3 ^ d * bulkCap K u M N j : ℕ) : ℝ) := by exact_mod_cast hc
        _ = 3 ^ d * (bulkCap K u M N j : ℝ) := by push_cast; ring
        _ ≤ 3 ^ d * (M + 1 + K * N * (((2 : ℝ) ^ j)⁻¹) ^ u) :=
            mul_le_mul_of_nonneg_left (bulkCap_le hK.le M N j) (by positivity)
    have hsum : ∑ l ∈ Finset.univ.erase i, (max ‖x - X l‖ (side J)) ^ (-s) ≤
        N + a * 3 ^ d * ((M + 1) * ∑ j ∈ Finset.range (J + 1), a ^ j +
          K * N * ∑ j ∈ Finset.range (J + 1), ρ ^ j) := by
      refine (Finset.sum_le_sum fun l _ => hpt l).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        Finset.sum_comm]
      have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        exact_mod_cast Nat.sub_le N 1
      have hρj : ∀ j : ℕ, a ^ j * (((2 : ℝ) ^ j)⁻¹) ^ u = ρ ^ j := fun j => by
        rw [Real.inv_rpow (by positivity), two_pow_rpow', ha, hρ, ← inv_pow, ← mul_pow,
          Real.rpow_sub (by norm_num), div_eq_mul_inv]
      have hinner : ∑ j ∈ Finset.range (J + 1), ∑ l ∈ Finset.univ.erase i, a ^ j * ind j l ≤
          3 ^ d * ((M + 1) * ∑ j ∈ Finset.range (J + 1), a ^ j +
            K * N * ∑ j ∈ Finset.range (J + 1), ρ ^ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Finset.mul_sum]
        calc a ^ j * ∑ l ∈ Finset.univ.erase i, ind j l
            ≤ a ^ j * (3 ^ d * (M + 1 + K * N * (((2 : ℝ) ^ j)⁻¹) ^ u)) :=
              mul_le_mul_of_nonneg_left (hcount j hj) (by positivity)
          _ = 3 ^ d * ((M + 1) * a ^ j + K * N * (a ^ j * (((2 : ℝ) ^ j)⁻¹) ^ u)) := by ring
          _ = _ := by rw [hρj]
      have ha0 : 0 ≤ a := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hinner ha0]
    have hg1 := geom_sum_le_of_one_lt ha1 J
    have hg2 := geom_sum_le_of_lt_one hρ0 hρ1 (J + 1)
    have hJN : a ^ J ≤ N := two_rpow_pow_gridLevel_le hs hN1
    have hbound : (N : ℝ) + a * 3 ^ d * ((M + 1) * ∑ j ∈ Finset.range (J + 1), a ^ j +
          K * N * ∑ j ∈ Finset.range (J + 1), ρ ^ j) ≤
        N * (1 + a * 3 ^ d * ((M + 1) * (a / (a - 1)) + K * (1 / (1 - ρ)))) := by
      have haa : 0 ≤ a / (a - 1) := div_nonneg (by linarith) (by linarith)
      have h1 : (M + 1 : ℝ) * ∑ j ∈ Finset.range (J + 1), a ^ j ≤ (M + 1) * (N * (a / (a - 1))) :=
        mul_le_mul_of_nonneg_left (hg1.trans (mul_le_mul_of_nonneg_right hJN haa)) (by positivity)
      have h2 : K * N * ∑ j ∈ Finset.range (J + 1), ρ ^ j ≤ K * N * (1 / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hg2 (by positivity)
      have h3 : 0 ≤ a * 3 ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) h3]
    rw [inv_mul_le_iff₀ hN0]
    exact hsum.trans hbound

end RieszPoincare.Providers.EuclidCondVar
