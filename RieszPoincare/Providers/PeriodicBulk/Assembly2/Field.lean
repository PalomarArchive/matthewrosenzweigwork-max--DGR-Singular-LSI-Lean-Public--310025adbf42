module

/-
`eq:periodic-bulk-field` for occupation-admissible torus configurations (App. A, L4392–L4401).

> Every admissible partial configuration `Y` of at most `N` sites satisfies
> `sup_z #(Y ∩ B(z, h_N)) ≤ m_*` and `sup_z N⁻¹ ∑_{y ∈ Y} (|z - y| ∨ h_N)^{-s} ≤ C_{K,M}`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). Encoding: `Y : Fin n → 𝕋^d` with
`torusAdm d J K M N u n Y` (all occupation limits `#(Y ∩ Q) ≤ k(2^{-j})`, `j ≤ J`, the
denominator `N` as in L4361); `h_N = 2^{-J}` with `N^{-1/s} ≤ h_N < 2 N^{-1/s}` (L4339);
`|z - y|` is the sup-norm `‖z - y‖` of `UnitAddTorus (Fin d)`. The sup-norm ball contains the
Euclidean ball and the sup-distance is at most the Euclidean one, so both displayed bounds are
the stronger forms of the source's.

* `card_near_le`: `#{l : ‖Y l - z‖ < 2^{-j}} ≤ 9^d k(2^{-j})` for `j ≤ J` (a sup-ball of radius
  `2^{-j}` meets at most `9^d` level-`j` cells; the source's `C_d`);
* `periodic_bulk_field_count`: `#{l : ‖Y l - z‖ < h_N} ≤ m_* = 9^d max(M, ⌈K 2^u⌉)`
  (uses `N h_N^u ≤ 2^u`, `s < u`);
* `periodic_bulk_field_sum`: `N⁻¹ ∑_l (‖z - Y l‖ ∨ h_N)^{-s} ≤ C_{K,M}` (dyadic shells; uses
  `N h_N^s ≥ 1` and `u > s`).
-/
public import RieszPoincare.Providers.PeriodicBulk.TorusCellGeom

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly2

open RieszPoincare.Providers.PeriodicBulk
open Finset

/-- Candidate level-`j` circle indices of points within `2^{-j}` of `z`. -/
noncomputable def nearIdx (j : ℕ) (z : UnitAddCircle) : Finset ℤ :=
  ((({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ))).image
    fun p => circIdx j z + 2 ^ j * p.1 + p.2

lemma card_nearIdx_le (j : ℕ) (z : UnitAddCircle) : (nearIdx j z).card ≤ 9 :=
  card_image_le.trans (by decide)

lemma circRep_mem (θ : UnitAddCircle) : 0 < circRep θ ∧ circRep θ ≤ 1 := by
  have h := (AddCircle.equivIoc (1 : ℝ) 0 θ).2
  simp only [Set.mem_Ioc, zero_add] at h
  exact h

lemma int_ceil_mem_of_abs_lt {x y : ℝ} (h : |x - y| < 1) :
    ⌈x⌉ - ⌈y⌉ ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [abs_lt] at h
  have h1 : ⌈y⌉ - 1 ≤ ⌈x⌉ := by
    have : ⌈y - 1⌉ ≤ ⌈x⌉ := Int.ceil_mono (by linarith)
    rwa [Int.ceil_sub_one] at this
  have h2 : ⌈x⌉ ≤ ⌈y⌉ + 1 := by
    have : ⌈x⌉ ≤ ⌈y + 1⌉ := Int.ceil_mono (by linarith)
    rwa [Int.ceil_add_one] at this
  have : ⌈x⌉ - ⌈y⌉ = -1 ∨ ⌈x⌉ - ⌈y⌉ = 0 ∨ ⌈x⌉ - ⌈y⌉ = 1 := by omega
  simpa using this

/-- A circle point within `2^{-j}` of `z` has its level-`j` index in `nearIdx j z`. -/
lemma circIdx_mem_nearIdx {j : ℕ} {θ z : UnitAddCircle} (h : ‖θ - z‖ < ((2 : ℝ) ^ j)⁻¹) :
    circIdx j θ ∈ nearIdx j z := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  set a := circRep θ
  set b := circRep z
  have ha := circRep_mem θ
  have hb := circRep_mem z
  have hθ : θ - z = ((a - b : ℝ) : UnitAddCircle) := by
    simp only [a, b, circRep]
    rw [AddCircle.coe_sub, AddCircle.coe_equivIoc, AddCircle.coe_equivIoc]
  rw [hθ, AddCircle.norm_eq] at h
  simp only [inv_one, one_mul, mul_one] at h
  set m := round (a - b)
  have hr1 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hm : m ∈ ({-1, 0, 1} : Finset ℤ) := by
    have hlt : |(m : ℝ)| < 2 := by
      have := abs_sub_abs_le_abs_sub (a - b) (m : ℝ)
      have hab : |a - b| < 1 := by rw [abs_lt]; constructor <;> linarith
      have := abs_sub_comm (a - b) (m : ℝ)
      linarith [abs_sub_abs_le_abs_sub (m : ℝ) (a - b)]
    have : |m| < 2 := by exact_mod_cast hlt
    rw [abs_lt] at this
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    simpa using this
  have hx : |(2 : ℝ) ^ j * a - ((2 : ℝ) ^ j * b + ((2 ^ j * m : ℤ) : ℝ))| < 1 := by
    have : (2 : ℝ) ^ j * a - ((2 : ℝ) ^ j * b + ((2 ^ j * m : ℤ) : ℝ)) =
        (2 : ℝ) ^ j * (a - b - m) := by push_cast; ring
    rw [this, abs_mul, abs_of_pos h2]
    calc (2 : ℝ) ^ j * |a - b - m| < 2 ^ j * ((2 : ℝ) ^ j)⁻¹ :=
          mul_lt_mul_of_pos_left h h2
      _ = 1 := mul_inv_cancel₀ h2.ne'
  have he := int_ceil_mem_of_abs_lt hx
  rw [Int.ceil_add_intCast] at he
  unfold nearIdx
  rw [mem_image]
  refine ⟨(m, ⌈(2 : ℝ) ^ j * a⌉ - (⌈(2 : ℝ) ^ j * b⌉ + 2 ^ j * m)), mem_product.2 ⟨hm, he⟩, ?_⟩
  simp only [circIdx]
  ring

variable {d : ℕ}

/-- Candidate level-`j` cell indices of points within sup-distance `2^{-j}` of `z`. -/
noncomputable def nearCells (j : ℕ) (z : UnitAddTorus (Fin d)) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => nearIdx j (z k)

lemma card_nearCells_le (j : ℕ) (z : UnitAddTorus (Fin d)) : (nearCells j z).card ≤ 9 ^ d := by
  unfold nearCells
  rw [Fintype.card_piFinset]
  calc ∏ k, (nearIdx j (z k)).card ≤ ∏ _k : Fin d, 9 :=
        Finset.prod_le_prod' fun k _ => card_nearIdx_le j (z k)
    _ = 9 ^ d := by simp

lemma torusIdx_mem_nearCells {j : ℕ} {x z : UnitAddTorus (Fin d)}
    (h : ‖x - z‖ < ((2 : ℝ) ^ j)⁻¹) : torusIdx d j x ∈ nearCells j z := by
  rw [pi_norm_lt_iff (by positivity)] at h
  exact Fintype.mem_piFinset.2 fun k => circIdx_mem_nearIdx (h k)

/-- **Local count at scale `2^{-j}`** (L4398): for an admissible `Y` and `j ≤ J`,
`#{l : ‖Y l - z‖ < 2^{-j}} ≤ 9^d k(2^{-j})`. -/
theorem card_near_le {J : ℕ} {K : ℝ} {M N : ℕ} {u : ℝ} {n : ℕ} {Y : Fin n → UnitAddTorus (Fin d)}
    (hY : torusAdm d J K M N u n Y) {j : ℕ} (hj : j ≤ J) (z : UnitAddTorus (Fin d)) :
    (univ.filter fun l => ‖Y l - z‖ < ((2 : ℝ) ^ j)⁻¹).card ≤ 9 ^ d * torusCap K M N u j := by
  classical
  have hcount : ∀ κ, cellCount (torusIdx d) j Y κ ≤ torusCap K M N u j := hY j hj
  calc (univ.filter fun l => ‖Y l - z‖ < ((2 : ℝ) ^ j)⁻¹).card
      ≤ ∑ l, if torusIdx d j (Y l) ∈ nearCells j z then 1 else 0 := by
        rw [card_filter]
        refine sum_le_sum fun l _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (torusIdx_mem_nearCells h1) h2
        · exact Nat.zero_le _
        · exact le_rfl
    _ = ∑ κ ∈ nearCells j z, cellCount (torusIdx d) j Y κ := by
        unfold cellCount
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_ite_eq]
    _ ≤ ∑ _κ ∈ nearCells j z, torusCap K M N u j := sum_le_sum fun κ _ => hcount κ
    _ = (nearCells j z).card * torusCap K M N u j := by rw [sum_const, smul_eq_mul]
    _ ≤ 9 ^ d * torusCap K M N u j := Nat.mul_le_mul_right _ (card_nearCells_le j z)


/-! ### The two displayed bounds -/

lemma two_pow_rpow (n : ℕ) (s : ℝ) : ((2 : ℝ) ^ n) ^ s = ((2 : ℝ) ^ s) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

lemma inv_rpow_neg {x : ℝ} (hx : 0 < x) (s : ℝ) : (x⁻¹) ^ (-s) = x ^ s := by
  rw [Real.rpow_neg (inv_nonneg.2 hx.le), Real.inv_rpow hx.le, inv_inv]

lemma torus_norm_lt_one (x : UnitAddTorus (Fin d)) : ‖x‖ < 1 := by
  have : ‖x‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
    have := AddCircle.norm_le_half_period (1 : ℝ) (x := x k) one_ne_zero
    simpa using this
  linarith

/-- The cap at the finest level is bounded: `k(h_N) ≤ max(M, ⌈K 2^u⌉)` when `h_N < 2N^{-1/s}`
and `u > s` (L4398: `N h_N^u ≤ 2^u`). -/
lemma torusCap_finest_le {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K) {M N : ℕ}
    (hN : 0 < N) {J : ℕ} (hJ : ((2 : ℝ) ^ J)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s))) :
    torusCap K M N u J ≤ max M ⌈K * 2 ^ u⌉₊ := by
  unfold torusCap
  refine max_le_max le_rfl (Nat.ceil_mono ?_)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : 0 < u := hs.trans hsu
  have hNp : (0 : ℝ) < N := by linarith
  set h := ((2 : ℝ) ^ J)⁻¹
  have hh : 0 < h := by positivity
  have h1 : h ^ u ≤ (2 * (N : ℝ) ^ (-(1 / s))) ^ u := Real.rpow_le_rpow hh.le hJ.le hu.le
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNp.le] at h1
  have h2 : (N : ℝ) * (N : ℝ) ^ (-(1 / s) * u) ≤ 1 := by
    rw [← Real.rpow_one_add' hNp.le (by
      have : -(1 / s) * u = -(u / s) := by ring
      rw [this]; have : 1 < u / s := (one_lt_div hs).2 hsu; linarith)]
    refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
    have : 1 ≤ u / s := ((one_lt_div hs).2 hsu).le
    have e : 1 + -(1 / s) * u = 1 - u / s := by ring
    rw [e]; linarith
  calc K * N * h ^ u ≤ K * N * (2 ^ u * (N : ℝ) ^ (-(1 / s) * u)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * 2 ^ u * ((N : ℝ) * (N : ℝ) ^ (-(1 / s) * u)) := by ring
    _ ≤ K * 2 ^ u * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K * 2 ^ u := mul_one _

/-- **`eq:periodic-bulk-field`, first bound** (L4393–L4398): for an admissible `Y` and
`h_N = 2^{-J} < 2 N^{-1/s}`, `#{l : ‖Y l - z‖ < h_N} ≤ m_* := 9^d max(M, ⌈K 2^u⌉)`. -/
theorem periodic_bulk_field_count {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K)
    {M N : ℕ} (hN : 0 < N) {J : ℕ} (hJ : ((2 : ℝ) ^ J)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s)))
    {n : ℕ} {Y : Fin n → UnitAddTorus (Fin d)} (hY : torusAdm d J K M N u n Y)
    (z : UnitAddTorus (Fin d)) :
    (univ.filter fun l => ‖Y l - z‖ < ((2 : ℝ) ^ J)⁻¹).card ≤ 9 ^ d * max M ⌈K * 2 ^ u⌉₊ :=
  (card_near_le hY le_rfl z).trans
    (Nat.mul_le_mul_left _ (torusCap_finest_le hs hsu hK hN hJ))

/-- Dyadic-shell majorant: for `ρ < 1`,
`(ρ ∨ 2^{-J})^{-s} ≤ ∑_{j ≤ J} 2^{(j+1)s} 1{ρ < 2^{-j}}`. -/
lemma max_rpow_le_shells {s : ℝ} (hs : 0 < s) (J : ℕ) {ρ : ℝ} (hρ1 : ρ < 1) :
    (max ρ ((2 : ℝ) ^ J)⁻¹) ^ (-s) ≤
      ∑ j ∈ range (J + 1), if ρ < ((2 : ℝ) ^ j)⁻¹ then ((2 : ℝ) ^ (j + 1)) ^ s else 0 := by
  have hnn : ∀ j ∈ range (J + 1),
      0 ≤ (if ρ < ((2 : ℝ) ^ j)⁻¹ then ((2 : ℝ) ^ (j + 1)) ^ s else 0) := fun j _ => by
    split_ifs <;> positivity
  by_cases hρ : ρ < ((2 : ℝ) ^ J)⁻¹
  · rw [max_eq_right hρ.le, inv_rpow_neg (by positivity)]
    refine le_trans ?_ (single_le_sum hnn (mem_range.2 (Nat.lt_succ_self J)))
    rw [if_pos hρ]
    exact Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ J))
      hs.le
  · push Not at hρ
    rw [max_eq_left hρ]
    have hJ1 : 1 ≤ J := by
      rcases Nat.eq_zero_or_pos J with h0 | h0
      · subst h0; simp at hρ; linarith
      · exact h0
    have hex : ∃ j, ((2 : ℝ) ^ (j + 1))⁻¹ ≤ ρ := ⟨J - 1, by rwa [Nat.sub_add_cancel hJ1]⟩
    classical
    set j₀ := Nat.find hex
    have hj₀ : ((2 : ℝ) ^ (j₀ + 1))⁻¹ ≤ ρ := Nat.find_spec hex
    have hj₀J : j₀ ≤ J - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel hJ1])
    have hlt : ρ < ((2 : ℝ) ^ j₀)⁻¹ := by
      rcases Nat.eq_zero_or_pos j₀ with h0 | h0
      · rw [h0]; simpa using hρ1
      · obtain ⟨k, hk⟩ : ∃ k, j₀ = k + 1 := ⟨j₀ - 1, by omega⟩
        have := Nat.find_min hex (show k < j₀ by omega)
        push Not at this
        rwa [hk]
    refine le_trans ?_ (single_le_sum hnn (mem_range.2 (by omega : j₀ < J + 1)))
    rw [if_pos hlt, ← inv_rpow_neg (by positivity : (0 : ℝ) < 2 ^ (j₀ + 1))]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hj₀ (by linarith)

/-- The constant `C_{K,M}` of the truncated-field bound. -/
noncomputable def fieldConst (d : ℕ) (s u K : ℝ) (M : ℕ) : ℝ :=
  9 ^ d * 2 ^ s * ((M + 1) * 2 ^ s / (2 ^ s - 1) + K / (1 - 2 ^ (s - u)))

/-- **`eq:periodic-bulk-field`, second bound** (L4393–L4401): for an admissible `Y`,
`N^{-1/s} ≤ h_N = 2^{-J}`, `0 < s < u`, `K ≥ 0`,
`N⁻¹ ∑_l (‖z - Y l‖ ∨ h_N)^{-s} ≤ C_{K,M} = fieldConst d s u K M`. -/
theorem periodic_bulk_field_sum {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K)
    {M N : ℕ} (hN : 0 < N) {J : ℕ} (hJ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹)
    {n : ℕ} {Y : Fin n → UnitAddTorus (Fin d)} (hY : torusAdm d J K M N u n Y)
    (z : UnitAddTorus (Fin d)) :
    (N : ℝ)⁻¹ * ∑ l, (max ‖z - Y l‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s) ≤ fieldConst d s u K M := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h2s : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
  have h2su0 : 0 < (2 : ℝ) ^ (s - u) := by positivity
  have h2su1 : (2 : ℝ) ^ (s - u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- `(2^J)^s ≤ N`
  have hJN : ((2 : ℝ) ^ s) ^ J ≤ N := by
    have := Real.rpow_le_rpow_of_nonpos (by positivity) hJ (by linarith : -s ≤ 0)
    rw [inv_rpow_neg (by positivity), ← Real.rpow_mul hNp.le] at this
    rw [← two_pow_rpow]
    simpa [inv_mul_cancel₀ hs.ne'] using this
  set w : ℕ → ℝ := fun j => ((2 : ℝ) ^ (j + 1)) ^ s with hw
  set r : ℕ → ℝ := fun j => ((2 : ℝ) ^ j)⁻¹ with hr
  -- pointwise shells, then exchange the sums
  have step1 : ∑ l, (max ‖z - Y l‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s) ≤
      ∑ j ∈ range (J + 1), w j * ((univ.filter fun l => ‖Y l - z‖ < r j).card : ℝ) := by
    calc ∑ l, (max ‖z - Y l‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s)
        ≤ ∑ l, ∑ j ∈ range (J + 1), if ‖Y l - z‖ < r j then w j else 0 := by
          refine sum_le_sum fun l _ => ?_
          rw [norm_sub_rev]
          exact max_rpow_le_shells hs J (torus_norm_lt_one _)
      _ = ∑ j ∈ range (J + 1), w j * ((univ.filter fun l => ‖Y l - z‖ < r j).card : ℝ) := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [card_filter, Nat.cast_sum, mul_sum]
          refine sum_congr rfl fun l _ => ?_
          split_ifs <;> simp
  have hcap : ∀ j, (torusCap K M N u j : ℝ) ≤ (M + 1) + K * N * (r j) ^ u := by
    intro j
    unfold torusCap
    have hx : 0 ≤ K * N * (r j) ^ u := by positivity
    rw [Nat.cast_max]
    refine max_le (by linarith [hx]) ?_
    have := Nat.ceil_lt_add_one hx
    linarith
  have step2 : ∑ j ∈ range (J + 1), w j * ((univ.filter fun l => ‖Y l - z‖ < r j).card : ℝ) ≤
      ∑ j ∈ range (J + 1), w j * (9 ^ d * ((M + 1) + K * N * (r j) ^ u)) := by
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : (univ.filter fun l => ‖Y l - z‖ < r j).card ≤ 9 ^ d * torusCap K M N u j :=
      card_near_le hY (Nat.lt_succ_iff.1 (mem_range.1 hj)) z
    have hc' : ((univ.filter fun l => ‖Y l - z‖ < r j).card : ℝ) ≤
        9 ^ d * (torusCap K M N u j : ℝ) := by exact_mod_cast hc
    exact hc'.trans (mul_le_mul_of_nonneg_left (hcap j) (by positivity))
  -- the two geometric sums
  have hwj : ∀ j, w j = 2 ^ s * ((2 : ℝ) ^ s) ^ j := by
    intro j; simp only [hw]; rw [two_pow_rpow, pow_succ]; ring
  have hwr : ∀ j, w j * (r j) ^ u = 2 ^ s * ((2 : ℝ) ^ (s - u)) ^ j := by
    intro j
    show ((2 : ℝ) ^ (j + 1)) ^ s * (((2 : ℝ) ^ j)⁻¹) ^ u = _
    rw [Real.inv_rpow (by positivity), two_pow_rpow, two_pow_rpow, pow_succ,
      Real.rpow_sub (by norm_num), div_pow]
    field_simp
  have g1 : ∑ j ∈ range (J + 1), ((2 : ℝ) ^ s) ^ j ≤ 2 ^ s * N / (2 ^ s - 1) := by
    rw [geom_sum_eq h2s.ne', div_le_div_iff_of_pos_right (by linarith), pow_succ]
    nlinarith
  have g2 : ∑ j ∈ range (J + 1), ((2 : ℝ) ^ (s - u)) ^ j ≤ 1 / (1 - 2 ^ (s - u)) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J + 1) h2su0.le h2su1
    rw [Finset.range_eq_Ico]
    exact this.trans (le_of_eq (by rw [pow_zero]))
  have step3 : ∑ j ∈ range (J + 1), w j * (9 ^ d * ((M + 1) + K * N * (r j) ^ u)) =
      9 ^ d * 2 ^ s * ((M + 1) * ∑ j ∈ range (J + 1), ((2 : ℝ) ^ s) ^ j +
        K * N * ∑ j ∈ range (J + 1), ((2 : ℝ) ^ (s - u)) ^ j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have e1 := hwj j
    have e2 := hwr j
    calc w j * (9 ^ d * ((M + 1) + K * N * r j ^ u))
        = 9 ^ d * ((M + 1) * w j + K * N * (w j * r j ^ u)) := by ring
      _ = _ := by rw [e2, e1]; ring
  have hM : (0 : ℝ) ≤ M + 1 := by positivity
  calc (N : ℝ)⁻¹ * ∑ l, (max ‖z - Y l‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s)
      ≤ (N : ℝ)⁻¹ * (9 ^ d * 2 ^ s * ((M + 1) * (2 ^ s * N / (2 ^ s - 1)) +
          K * N * (1 / (1 - 2 ^ (s - u))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (step1.trans step2).trans ?_
        rw [step3]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left g1 hM)
          (mul_le_mul_of_nonneg_left g2 (by positivity))
    _ = fieldConst d s u K M := by
        unfold fieldConst
        field_simp

end RieszPoincare.Providers.PeriodicBulk.Assembly2
