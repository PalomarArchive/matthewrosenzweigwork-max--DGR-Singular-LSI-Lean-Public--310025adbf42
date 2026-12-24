module

/-
Geometry of the dyadic torus cells of `TorusCells.lean` (App. A, L4446–L4451 and L4533–L4538):

* `torusIdx_nest`: the cells are nested — points sharing a level-`j` cell share every coarser
  level-`j'` cell (`j' ≤ j`);
* `torusIdx_norm_lt`: points sharing a level-`j` cell are at sup-distance `< 2^{-j}`;
* `torusCap_level_le`: a level with `k_j ≤ N + 1` (`N ≥ 1`) has `2^{-j} ≤ L₀ = (2/K)^{1/u}`
  ("such a cell has side at most `L_0`, since `k(r) ≤ N + 1`").
-/
public import RieszPoincare.Providers.PeriodicBulk.Thresholds

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open Set

/-- Ceilings of reals in the same unit cell stay together after division by `m ≥ 1`. -/
lemma ceil_div_eq_of_ceil_eq {x y : ℝ} (m : ℕ) (hm : 0 < m) (h : ⌈x⌉ = ⌈y⌉) :
    ⌈x / m⌉ = ⌈y / m⌉ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set n := ⌈x⌉
  set c := ⌈x / m⌉
  have hx := Int.ceil_eq_iff.1 (rfl : ⌈x⌉ = n)
  have hy := Int.ceil_eq_iff.1 h.symm
  have hc := Int.ceil_eq_iff.1 (rfl : ⌈x / m⌉ = c)
  have h1 : x ≤ c * m := by have := hc.2; rwa [div_le_iff₀ hmr] at this
  have h2 : (c - 1) * m < x := by have := hc.1; rwa [lt_div_iff₀ hmr] at this
  have i1 : n - 1 < c * (m : ℤ) := by
    have : ((n - 1 : ℤ) : ℝ) < ((c * (m : ℤ) : ℤ) : ℝ) := by push_cast; linarith [hx.1]
    exact_mod_cast this
  have i2 : (c - 1) * (m : ℤ) < n := by
    have : (((c - 1) * (m : ℤ) : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith [hx.2]
    exact_mod_cast this
  have i1' : (n : ℝ) ≤ c * m := by
    have : n ≤ c * (m : ℤ) := by omega
    exact_mod_cast this
  have i2' : ((c - 1 : ℤ) : ℝ) * m ≤ n - 1 := by
    have : (c - 1) * (m : ℤ) ≤ n - 1 := by omega
    exact_mod_cast this
  symm
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ hmr]; push_cast at i2'; linarith [hy.1]
  · rw [div_le_iff₀ hmr]; linarith [hy.2]

/-- Nested circle cells. -/
lemma circIdx_nest {j j' : ℕ} (hj : j' ≤ j) {θ θ' : UnitAddCircle}
    (h : circIdx j θ = circIdx j θ') : circIdx j' θ = circIdx j' θ' := by
  unfold circIdx at h ⊢
  have key := ceil_div_eq_of_ceil_eq (2 ^ (j - j')) (by positivity) h
  have e : ∀ r : ℝ, (2 : ℝ) ^ j * r / ((2 ^ (j - j') : ℕ) : ℝ) = (2 : ℝ) ^ j' * r := by
    intro r
    have : (2 : ℝ) ^ j = 2 ^ j' * 2 ^ (j - j') := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp
  rwa [e, e] at key

/-- **Nested torus cells**. -/
lemma torusIdx_nest (d : ℕ) (j j' : ℕ) (z v : UnitAddTorus (Fin d)) (hj : j' ≤ j)
    (h : torusIdx d j z = torusIdx d j v) : torusIdx d j' z = torusIdx d j' v := by
  funext k
  exact circIdx_nest hj (congrFun h k)

/-- Points of a common level-`j` arc are at distance `< 2^{-j}`. -/
lemma circIdx_norm_lt {j : ℕ} {θ θ' : UnitAddCircle} (h : circIdx j θ = circIdx j θ') :
    ‖θ - θ'‖ < ((2 : ℝ) ^ j)⁻¹ := by
  unfold circIdx at h
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hx := Int.ceil_eq_iff.1 (rfl : ⌈(2 : ℝ) ^ j * circRep θ⌉ = _)
  have hy := Int.ceil_eq_iff.1 h.symm
  have hθ : θ - θ' = ((circRep θ - circRep θ' : ℝ) : UnitAddCircle) := by
    unfold circRep
    rw [AddCircle.coe_sub, AddCircle.coe_equivIoc, AddCircle.coe_equivIoc]
  rw [hθ]
  refine (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
    (m := circRep θ - circRep θ')).trans_lt ?_
  rw [Real.norm_eq_abs, abs_lt]
  constructor
  · rw [neg_lt, ← mul_lt_mul_iff_of_pos_left h2, mul_inv_cancel₀ h2.ne']
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  · rw [← mul_lt_mul_iff_of_pos_left h2, mul_inv_cancel₀ h2.ne']
    nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- **Cell diameter**: points of a common level-`j` cell are at sup-distance `< 2^{-j}`. -/
lemma torusIdx_norm_lt (d : ℕ) (j : ℕ) (z v : UnitAddTorus (Fin d))
    (h : torusIdx d j z = torusIdx d j v) : ‖z - v‖ < ((2 : ℝ) ^ j)⁻¹ := by
  rw [pi_norm_lt_iff (by positivity)]
  intro k
  exact circIdx_norm_lt (congrFun h k)

/-- **Side bound** (L4449–L4451): if `k_j ≤ N + 1`, `N ≥ 1`, then `2^{-j} ≤ (2/K)^{1/u}`. -/
lemma torusCap_level_le (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N) (u : ℝ) (hu : 0 < u)
    (j : ℕ) (hj : torusCap K M N u j ≤ N + 1) : ((2 : ℝ) ^ j)⁻¹ ≤ (2 / K) ^ (1 / u) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set y : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hy0 : 0 < y := by positivity
  have hk := torusCap_ge K M N u j
  have h1 : K * N * y ^ u ≤ 2 * N := by
    have : (torusCap K M N u j : ℝ) ≤ N + 1 := by exact_mod_cast hj
    linarith
  have h2 : y ^ u ≤ 2 / K := by
    rw [le_div_iff₀ hK]
    have hyu := Real.rpow_pos_of_pos hy0 u
    nlinarith
  have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hy0 u).le h2 (by positivity : 0 ≤ 1 / u)
  rwa [← Real.rpow_mul hy0.le, mul_one_div_cancel hu.ne', Real.rpow_one] at this

end RieszPoincare.Providers.PeriodicBulk
