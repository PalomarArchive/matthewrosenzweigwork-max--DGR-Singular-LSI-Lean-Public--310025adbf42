import RieszPoincare.Providers.WholeRmeso.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-!
# Dyadic tails and the `N`-dependent sums of the final summation of `eq:Rmeso` (L3194–L3205)

* `summable_tailTerm`: `∑_j [J^{-2} + C(J r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u−s})] < ∞` for
  `δ > 0`, `mξ > 1`, `u > s` ("the dyadic tails … tend to zero as `r₀ ↓ 0`, as do the new tails").
* `tendsto_logPow_mul_rpow`: `(1 + log x/log 2)^7 x^{ηu−1} → 0` ("the sum of `J⁶/m_r` is
  `O((1+log N)^7 N^{-1+ηu})`").
-/

open Real Filter Topology

namespace RieszPoincare.Providers.WholeRmeso

lemma side_rpow (j : ℕ) {δ : ℝ} : side j ^ δ = ((2 : ℝ) ^ δ)⁻¹ ^ j := by
  unfold side
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow]

lemma inv_two_rpow_lt_one {δ : ℝ} (hδ : 0 < δ) : ((2 : ℝ) ^ δ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ)

lemma JJ_eq (j : ℕ) : JJ j = ((j + 1 : ℕ) : ℝ) := by unfold JJ; push_cast; ring

/-- `∑ (1+j)^P q^j < ∞` for `0 ≤ q < 1`. -/
lemma summable_JJ_pow_mul_geom (P : ℕ) {q : ℝ} (hq0 : 0 < q) (hq : q < 1) :
    Summable fun j : ℕ => JJ j ^ P * q ^ j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one P
    (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq)
  have h' := (summable_nat_add_iff 1).2 h
  refine (h'.mul_left q⁻¹).congr fun j => ?_
  simp only [JJ_eq, pow_succ]
  field_simp

lemma summable_inv_JJ_sq : Summable fun j : ℕ => (JJ j ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine h.congr fun j => ?_
  simp [JJ_eq]

lemma summable_JJ_rpow_neg {p : ℝ} (hp : 1 < p) : Summable fun j : ℕ => JJ j ^ (-p) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -p < -1))
  refine h.congr fun j => ?_
  simp [JJ_eq]

lemma JJ_rpow_le_pow (j : ℕ) {a : ℝ} : JJ j ^ a ≤ JJ j ^ (⌈a⌉₊ : ℕ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_JJ j) (Nat.le_ceil a)

/-- The `N`-independent per-level term of the final summation. -/
noncomputable def tailTerm (C B δ ξ s u : ℝ) (mexp : ℕ) (j : ℕ) : ℝ :=
  (JJ j ^ 2)⁻¹ + C * (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
    B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (u - s))

lemma tailTerm_nonneg {C B δ ξ s u : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (mexp j : ℕ) :
    0 ≤ tailTerm C B δ ξ s u mexp j := by
  unfold tailTerm
  have h1 := JJ_pos j
  have h2 := side_pos j
  have : 0 ≤ (JJ j ^ mexp) ^ (-ξ) := Real.rpow_nonneg (by positivity) _
  have : 0 ≤ (JJ j ^ mexp) ^ (s + 2) := Real.rpow_nonneg (by positivity) _
  have : 0 ≤ side j ^ δ := Real.rpow_nonneg h2.le _
  have : 0 ≤ side j ^ (u - s) := Real.rpow_nonneg h2.le _
  positivity

theorem summable_tailTerm {C B δ ξ s u : ℝ} {mexp : ℕ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hmξ : 1 < (mexp : ℝ) * ξ) (hus : s < u) (hs : 0 ≤ s) :
    Summable (tailTerm C B δ ξ s u mexp) := by
  have hq := inv_two_rpow_lt_one hδ
  have hq0 : 0 < ((2 : ℝ) ^ δ)⁻¹ := by positivity
  have hq' := inv_two_rpow_lt_one (sub_pos.2 hus)
  have hq0' : 0 < ((2 : ℝ) ^ (u - s))⁻¹ := by positivity
  -- `J r^δ`
  have s2 : Summable fun j : ℕ => JJ j * side j ^ δ := by
    refine (summable_JJ_pow_mul_geom 1 hq0 hq).congr fun j => ?_
    rw [side_rpow, pow_one]
  -- `K_j^{-ξ} = J^{-mξ}`
  have s3 : Summable fun j : ℕ => (JJ j ^ mexp) ^ (-ξ) := by
    refine (summable_JJ_rpow_neg hmξ).congr fun j => ?_
    rw [← Real.rpow_natCast_mul (JJ_pos j).le]; ring_nf
  -- `B K_j^{s+2} r^{u-s}`
  have s4 : Summable fun j : ℕ => B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (u - s) := by
    set P := ⌈(mexp : ℝ) * (s + 2)⌉₊
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      ((summable_JJ_pow_mul_geom P hq0' hq').mul_left B)
    · have := JJ_pos j
      have : 0 ≤ (JJ j ^ mexp) ^ (s + 2) := Real.rpow_nonneg (by positivity) _
      have : 0 ≤ side j ^ (u - s) := Real.rpow_nonneg (side_pos j).le _
      positivity
    · rw [mul_assoc, side_rpow]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB
      rw [← Real.rpow_natCast_mul (JJ_pos j).le]
      exact JJ_rpow_le_pow j
  unfold tailTerm
  exact summable_inv_JJ_sq.add (((s2.add s3).add s4).mul_left C)

/-- `∑_{j ∈ S} f j ≤ ∑_{i ≥ 0} f (i + j₀)` when `S ⊆ [j₀, ∞)`. -/
lemma sum_le_tail {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hf : Summable f) (S : Finset ℕ) (j₀ : ℕ)
    (hS : ∀ j ∈ S, j₀ ≤ j) : ∑ j ∈ S, f j ≤ ∑' i, f (i + j₀) := by
  have hsh : Summable fun i => f (i + j₀) := (summable_nat_add_iff j₀).2 hf
  set S' := S.image fun j => j - j₀
  have hinj : Set.InjOn (fun j => j - j₀) S := by
    intro a ha b hb hab
    have := hS a ha; have := hS b hb
    simp only at hab; omega
  calc ∑ j ∈ S, f j = ∑ i ∈ S', f (i + j₀) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.sub_add_cancel (hS j hj)]
    _ ≤ ∑' i, f (i + j₀) := hsh.sum_le_tsum _ fun i _ => hf0 _

lemma side_sq_eq (j : ℕ) : side j ^ 2 = (1 / 4 : ℝ) ^ j := by
  unfold side; rw [inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num

lemma sum_side_sq_le (S : Finset ℕ) : ∑ j ∈ S, side j ^ 2 ≤ 2 := by
  have hs : Summable fun j : ℕ => (1 / 4 : ℝ) ^ j := summable_geometric_of_lt_one (by norm_num)
    (by norm_num)
  calc ∑ j ∈ S, side j ^ 2 = ∑ j ∈ S, (1 / 4 : ℝ) ^ j := by simp_rw [side_sq_eq]
    _ ≤ ∑' j, (1 / 4 : ℝ) ^ j := hs.sum_le_tsum _ fun _ _ => by positivity
    _ = 4 / 3 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ ≤ 2 := by norm_num

/-- `(1 + log x / log 2)^7 · x^{-ε} → 0`. -/
theorem tendsto_logPow_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => (1 + Real.log x / Real.log 2) ^ 7 * x ^ (-ε)) atTop (𝓝 0) := by
  have hlo := isLittleO_log_rpow_rpow_atTop 7 hε
  have hdiv := hlo.tendsto_div_nhds_zero
  have hdiv' : Tendsto (fun x : ℝ => Real.log x ^ (7 : ℕ) / x ^ ε) atTop (𝓝 0) := by
    refine hdiv.congr fun x => ?_
    rw [← Real.rpow_natCast]; norm_num
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := (1 + (Real.log 2)⁻¹) ^ 7
  have hlim : Tendsto (fun x : ℝ => c * (Real.log x ^ (7 : ℕ) / x ^ ε)) atTop (𝓝 0) := by
    simpa using hdiv'.const_mul c
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have : 0 ≤ Real.log x := Real.log_nonneg hx
    have : 0 ≤ Real.log x / Real.log 2 := div_nonneg this hl2'.le
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hl1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
    have hb : 1 + Real.log x / Real.log 2 ≤ (1 + (Real.log 2)⁻¹) * Real.log x := by
      rw [add_mul, one_mul, div_eq_mul_inv, mul_comm (Real.log x)]; linarith
    have hb0 : 0 ≤ 1 + Real.log x / Real.log 2 := by
      have := div_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) hl2'.le; linarith
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
    calc (1 + Real.log x / Real.log 2) ^ 7 ≤ ((1 + (Real.log 2)⁻¹) * Real.log x) ^ 7 :=
          pow_le_pow_left₀ hb0 hb 7
      _ = c * Real.log x ^ 7 := by rw [mul_pow]

end RieszPoincare.Providers.WholeRmeso
