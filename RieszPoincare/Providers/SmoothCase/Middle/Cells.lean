module

public import RieszPoincare.Providers.PeriodicBulk.Assembly2.Field
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

set_option autoImplicit false

/-!
# Cube bumps and cube populations (`eq:middle#cube-population-bounds`, source L929–L944)

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), citing
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §2.5 (`sec:middle`):

* `bumpProfile` — a fixed smooth profile `ℝ → [0,1]`, `= 1` on `[-1,1]`, `= 0` off `(-2,2)`
  (a Mathlib `ContDiffBump`).
* `cellCenter d i κ` — the centre `((κ_k - 1/2) 2^{-i})_k` of the half-open dyadic cell
  `torusIdx d i ⁻¹' {κ}` (indices `κ_k ∈ [1, 2^i]`).
* `psiQ d i κ` — the bump `ψ_Q` of the grid cube `Q = (i, κ)` of side `R = 2^{-i}` (L929–L933):
  `ψ_Q(x) = ∏_k φ(sin²(π‖x_k - c_k‖) / sin²(π R/2))`.  It is a smooth periodic function of
  `x` (the profile is applied to the trigonometric polynomial `sin²(π(x_k - c_k))`), takes values
  in `[0,1]`, equals `1` on the cell `Q` (`psiQ_eq_one`) and vanishes outside the sup-ball of
  radius `2R` about the centre (`norm_sub_lt_of_psiQ_ne_zero`): "support within distance `CR` of
  the centre".  This is a proof-route choice of the "fixed smooth nonnegative bump at least one on
  its unit cube" of the source; only these properties are used.
* `nQ d i κ X = ∑_l ψ_Q(x_l)` (L933).

Proved: `cellCount_le_nQ` (`n_Q ≥ #(X ∩ Q)`), `nQ_le_card_near` and `nQ_le_of_adm`
(`n_Q ≤ 9^d k(2R)` when the level of side `2R` obeys its allowance), `nQ_le_card`.
-/

open Finset Real
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2

namespace RieszPoincare.Providers.SmoothCase.Middle

/-- The fixed smooth profile: `1` on `[-1,1]`, `0` off `(-2,2)`, values in `[0,1]`. -/
noncomputable def bumpBase : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The fixed smooth profile as a function. -/
noncomputable def bumpProfile (t : ℝ) : ℝ := bumpBase t

lemma bumpProfile_nonneg (t : ℝ) : 0 ≤ bumpProfile t := bumpBase.nonneg

lemma bumpProfile_le_one (t : ℝ) : bumpProfile t ≤ 1 := bumpBase.le_one

lemma bumpProfile_eq_one {t : ℝ} (ht : |t| ≤ 1) : bumpProfile t = 1 :=
  bumpBase.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

lemma bumpProfile_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : bumpProfile t = 0 :=
  bumpBase.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)

lemma contDiff_bumpProfile {n : ℕ∞} : ContDiff ℝ n bumpProfile := bumpBase.contDiff

lemma continuous_bumpProfile : Continuous bumpProfile := bumpBase.continuous

/-- `‖(t : 𝕋)‖ ≤ |t|`. -/
lemma norm_coe_le_abs' (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| :=
  (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := t)).trans
    (le_of_eq (Real.norm_eq_abs t))

variable {d : ℕ}

/-- The centre of the level-`i` dyadic cell with index `κ ∈ [1, 2^i]^d`. -/
noncomputable def cellCenter (d i : ℕ) (κ : Fin d → ℤ) : UnitAddTorus (Fin d) :=
  fun k => ((((κ k : ℝ) - 1 / 2) / 2 ^ i : ℝ) : UnitAddCircle)

/-- The bump `ψ_Q` of the level-`i` cube `κ` (side `R = 2^{-i}`). -/
noncomputable def psiQ (d i : ℕ) (κ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∏ k, bumpProfile (Real.sin (π * ‖x k - cellCenter d i κ k‖) ^ 2 /
    Real.sin (π / 2 ^ (i + 1)) ^ 2)

/-- `n_Q = ∑_l ψ_Q(x_l)`. -/
noncomputable def nQ {N : ℕ} (d i : ℕ) (κ : Fin d → ℤ) (X : Fin N → UnitAddTorus (Fin d)) : ℝ :=
  ∑ l, psiQ d i κ (X l)

lemma psiQ_nonneg (i : ℕ) (κ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : 0 ≤ psiQ d i κ x :=
  Finset.prod_nonneg fun _ _ => bumpProfile_nonneg _

lemma psiQ_le_one (i : ℕ) (κ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : psiQ d i κ x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => bumpProfile_nonneg _) fun _ _ => bumpProfile_le_one _

lemma continuous_psiQ (i : ℕ) (κ : Fin d → ℤ) : Continuous (psiQ d i κ) := by
  unfold psiQ
  refine continuous_finsetProd _ fun k _ => continuous_bumpProfile.comp ?_
  refine Continuous.div_const ?_ _
  refine (Real.continuous_sin.comp (continuous_const.mul ?_)).pow 2
  exact ((continuous_apply k).sub continuous_const).norm

lemma nQ_nonneg {N : ℕ} (i : ℕ) (κ : Fin d → ℤ) (X : Fin N → UnitAddTorus (Fin d)) :
    0 ≤ nQ d i κ X :=
  Finset.sum_nonneg fun _ _ => psiQ_nonneg _ _ _

lemma continuous_nQ {N : ℕ} (i : ℕ) (κ : Fin d → ℤ) :
    Continuous (fun X : Fin N → UnitAddTorus (Fin d) => nQ d i κ X) := by
  unfold nQ
  exact continuous_finsetSum _ fun l _ => (continuous_psiQ i κ).comp (continuous_apply l)

lemma sin_half_cell_pos (i : ℕ) : 0 < Real.sin (π / 2 ^ (i + 1)) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have h2 : (1 : ℝ) < 2 ^ (i + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero i)
  calc π / 2 ^ (i + 1) < π / 1 := div_lt_div_of_pos_left Real.pi_pos one_pos h2
    _ = π := div_one π

/-- A point of the level-`i` cell `κ` is within `2^{-i}/2` of its centre in each coordinate. -/
lemma norm_sub_cellCenter_le {i : ℕ} {κ : Fin d → ℤ} {x : UnitAddTorus (Fin d)}
    (h : torusIdx d i x = κ) (k : Fin d) :
    ‖x k - cellCenter d i κ k‖ ≤ 1 / 2 ^ (i + 1) := by
  have hk : circIdx i (x k) = κ k := congrFun h k
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  set a := circRep (x k) with ha
  have hc := Int.ceil_eq_iff.1 hk
  have hx : x k = ((a : ℝ) : UnitAddCircle) := by
    simp only [a, circRep, AddCircle.coe_equivIoc]
  rw [hx, cellCenter, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs' _).trans ?_
  have heq : a - ((κ k : ℝ) - 1 / 2) / 2 ^ i = (2 ^ i * a - κ k + 1 / 2) / 2 ^ i := by
    field_simp; ring
  rw [heq, abs_div, abs_of_pos h2, pow_succ, div_le_div_iff₀ h2 (by positivity)]
  have h1 : |2 ^ i * a - (κ k : ℝ) + 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  calc |2 ^ i * a - (κ k : ℝ) + 1 / 2| * (2 ^ i * 2) ≤ 1 / 2 * (2 ^ i * 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 * 2 ^ i := by ring

/-- `ψ_Q = 1` on the cell `Q`. -/
lemma psiQ_eq_one {i : ℕ} {κ : Fin d → ℤ} {x : UnitAddTorus (Fin d)} (h : torusIdx d i x = κ) :
    psiQ d i κ x = 1 := by
  unfold psiQ
  refine Finset.prod_eq_one fun k _ => bumpProfile_eq_one ?_
  set n := ‖x k - cellCenter d i κ k‖
  have hn0 : 0 ≤ n := norm_nonneg _
  have hn := norm_sub_cellCenter_le h k
  have hρ := sin_half_cell_pos i
  have hle1 : 1 / 2 ^ (i + 1) ≤ (1 : ℝ) / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsin0 : 0 ≤ Real.sin (π * n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsinle : Real.sin (π * n) ≤ Real.sin (π / 2 ^ (i + 1)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) / 2 ^ (i + 1) * 2 ≤ 1 := by linarith [hle1]
      have h' : π * 2 ≤ π * 2 ^ (i + 1) := by
        have h22 : (2 : ℝ) ≤ 2 ^ (i + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [Real.pi_pos]
      linarith
    · calc π * n ≤ π * (1 / 2 ^ (i + 1)) := mul_le_mul_of_nonneg_left hn Real.pi_pos.le
        _ = π / 2 ^ (i + 1) := by ring
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact pow_le_pow_left₀ hsin0 hsinle 2

/-- Support of `ψ_Q`: if `ψ_Q(x) ≠ 0` then `x` lies within sup-distance `< 2 R` of the centre. -/
lemma norm_sub_lt_of_psiQ_ne_zero {i : ℕ} {κ : Fin d → ℤ} {x : UnitAddTorus (Fin d)}
    (h : psiQ d i κ x ≠ 0) : ‖x - cellCenter d i κ‖ < 2 / 2 ^ i := by
  rw [pi_norm_lt_iff (by positivity)]
  intro k
  simp only [Pi.sub_apply]
  set n := ‖x k - cellCenter d i κ k‖ with hn
  have hfac : bumpProfile (Real.sin (π * n) ^ 2 / Real.sin (π / 2 ^ (i + 1)) ^ 2) ≠ 0 := by
    intro h0
    exact h (Finset.prod_eq_zero (Finset.mem_univ k) h0)
  have hρ := sin_half_cell_pos i
  have ht : Real.sin (π * n) ^ 2 / Real.sin (π / 2 ^ (i + 1)) ^ 2 < 2 := by
    by_contra hc
    rw [not_lt] at hc
    exact hfac (bumpProfile_eq_zero (by rw [abs_of_nonneg (by positivity)]; exact hc))
  rw [div_lt_iff₀ (by positivity)] at ht
  have hn0 : 0 ≤ n := norm_nonneg _
  have hnh : n ≤ 1 / 2 := by
    have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x k - cellCenter d i κ k)
      one_ne_zero
    simpa using this
  -- Jordan: `2 n ≤ sin (π n)`
  have hJ : 2 * n ≤ Real.sin (π * n) := by
    have := Real.mul_le_sin (x := π * n) (by positivity) (by nlinarith [Real.pi_pos])
    have hpi := Real.pi_pos
    calc 2 * n = 2 / π * (π * n) := by field_simp
      _ ≤ _ := this
  have hS : Real.sin (π / 2 ^ (i + 1)) ≤ π / 2 ^ (i + 1) := Real.sin_le (by positivity)
  have h4 : (2 * n) ^ 2 < 2 * (π / 2 ^ (i + 1)) ^ 2 := by
    calc (2 * n) ^ 2 ≤ Real.sin (π * n) ^ 2 := pow_le_pow_left₀ (by positivity) hJ 2
      _ < 2 * Real.sin (π / 2 ^ (i + 1)) ^ 2 := ht
      _ ≤ 2 * (π / 2 ^ (i + 1)) ^ 2 := by
          gcongr
  have hpi4 : π < 4 := by linarith [Real.pi_lt_d2]
  have h5 : n ^ 2 < (2 / 2 ^ i) ^ 2 := by
    have e1 : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
    have e2 : 2 * (π / 2 ^ (i + 1)) ^ 2 = π ^ 2 / (2 * (2 ^ i) ^ 2) := by
      rw [pow_succ]; field_simp; ring
    have e3 : (2 / 2 ^ i : ℝ) ^ 2 = 4 / (2 ^ i) ^ 2 := by rw [div_pow]; norm_num
    rw [e1, e2] at h4
    rw [e3]
    have hpos : (0 : ℝ) < (2 ^ i) ^ 2 := by positivity
    have : π ^ 2 / (2 * (2 ^ i) ^ 2) ≤ 16 / (2 * (2 ^ i) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Real.pi_pos]
    have h16 : (16 : ℝ) / (2 * (2 ^ i) ^ 2) = 4 * (2 / (2 ^ i) ^ 2) := by field_simp; ring
    have : n ^ 2 < 2 / (2 ^ i) ^ 2 := by nlinarith
    calc n ^ 2 < 2 / (2 ^ i) ^ 2 := this
      _ ≤ 4 / (2 ^ i) ^ 2 := div_le_div_of_nonneg_right (by norm_num) hpos.le
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h5

/-- `n_Q ≥ #(X ∩ Q)`. -/
lemma cellCount_le_nQ {N : ℕ} (i : ℕ) (κ : Fin d → ℤ) (X : Fin N → UnitAddTorus (Fin d)) :
    (cellCount (torusIdx d) i X κ : ℝ) ≤ nQ d i κ X := by
  unfold cellCount nQ
  push_cast
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · exact le_of_eq (psiQ_eq_one h).symm
  · exact psiQ_nonneg _ _ _

/-- `n_Q ≤ N`. -/
lemma nQ_le_card {N : ℕ} (i : ℕ) (κ : Fin d → ℤ) (X : Fin N → UnitAddTorus (Fin d)) :
    nQ d i κ X ≤ N := by
  unfold nQ
  calc ∑ l, psiQ d i κ (X l) ≤ ∑ _l : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => psiQ_le_one _ _ _
    _ = N := by simp

/-- `n_Q` is at most the number of labels within sup-distance `2R` of the centre. -/
lemma nQ_le_card_near {N : ℕ} (i : ℕ) (κ : Fin d → ℤ) (X : Fin N → UnitAddTorus (Fin d)) :
    nQ d i κ X ≤
      ((univ.filter fun l => ‖X l - cellCenter d i κ‖ < 2 / 2 ^ i).card : ℝ) := by
  unfold nQ
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · exact psiQ_le_one _ _ _
  · by_contra hc
    rw [not_le] at hc
    exact h (norm_sub_lt_of_psiQ_ne_zero (ne_of_gt (lt_of_le_of_lt le_rfl hc)))

lemma two_div_pow_succ (i : ℕ) : (2 : ℝ) / 2 ^ (i + 1) = ((2 : ℝ) ^ i)⁻¹ := by
  rw [pow_succ]; field_simp

/-- **Cube population** (L939–L944): if the level of side `2R` (`R = 2^{-(i+1)}`) obeys its
allowance `k(2R)` (as part of `torusAdm` down to level `J ≥ i`), then
`n_Q ≤ 9^d k(2R)` for every cube `Q` of side `R`. -/
lemma nQ_le_of_adm {J : ℕ} {K : ℝ} {M N : ℕ} {u : ℝ} {X : Fin N → UnitAddTorus (Fin d)}
    (hX : torusAdm d J K M N u N X) {i : ℕ} (hi : i ≤ J) (κ : Fin d → ℤ) :
    nQ d (i + 1) κ X ≤ 9 ^ d * (torusCap K M N u i : ℝ) := by
  refine (nQ_le_card_near (i + 1) κ X).trans ?_
  rw [two_div_pow_succ]
  have := card_near_le hX hi (cellCenter d (i + 1) κ)
  exact_mod_cast this

end RieszPoincare.Providers.SmoothCase.Middle
