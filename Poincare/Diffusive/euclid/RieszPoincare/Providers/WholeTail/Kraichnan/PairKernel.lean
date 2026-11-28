import RieszPoincare.Providers.WholeTail.Kraichnan.PairSecond
import RieszPoincare.Providers.WholeTail.Kraichnan.CMBounds
import RieszPoincare.Providers.WholeTail.KraichnanContractionApplication
import RieszPoincare.Providers.WholeTail.PilotCopy.RieszPowHessian
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The truncated homogeneous pair kernel (core of `eq:whole-softmax-pair`)

For `G(z) = |z|^{-s}` and `B = D²G(z)` put
`T_M(z) = ∑_{ab} B_{ab} ∫_{1≤|k|≤M} incrIntegrand(z, e_a, e_b)` (the `2h(x)h(y)`-coefficient in
`wSum_config_pair`).  With `d = n+1`, `ξ = 2+s−t`, `d−2 < s < t < d`:

  `−T_M(z) ≥ K|z|^{-t} − C_L|z|^{-s} − C_q|z|^{-s-2} min(2ρ(M), S|z|^ξ)`   (`M ≥ 1`, `z ≠ 0`),

where `K = c_ξ s (d−1)(d−t)/(d+ξ−1) > 0` is the full-frequency contraction
(`incrementTensorForm` + `kraichnanContractionApplication`), `C_L|z|^{-s}` bounds the omitted
low frequencies `|k| < 1` (`1−cos u ≤ u²/2`, `∫_{|k|<1}|k|^{2−d−ξ} < ∞`), and the last term bounds
the omitted high frequencies `|k| > M`, with `ρ(M) = ∫_{|k|>M}|k|^{-d-ξ} → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `|k|^{-d-ξ}(1 − cos k·z)`. -/
noncomputable def wcos (n : ℕ) (ξ : ℝ) (z k : E n) : ℝ :=
  ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (1 - Real.cos ⟪k, z⟫)

lemma wcos_nonneg (ξ : ℝ) (z k : E n) : 0 ≤ wcos n ξ z k :=
  mul_nonneg (by positivity) (by linarith [Real.cos_le_one ⟪k, z⟫])

lemma sum_sq_inner_single (k : E n) :
    ∑ a : Fin (n + 1), ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ ^ 2 = ‖k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_single_right']; ring

lemma inner_single_single (a b : Fin (n + 1)) :
    ⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ =
      if a = b then 1 else 0 := by
  rw [inner_single_right']
  simp [PiLp.single_apply, eq_comm]

lemma sum_incr_diag (ξ : ℝ) (z k : E n) :
    ∑ a, incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) k =
      n * wcos n ξ z k := by
  unfold incrIntegrand wcos
  rcases eq_or_ne k 0 with hk | hk
  · subst hk; simp
  have hk2 : ‖k‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hk; positivity
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [inner_single_single, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have : ∑ a : Fin (n + 1), ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ *
      ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ / ‖k‖ ^ 2 = 1 := by
    rw [← Finset.sum_div]; simp_rw [← sq]; rw [sum_sq_inner_single]; exact div_self hk2
  rw [this]; push_cast; ring

lemma integrable_wcos (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (z : E n) :
    Integrable (wcos n ξ z) := by
  rcases eq_or_ne z 0 with hz | hz
  · subst hz
    have : wcos n ξ 0 = fun _ => 0 := by funext k; simp [wcos]
    rw [this]; exact integrable_zero _ _ _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI : Integrable fun k => ∑ a, incrIntegrand n ξ z (EuclideanSpace.single a 1)
      (EuclideanSpace.single a 1) k :=
    integrable_finsetSum _ fun a _ => (incrementTensorForm hn hξ0 hξ2 hz _ _).1
  refine (hI.const_mul (n : ℝ)⁻¹).congr (Eventually.of_forall fun k => ?_)
  simp only [sum_incr_diag]; field_simp

/-- `n ∫|k|^{-d-ξ}(1−cos k·z) dk ≤ (n+1) c_ξ |z|^ξ`. -/
lemma integral_wcos_le (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (z : E n) :
    n * ∫ k, wcos n ξ z k ≤ (n + 1) * cxi n ξ * ‖z‖ ^ ξ := by
  rcases eq_or_ne z 0 with hz | hz
  · subst hz; simp [wcos, Real.zero_rpow hξ0.ne']
  have hc := (cxi_pos hn hξ0 hξ2).le
  have e : n * ∫ k, wcos n ξ z k = ∑ a, ∫ k, incrIntegrand n ξ z (EuclideanSpace.single a 1)
      (EuclideanSpace.single a 1) k := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun a _ =>
      (incrementTensorForm hn hξ0 hξ2 hz _ _).1]
    simp only [sum_incr_diag]
  rw [e]
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ - 1 := by push_cast; linarith
  calc ∑ a, ∫ k, incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) k
      ≤ ∑ _a : Fin (n + 1), cxi n ξ * ‖z‖ ^ ξ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [(incrementTensorForm hn hξ0 hξ2 hz _ _).2, inner_single_single, if_pos rfl]
        have : 0 ≤ ξ / (((n + 1 : ℕ) : ℝ) + ξ - 1) * (⟪z, EuclideanSpace.single a 1⟫ / ‖z‖) *
            (⟪z, EuclideanSpace.single a 1⟫ / ‖z‖) := by
          rw [mul_assoc]; exact mul_nonneg (div_nonneg hξ0.le hden.le) (mul_self_nonneg _)
        have h2 : 0 ≤ cxi n ξ * ‖z‖ ^ ξ := by positivity
        nlinarith
    _ = (n + 1) * cxi n ξ * ‖z‖ ^ ξ := by simp; ring

/-- Hessian of `|·|^{-s}`. -/
noncomputable def hessG (n : ℕ) (s : ℝ) (z : E n) : (E n) →L[ℝ] (E n) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ fun y : E n => ‖y‖ ^ (-s)) z

/-- The contracted increment integrand `∑_{ab} B_{ab} incrIntegrand(z,e_a,e_b)`. -/
noncomputable def contrI (n : ℕ) (ξ s : ℝ) (z k : E n) : ℝ :=
  ∑ a, ∑ b, hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
    incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k

lemma sum_sum_single_mul (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ a, ∑ b, f a b * ⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ =
      ∑ a, f a a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [inner_single_single, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- Pointwise: `|∑_{ab} B_{ab} incr_{ab}| ≤ s(n+s+2)|z|^{-s-2}|k|^{-d-ξ}(1−cos k·z)`. -/
lemma abs_contrI_le {ξ s : ℝ} (hs : 0 < s) {z : E n} (hz : z ≠ 0) (k : E n) :
    |contrI n ξ s z k| ≤ s * (n + s + 2) * ‖z‖ ^ (-s - 2) * wcos n ξ z k := by
  rcases eq_or_ne k 0 with hk | hk
  · subst hk; simp [contrI, incrIntegrand, wcos]
  have hkp : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set α := -s * ‖z‖ ^ (-s - 2)
  set β := -s * (-s - 2) * ‖z‖ ^ (-s - 4)
  have hB : ∀ u v : E n, hessG n s z u v = α * ⟪u, v⟫ + β * ⟪z, u⟫ * ⟪z, v⟫ := by
    intro u v
    unfold hessG
    rw [RieszPilot.fderiv_fderiv_norm_rpow_apply (-s) hz u v]
  -- the contraction in closed form
  have hsum : contrI n ξ s z k = wcos n ξ z k *
      (α * n + β * (‖z‖ ^ 2 - ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2)) := by
    unfold contrI incrIntegrand wcos
    simp only [hB]
    have hk2 : ‖k‖ ^ 2 ≠ 0 := by positivity
    have s1 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (α * ⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ +
          β * ⟪z, EuclideanSpace.single a 1⟫ * ⟪z, EuclideanSpace.single b 1⟫) *
        (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (1 - Real.cos ⟪k, z⟫) *
          (⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ -
            ⟪k, EuclideanSpace.single a 1⟫ * ⟪k, EuclideanSpace.single b 1⟫ / ‖k‖ ^ 2)) =
        ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (1 - Real.cos ⟪k, z⟫) *
          (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            (α * ⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ +
              β * ⟪z, EuclideanSpace.single a 1⟫ * ⟪z, EuclideanSpace.single b 1⟫) *
            (⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ -
              ⟪k, EuclideanSpace.single a 1⟫ * ⟪k, EuclideanSpace.single b 1⟫ / ‖k‖ ^ 2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [s1]
    congr 1
    -- evaluate the finite sums
    have hzz : ∑ a : Fin (n + 1), ⟪z, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ ^ 2 = ‖z‖ ^ 2 :=
      sum_sq_inner_single z
    have hkk : ∑ a : Fin (n + 1), ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ ^ 2 = ‖k‖ ^ 2 :=
      sum_sq_inner_single k
    have hzk : ∑ a : Fin (n + 1), ⟪z, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ *
        ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ = ⟪z, k⟫ := by
      rw [inner_eq_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [inner_single_right']
    have expand : ∀ a b : Fin (n + 1),
        (α * ⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ +
          β * ⟪z, EuclideanSpace.single a 1⟫ * ⟪z, EuclideanSpace.single b 1⟫) *
        (⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ -
          ⟪k, EuclideanSpace.single a 1⟫ * ⟪k, EuclideanSpace.single b 1⟫ / ‖k‖ ^ 2) =
        (α - α * ⟪k, EuclideanSpace.single a 1⟫ * ⟪k, EuclideanSpace.single b 1⟫ / ‖k‖ ^ 2 +
          β * ⟪z, EuclideanSpace.single a 1⟫ * ⟪z, EuclideanSpace.single b 1⟫) *
          ⟪(EuclideanSpace.single a (1 : ℝ) : E n), EuclideanSpace.single b 1⟫ -
        β * (⟪z, EuclideanSpace.single a 1⟫ * ⟪k, EuclideanSpace.single a 1⟫) *
          (⟪z, EuclideanSpace.single b 1⟫ * ⟪k, EuclideanSpace.single b 1⟫) / ‖k‖ ^ 2 := by
      intro a b
      rw [inner_single_single]
      split_ifs with h
      · subst h; ring
      · ring
    simp only [expand, Finset.sum_sub_distrib, sum_sum_single_mul]
    have e2 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        β * (⟪z, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ * ⟪k, EuclideanSpace.single a 1⟫) *
          (⟪z, EuclideanSpace.single b 1⟫ * ⟪k, EuclideanSpace.single b 1⟫) / ‖k‖ ^ 2 =
        β * ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2 := by
      have hsq : (∑ a : Fin (n + 1), ⟪z, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ *
          ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫) ^ 2 =
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            (⟪z, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ * ⟪k, EuclideanSpace.single a 1⟫) *
            (⟪z, EuclideanSpace.single b 1⟫ * ⟪k, EuclideanSpace.single b 1⟫) := by
        rw [sq, Finset.sum_mul_sum]
      rw [← hzk, hsq, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by ring
    rw [e2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e3 : ∑ a : Fin (n + 1), α * ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ *
        ⟪k, EuclideanSpace.single a 1⟫ / ‖k‖ ^ 2 = α := by
      have : ∑ a : Fin (n + 1), α * ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ *
          ⟪k, EuclideanSpace.single a 1⟫ / ‖k‖ ^ 2 =
          α / ‖k‖ ^ 2 * ∑ a : Fin (n + 1), ⟪k, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hkk]; field_simp
    have e4 : ∑ a : Fin (n + 1), β * ⟪z, (EuclideanSpace.single a (1 : ℝ) : E n)⟫ *
        ⟪z, EuclideanSpace.single a 1⟫ = β * ‖z‖ ^ 2 := by
      rw [← hzz, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e3, e4]; push_cast; ring
  rw [hsum, abs_mul, abs_of_nonneg (wcos_nonneg ξ z k), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (wcos_nonneg ξ z k)
  -- `0 ≤ |z|² − (z·k)²/|k|² ≤ |z|²`
  have hcs : ⟪z, k⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖k‖ ^ 2 := by
    have := abs_real_inner_le_norm z k
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hq0 : 0 ≤ ‖z‖ ^ 2 - ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; exact hcs
  have hq1 : ‖z‖ ^ 2 - ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have : 0 ≤ ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2 := by positivity
    linarith
  have hp4 : ‖z‖ ^ (-s - 4) * ‖z‖ ^ 2 = ‖z‖ ^ (-s - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hzp]; norm_num; ring_nf
  have hp2 : 0 < ‖z‖ ^ (-s - 2) := Real.rpow_pos_of_pos hzp _
  have hp4' : 0 < ‖z‖ ^ (-s - 4) := Real.rpow_pos_of_pos hzp _
  have hα : |α * n| = s * n * ‖z‖ ^ (-s - 2) := by
    simp only [α]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos hp2,
      abs_of_nonneg (Nat.cast_nonneg n)]; ring
  have hβ : |β * (‖z‖ ^ 2 - ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2)| ≤ s * (s + 2) * ‖z‖ ^ (-s - 2) := by
    have hβv : β = s * (s + 2) * ‖z‖ ^ (-s - 4) := by simp only [β]; ring
    rw [hβv, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hq0, ← hp4]
    calc s * (s + 2) * ‖z‖ ^ (-s - 4) * (‖z‖ ^ 2 - ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2)
        ≤ s * (s + 2) * ‖z‖ ^ (-s - 4) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = _ := by ring
  calc |α * n + β * (‖z‖ ^ 2 - ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2)|
      ≤ |α * n| + |β * (‖z‖ ^ 2 - ⟪z, k⟫ ^ 2 / ‖k‖ ^ 2)| := abs_add_le _ _
    _ ≤ s * n * ‖z‖ ^ (-s - 2) + s * (s + 2) * ‖z‖ ^ (-s - 2) := by rw [hα]; linarith
    _ = s * (n + s + 2) * ‖z‖ ^ (-s - 2) := by ring

lemma integrable_contrI (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (s : ℝ) {z : E n}
    (hz : z ≠ 0) : Integrable (contrI n ξ s z) :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (incrementTensorForm hn hξ0 hξ2 hz _ _).1.const_mul _

/-- **Full-frequency contraction**: `∫ ∑_{ab} B_{ab} incr_{ab} = −K|z|^{-t}`. -/
theorem integral_contrI (hn : 1 ≤ n) {s t ξ : ℝ} (hs : ((n + 1 : ℕ) : ℝ) - 2 < s)
    (hst : s < t) (htd : t < ((n + 1 : ℕ) : ℝ)) (hξ : ξ = 2 + s - t) {z : E n} (hz : z ≠ 0) :
    ∫ k, contrI n ξ s z k = -(cxi n ξ * s * n * (((n + 1 : ℕ) : ℝ) - t) /
      (((n + 1 : ℕ) : ℝ) + ξ - 1)) * ‖z‖ ^ (-t) := by
  have hξ0 : 0 < ξ := by rw [hξ]; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  have hsd : s < ((n + 1 : ℕ) : ℝ) := hst.trans htd
  have hd2 : 2 ≤ n + 1 := by omega
  unfold contrI
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (incrementTensorForm hn hξ0 hξ2 hz _ _).1.const_mul _]
  simp_rw [integral_finsetSum _ fun b _ => (incrementTensorForm hn hξ0 hξ2 hz _ _).1.const_mul _,
    integral_const_mul, (incrementTensorForm hn hξ0 hξ2 hz _ _).2]
  have hK := (kraichnanContractionApplication (n + 1) hd2 s t ξ 1 (cxi n ξ) 0 hs hsd one_pos hst
    htd hξ (cxi_pos hn hξ0 hξ2) 0 z hz).1
  dsimp only at hK
  simp only [zero_mul, Real.exp_zero, mul_one, one_mul] at hK
  have hnat : (((n + 1 : ℕ) : ℝ) - 1) = n := by push_cast; ring
  rw [hnat] at hK
  rw [← hK]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [inner_single_single]
  simp only [hessG, inner_single_right', Matrix.one_apply]
  split_ifs <;> ring

/-- The low-frequency constant `∫_{|k|<1}|k|^{2−d−ξ} dk`. -/
noncomputable def lowC (n : ℕ) (ξ : ℝ) : ℝ :=
  ∫ k in Metric.ball (0 : E n) 1, ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))

lemma integrableOn_low {ξ : ℝ} (hξ2 : ξ < 2) :
    IntegrableOn (fun k : E n => ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))) (Metric.ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := ((n + 1 : ℕ) : ℝ) + ξ - 2)
    (by simp) (by simp; linarith) (Eventually.of_forall fun k => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    exact le_of_eq (by ring_nf)
  · exact (by fun_prop : Measurable fun k : E n =>
      ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))).aestronglyMeasurable

/-- The tail `ρ(M) = ∫_{|k|>M}|k|^{-d-ξ} dk`. -/
noncomputable def tailR (n : ℕ) (ξ M : ℝ) : ℝ :=
  ∫ k, {k : E n | M < ‖k‖}.indicator (fun k => ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ))) k

lemma measurableSet_gt (M : ℝ) : MeasurableSet {k : E n | M < ‖k‖} :=
  measurableSet_lt measurable_const measurable_norm

lemma rpow_le_bracket_of_one_le {ξ : ℝ} (hξ : 0 ≤ ξ) {k : E n} (hk : 1 ≤ ‖k‖) :
    ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) ≤
      2 ^ (((n + 1 : ℕ) : ℝ) + ξ) * (1 + ‖k‖) ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
  have := annW_le_bracket (n := n) hξ ‖k‖ k
  unfold annW at this
  rwa [indicator_of_mem (show ‖k‖ ∈ Icc 1 ‖k‖ from ⟨hk, le_rfl⟩)] at this

lemma integrable_tail {ξ : ℝ} (hξ : 0 < ξ) {M : ℝ} (hM : 1 ≤ M) :
    Integrable fun k : E n =>
      {k : E n | M < ‖k‖}.indicator (fun k => ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ))) k := by
  refine ((integrable_bracket (n := n) hξ).const_mul (2 ^ (((n + 1 : ℕ) : ℝ) + ξ))).mono'
    ((Measurable.indicator (by fun_prop) (measurableSet_gt M)).aestronglyMeasurable)
    (Eventually.of_forall fun k => ?_)
  by_cases hk : M < ‖k‖
  · rw [indicator_of_mem (show k ∈ {k : E n | M < ‖k‖} from hk), Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact rpow_le_bracket_of_one_le hξ.le (by linarith)
  · rw [indicator_of_notMem (show k ∉ {k : E n | M < ‖k‖} from hk), norm_zero]; positivity

lemma tailR_nonneg (ξ M : ℝ) : 0 ≤ tailR n ξ M :=
  integral_nonneg fun k => indicator_nonneg (fun _ _ => by positivity) _

/-- **`ρ(M) → 0` as `M → ∞`.** -/
theorem tendsto_tailR {ξ : ℝ} (hξ : 0 < ξ) : Tendsto (tailR n ξ) atTop (𝓝 0) := by
  have hg := (integrable_bracket (n := n) hξ).const_mul (2 ^ (((n + 1 : ℕ) : ℝ) + ξ))
  have := tendsto_integral_filter_of_dominated_convergence
    (fun k : E n => (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) + ξ) * (1 + ‖k‖) ^ (-(((n + 1 : ℕ) : ℝ) + ξ)))
    (F := fun M k => {k : E n | M < ‖k‖}.indicator (fun k => ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ))) k)
    (f := fun _ => 0) (l := atTop)
    (Eventually.of_forall fun M =>
      (Measurable.indicator (by fun_prop) (measurableSet_gt M)).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 1] with M hM
      refine Eventually.of_forall fun k => ?_
      by_cases hk : M < ‖k‖
      · rw [indicator_of_mem (show k ∈ {k : E n | M < ‖k‖} from hk), Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        exact rpow_le_bracket_of_one_le hξ.le (by linarith)
      · rw [indicator_of_notMem (show k ∉ {k : E n | M < ‖k‖} from hk), norm_zero]; positivity)
    hg
    (Eventually.of_forall fun k => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖k‖] with M hM
      rw [indicator_of_notMem (show k ∉ {k : E n | M < ‖k‖} from not_lt.mpr hM)])
  rwa [integral_zero] at this

/-- `(1 − 1_{[1,M]}(|k|)) |k|^{-d-ξ}(1−cos k·z) ≤ 1_{|k|<1}(|z|²/2)|k|^{2−d−ξ} + 1_{|k|>M} wcos`. -/
lemma outside_wcos_le {ξ M : ℝ} (z k : E n) :
    (1 - annInd M ‖k‖) * wcos n ξ z k ≤
      (Metric.ball (0 : E n) 1).indicator
          (fun k => ‖z‖ ^ 2 / 2 * ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))) k +
        {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k := by
  have hw := wcos_nonneg ξ z k
  have h0 : ∀ k : E n, 0 ≤ (Metric.ball (0 : E n) 1).indicator
      (fun k => ‖z‖ ^ 2 / 2 * ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))) k :=
    fun k => indicator_nonneg (fun _ _ => by positivity) _
  have h1 : ∀ k : E n, 0 ≤ {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k :=
    fun k => indicator_nonneg (fun k _ => wcos_nonneg ξ z k) _
  by_cases hin : ‖k‖ ∈ Icc 1 M
  · simp only [annInd, indicator_of_mem hin, sub_self, zero_mul]
    exact add_nonneg (h0 k) (h1 k)
  · simp only [annInd, indicator_of_notMem hin, sub_zero, one_mul]
    rcases not_and_or.mp hin with h | h
    · -- `|k| < 1`
      have hk1 : ‖k‖ < 1 := not_le.mp h
      have hkb : k ∈ Metric.ball (0 : E n) 1 := by simpa using hk1
      rw [indicator_of_mem hkb]
      refine le_add_of_le_of_nonneg ?_ (h1 k)
      rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0; simp [wcos]; positivity
      have hkp : 0 < ‖k‖ := norm_pos_iff.mpr hk0
      unfold wcos
      have hc : 1 - Real.cos ⟪k, z⟫ ≤ ⟪k, z⟫ ^ 2 / 2 := by
        have := Real.one_sub_sq_div_two_le_cos (x := ⟪k, z⟫); linarith
      have hcs : ⟪k, z⟫ ^ 2 ≤ ‖k‖ ^ 2 * ‖z‖ ^ 2 := by
        have := abs_real_inner_le_norm k z
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have hp : ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * ‖k‖ ^ 2 =
          ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hkp]; congr 1; push_cast; ring
      have hpos : 0 ≤ ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by positivity
      calc ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (1 - Real.cos ⟪k, z⟫)
          ≤ ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (‖k‖ ^ 2 * ‖z‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (hc.trans (by linarith)) hpos
        _ = ‖z‖ ^ 2 / 2 * (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * ‖k‖ ^ 2) := by ring
        _ = _ := by rw [hp]
    · have hkM : M < ‖k‖ := not_le.mp h
      rw [indicator_of_mem (show k ∈ {k : E n | M < ‖k‖} from hkM)]
      exact le_add_of_nonneg_left (h0 k)

/-- `∫_{|k|>M} wcos ≤ 2ρ(M)`. -/
lemma integral_tail_wcos_le_tailR (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) {M : ℝ}
    (hM : 1 ≤ M) (z : E n) :
    ∫ k, {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k ≤ 2 * tailR n ξ M := by
  unfold tailR
  rw [← integral_const_mul]
  refine integral_mono ((integrable_wcos hn hξ0 hξ2 z).indicator (measurableSet_gt M))
    ((integrable_tail hξ0 hM).const_mul 2) fun k => ?_
  by_cases hk : M < ‖k‖
  · simp only [indicator_of_mem (show k ∈ {k : E n | M < ‖k‖} from hk), wcos]
    have : 1 - Real.cos ⟪k, z⟫ ≤ 2 := by linarith [Real.neg_one_le_cos ⟪k, z⟫]
    have hp : 0 ≤ ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by positivity
    nlinarith
  · simp [indicator_of_notMem (show k ∉ {k : E n | M < ‖k‖} from hk)]

/-- `n ∫_{|k|>M} wcos ≤ (n+1) c_ξ |z|^ξ`. -/
lemma integral_tail_wcos_le_pow (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M : ℝ)
    (z : E n) :
    n * ∫ k, {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k ≤ (n + 1) * cxi n ξ * ‖z‖ ^ ξ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    (integral_wcos_le hn hξ0 hξ2 z)
  exact integral_mono ((integrable_wcos hn hξ0 hξ2 z).indicator (measurableSet_gt M))
    (integrable_wcos hn hξ0 hξ2 z) fun k =>
      indicator_le_self' (fun k _ => wcos_nonneg ξ z k) k

/-- The truncated contraction `T_M(z) = ∑_{ab} B_{ab} incrM_{ab}` as one integral. -/
lemma truncT_eq (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M s : ℝ) (z : E n) :
    ∑ a, ∑ b, hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        incrM n ξ M z a b = ∫ k, annInd M ‖k‖ * contrI n ξ s z k := by
  unfold incrM contrI
  have hI := fun a b => integrable_annInd_incr hn hξ0 hξ2 M z
    (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b 1)
  have hJ : ∀ a b, Integrable fun k => annInd M ‖k‖ *
      (hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k) :=
    fun a b => ((hI a b).const_mul (hessG n s z (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1))).congr (Eventually.of_forall fun k => by ring)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hJ a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hJ a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul]; congr 1; funext k; ring

/-- **Core of `eq:whole-softmax-pair`** (truncated homogeneous kernel bound). For `M ≥ 1`, `z ≠ 0`:
`−T_M(z) ≥ K|z|^{-t} − C_L|z|^{-s} − C_q|z|^{-s-2} E_M(z)` where
`E_M(z) = ∫_{|k|>M}|k|^{-d-ξ}(1−cos k·z) dk` satisfies `E_M ≤ 2ρ(M)` and `n E_M ≤ (n+1)c_ξ|z|^ξ`. -/
theorem neg_truncT_ge (hn : 1 ≤ n) {s t ξ : ℝ} (hs : ((n + 1 : ℕ) : ℝ) - 2 < s)
    (hst : s < t) (htd : t < ((n + 1 : ℕ) : ℝ)) (hξ : ξ = 2 + s - t) {M : ℝ} (hM : 1 ≤ M)
    {z : E n} (hz : z ≠ 0) :
    cxi n ξ * s * n * (((n + 1 : ℕ) : ℝ) - t) / (((n + 1 : ℕ) : ℝ) + ξ - 1) * ‖z‖ ^ (-t) -
        s * (n + s + 2) * lowC n ξ / 2 * ‖z‖ ^ (-s) -
        s * (n + s + 2) * ‖z‖ ^ (-s - 2) * ∫ k, {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k ≤
      -∑ a, ∑ b, hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        incrM n ξ M z a b := by
  have hξ0 : 0 < ξ := by rw [hξ]; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set Cq := s * (n + s + 2)
  have hCq : 0 ≤ Cq := by positivity
  rw [truncT_eq hn hξ0 hξ2 M s z]
  have hfull := integral_contrI hn hs hst htd hξ hz
  have hIc := integrable_contrI hn hξ0 hξ2 s hz
  have hIa : Integrable fun k => annInd M ‖k‖ * contrI n ξ s z k := by
    unfold contrI
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      ((integrable_annInd_incr hn hξ0 hξ2 M z (EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single b 1)).const_mul (hessG n s z (EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1))).congr (Eventually.of_forall fun k => by ring)
  -- the bound function
  set g : (E n) → ℝ := fun k => Cq * ‖z‖ ^ (-s - 2) *
    ((Metric.ball (0 : E n) 1).indicator
        (fun k => ‖z‖ ^ 2 / 2 * ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))) k +
      {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k)
  have hIlow : Integrable ((Metric.ball (0 : E n) 1).indicator
      (fun k => ‖z‖ ^ 2 / 2 * ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ)))) :=
    IntegrableOn.integrable_indicator ((integrableOn_low hξ2).const_mul (‖z‖ ^ 2 / 2))
      Metric.isOpen_ball.measurableSet
  have hItail : Integrable ({k : E n | M < ‖k‖}.indicator (wcos n ξ z)) :=
    (integrable_wcos hn hξ0 hξ2 z).indicator (measurableSet_gt M)
  have hIg : Integrable g := (hIlow.add hItail).const_mul _
  have hdiff : ‖∫ k, (contrI n ξ s z k - annInd M ‖k‖ * contrI n ξ s z k)‖ ≤ ∫ k, g k := by
    refine norm_integral_le_of_norm_le hIg (Eventually.of_forall fun k => ?_)
    have e : contrI n ξ s z k - annInd M ‖k‖ * contrI n ξ s z k =
        (1 - annInd M ‖k‖) * contrI n ξ s z k := by ring
    have h01 : 0 ≤ 1 - annInd M ‖k‖ := by
      unfold annInd; by_cases h : ‖k‖ ∈ Icc 1 M <;> simp [h]
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg h01]
    calc (1 - annInd M ‖k‖) * |contrI n ξ s z k|
        ≤ (1 - annInd M ‖k‖) * (Cq * ‖z‖ ^ (-s - 2) * wcos n ξ z k) :=
          mul_le_mul_of_nonneg_left (abs_contrI_le hs0 hz k) h01
      _ = Cq * ‖z‖ ^ (-s - 2) * ((1 - annInd M ‖k‖) * wcos n ξ z k) := by ring
      _ ≤ g k := mul_le_mul_of_nonneg_left (outside_wcos_le z k) (by positivity)
  rw [integral_sub hIc hIa, hfull] at hdiff
  have hgval : ∫ k, g k = Cq * lowC n ξ / 2 * ‖z‖ ^ (-s) +
      Cq * ‖z‖ ^ (-s - 2) * ∫ k, {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k := by
    simp only [g]
    rw [integral_const_mul, integral_add hIlow hItail,
      integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
    unfold lowC
    have hp : ‖z‖ ^ (-s - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hzp]; norm_num
    calc Cq * ‖z‖ ^ (-s - 2) * (‖z‖ ^ 2 / 2 * (∫ k in Metric.ball (0 : E n) 1,
          ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))) +
          ∫ k, {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k)
        = Cq * (‖z‖ ^ (-s - 2) * ‖z‖ ^ 2) / 2 * (∫ k in Metric.ball (0 : E n) 1,
            ‖k‖ ^ (2 - (((n + 1 : ℕ) : ℝ) + ξ))) +
          Cq * ‖z‖ ^ (-s - 2) * ∫ k, {k : E n | M < ‖k‖}.indicator (wcos n ξ z) k := by ring
      _ = _ := by rw [hp]; ring
  rw [hgval, Real.norm_eq_abs] at hdiff
  have := (abs_le.mp hdiff).1
  linarith

end RieszPoincare.WholeTail.Kraichnan
