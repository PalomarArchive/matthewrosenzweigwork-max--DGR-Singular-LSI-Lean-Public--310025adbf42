module

public import RieszPoincare.Providers.SmoothCase.MPBandFar.Profile

@[expose] public section

set_option autoImplicit false

/-!
# Absolute bound of one pair term (source L1112–L1145)

For the pair `(x, y = x - z)` (`z` the shortest lift, `ρ = |z| > 0`), with `χ_p`, `R_p` at the
endpoints `p = x, y`, `K = J^m`, `r = 2^{-j}`, `λ = a₀ r^{2-ξ}`:
`|pairTerm| ≤ A (e(x) + e(y))`, where the endpoint weight is
`e(p) = χ_p (1[2ρ ≤ R_p] ρ^{-s} + 1[R_p ≤ 3ρ] R_p ρ^{-s-1} + K^{-ξ}(r² ρ^{-s-2} + r ρ^{-s-1}))`.

* first-order field: if `2ρ ≤ R_x`, mean value with `|∇V| ≤ C_V χ` and `χ` comparable on the
  segment gives `C χ_x ρ^{-s}`; otherwise `R_x, R_y ≤ 3ρ` and the endpoint bound
  `|V| ≤ C_V R χ` gives `C ρ^{-s-1}(R_x χ_x + R_y χ_y)` (L1135–L1141);
* second order: `|D²G(z)| ≤ C ρ^{-s-2}` and `λ ∑_v |v(p)|² ≤ C r² K^{-ξ} χ_p` (`eq:cov`, trace);
* acceleration: `|∇G(z)| ≤ C ρ^{-s-1}` and `λ |W(p)| ≤ C r K^{-ξ} χ_p` (`eq:cov`).
-/

open MeasureTheory Finset Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MPBandFar

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The endpoint weight `e(p)` of a pair at distance `ρ`. -/
noncomputable def endPt (j : ℕ) (c : UnitAddTorus (Fin d)) (s Kx : ℝ) (p : UnitAddTorus (Fin d))
    (ρ : ℝ) : ℝ :=
  chiP d j c p * ((if 2 * ρ ≤ RX j c p then ρ ^ (-s) else 0) +
    (if RX j c p ≤ 3 * ρ then RX j c p * ρ ^ (-(s + 1)) else 0) +
    Kx * ((((2 : ℝ) ^ j)⁻¹) ^ (2 : ℝ) * ρ ^ (-(s + 2)) +
      (((2 : ℝ) ^ j)⁻¹) ^ (1 : ℝ) * ρ ^ (-(s + 1))))

lemma endPt_nonneg (j : ℕ) (c : UnitAddTorus (Fin d)) (s : ℝ) {Kx : ℝ} (hKx : 0 ≤ Kx)
    (p : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ endPt j c s Kx p ρ := by
  unfold endPt
  have hR : 0 ≤ RX j c p := (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹).trans (r_le_RX j c p)
  refine mul_nonneg (sq_nonneg _) ?_
  have h1 : 0 ≤ (if 2 * ρ ≤ RX j c p then ρ ^ (-s) else 0) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ (if RX j c p ≤ 3 * ρ then RX j c p * ρ ^ (-(s + 1)) else 0) := by
    split_ifs <;> positivity
  positivity

lemma RX_sub_le (j : ℕ) (c : UnitAddTorus (Fin d)) (x z : E d) :
    RX j c (torusProj d (x - z)) ≤ RX j c (torusProj d x) + ‖z‖ := by
  unfold RX
  have e : torusProj d (x - z) - c = (torusProj d x - c) + torusProj d (-z) := by
    rw [torusProj_sub, torusProj_neg]; abel
  rw [e]
  have h1 := tnorm_add_le (torusProj d x - c) (torusProj d (-z))
  have h2 := tnorm_proj_le (-z)
  rw [norm_neg] at h2
  linarith

lemma RX_le_add (j : ℕ) (c : UnitAddTorus (Fin d)) (x y : E d) :
    RX j c (torusProj d x) ≤ RX j c (torusProj d y) + ‖x - y‖ := by
  have := RX_sub_le j c y (y - x)
  rw [sub_sub_cancel, norm_sub_rev] at this
  exact this

/-- `χ(y) ≤ 4^d π^d χ(x)` when `|x - y| ≤ R_x / 2`. -/
lemma chiP_comp_half (j : ℕ) (c : UnitAddTorus (Fin d)) {x y : E d}
    (hxy : ‖x - y‖ ≤ RX j c (torusProj d x) / 2) :
    chiP d j c (torusProj d y) ≤ 4 ^ d * π ^ d * chiP d j c (torusProj d x) := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hRy := r_le_RX j c (torusProj d y)
  have hRx := r_le_RX j c (torusProj d x)
  have hRy0 : 0 < RX j c (torusProj d y) := hr0.trans_le hRy
  have hRx0 : 0 < RX j c (torusProj d x) := hr0.trans_le hRx
  have hR : RX j c (torusProj d x) ≤ 2 * RX j c (torusProj d y) := by
    have := RX_le_add j c x y
    linarith
  have hq : r / RX j c (torusProj d y) ≤ 2 * (r / RX j c (torusProj d x)) := by
    have h1 : 1 ≤ 2 * RX j c (torusProj d y) / RX j c (torusProj d x) := by
      rw [le_div_iff₀ hRx0]; linarith
    rw [div_le_iff₀ hRy0]
    have e : 2 * (r / RX j c (torusProj d x)) * RX j c (torusProj d y) =
        r * (2 * RX j c (torusProj d y) / RX j c (torusProj d x)) := by ring
    rw [e]
    exact le_mul_of_one_le_right hr0.le h1
  have h1 := chiP_le j c (torusProj d y)
  have h2 := le_chiP j c (torusProj d x)
  have hq0 : 0 ≤ r / RX j c (torusProj d y) := by positivity
  have h3 : (r / RX j c (torusProj d y)) ^ d ≤ 2 ^ d * (r / RX j c (torusProj d x)) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hq0 hq d
  have hpi : (0 : ℝ) < π ^ d := by positivity
  have h4 : (r / RX j c (torusProj d x)) ^ d ≤ π ^ d * chiP d j c (torusProj d x) := by
    have e : π ^ d * ((π⁻¹) ^ d * (r / RX j c (torusProj d x)) ^ d) =
        (r / RX j c (torusProj d x)) ^ d := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ Real.pi_ne_zero, one_pow, one_mul]
    rw [← e]
    exact mul_le_mul_of_nonneg_left h2 hpi.le
  calc chiP d j c (torusProj d y) ≤ 2 ^ d * (r / RX j c (torusProj d y)) ^ d := h1
    _ ≤ 2 ^ d * (2 ^ d * (π ^ d * chiP d j c (torusProj d x))) := by
        gcongr; exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = 4 ^ d * π ^ d * chiP d j c (torusProj d x) := by
        rw [show (4 : ℝ) ^ d = 2 ^ d * 2 ^ d by rw [← mul_pow]; norm_num]; ring

/-- The increment of a field with the `eq:V` gradient bound over a step `|z| ≤ R_x/2`. -/
lemma V_increment_half {j : ℕ} {κ' : Fin d → ℤ} {CV : ℝ} (hCV : 0 ≤ CV)
    {V : UnitAddTorus (Fin d) → E d} (hV : VProps d j κ' CV V) (x z : E d)
    (hz : ‖z‖ ≤ RX j (cellCenter d j κ') (torusProj d x) / 2) :
    ‖V (torusProj d x) - V (torusProj d (x - z))‖ ≤
      CV * (4 ^ d * π ^ d * chiP d j (cellCenter d j κ') (torusProj d x)) * ‖z‖ := by
  obtain ⟨hs, -, -, hD⟩ := hV
  have hdiff : Differentiable ℝ (fun w => V (torusProj d w)) := hs.differentiable (by simp)
  have hbd : ∀ w ∈ Metric.closedBall x ‖z‖, ‖fderiv ℝ (fun w => V (torusProj d w)) w‖ ≤
      CV * (4 ^ d * π ^ d * chiP d j (cellCenter d j κ') (torusProj d x)) := by
    intro w hw
    refine (hD w).trans (mul_le_mul_of_nonneg_left (chiP_comp_half j _ ?_) hCV)
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [norm_sub_rev]; exact hw.trans hz
  have hx : x ∈ Metric.closedBall x ‖z‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hxz : x - z ∈ Metric.closedBall x ‖z‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; simp
  have := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hdiff w) hbd hxz hx
  simpa using this

/-- The first-order cost of a pair. -/
lemma first_order_le {j : ℕ} {κ' : Fin d → ℤ} {CV : ℝ} (hCV : 0 ≤ CV)
    {V : UnitAddTorus (Fin d) → E d} (hV : VProps d j κ' CV V) {s : ℝ} (x z : E d)
    (hz : 0 < ‖z‖) (D : (E d) →L[ℝ] ℝ) {G₁ : ℝ} (hG₁ : 0 ≤ G₁)
    (hD : ‖D‖ ≤ G₁ * ‖z‖ ^ (-(s + 1))) :
    |D (V (torusProj d x) - V (torusProj d (x - z)))| ≤
      G₁ * CV * (4 ^ d * π ^ d + 1) *
        (chiP d j (cellCenter d j κ') (torusProj d x) *
            ((if 2 * ‖z‖ ≤ RX j (cellCenter d j κ') (torusProj d x) then ‖z‖ ^ (-s) else 0) +
              (if RX j (cellCenter d j κ') (torusProj d x) ≤ 3 * ‖z‖ then
                RX j (cellCenter d j κ') (torusProj d x) * ‖z‖ ^ (-(s + 1)) else 0)) +
          chiP d j (cellCenter d j κ') (torusProj d (x - z)) *
            ((if 2 * ‖z‖ ≤ RX j (cellCenter d j κ') (torusProj d (x - z)) then ‖z‖ ^ (-s)
                else 0) +
              (if RX j (cellCenter d j κ') (torusProj d (x - z)) ≤ 3 * ‖z‖ then
                RX j (cellCenter d j κ') (torusProj d (x - z)) * ‖z‖ ^ (-(s + 1)) else 0))) := by
  set c := cellCenter d j κ'
  set ρ := ‖z‖ with hρ
  set Rx := RX j c (torusProj d x) with hRx
  set Ry := RX j c (torusProj d (x - z)) with hRy
  set χx := chiP d j c (torusProj d x) with hχx
  set χy := chiP d j c (torusProj d (x - z)) with hχy
  have hχx0 : 0 ≤ χx := sq_nonneg _
  have hχy0 : 0 ≤ χy := sq_nonneg _
  have hr0 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hRx0 : 0 < Rx := hr0.trans_le (r_le_RX j c _)
  have hRy0 : 0 < Ry := hr0.trans_le (r_le_RX j c _)
  have hρs : ρ ^ (-(s + 1)) * ρ = ρ ^ (-s) := by
    rw [← Real.rpow_add_one hz.ne']; congr 1; ring
  have hp0 : 0 ≤ ρ ^ (-s) := by positivity
  have hp1 : 0 ≤ ρ ^ (-(s + 1)) := by positivity
  have hDV : |D (V (torusProj d x) - V (torusProj d (x - z)))| ≤
      G₁ * ρ ^ (-(s + 1)) * ‖V (torusProj d x) - V (torusProj d (x - z))‖ := by
    rw [← Real.norm_eq_abs]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hpos : ∀ (P : Prop) [Decidable P] (v : ℝ), 0 ≤ v → 0 ≤ (if P then v else 0) := by
    intro P _ v hv; split_ifs <;> simp [hv]
  have hM : (0 : ℝ) ≤ G₁ * CV := mul_nonneg hG₁ hCV
  have h4 : (0 : ℝ) ≤ 4 ^ d * π ^ d := by positivity
  by_cases hcase : 2 * ρ ≤ Rx
  · have hinc := V_increment_half hCV hV x z (by linarith)
    have hb : |D (V (torusProj d x) - V (torusProj d (x - z)))| ≤
        G₁ * CV * (4 ^ d * π ^ d) * (χx * ρ ^ (-s)) := by
      refine hDV.trans ?_
      calc G₁ * ρ ^ (-(s + 1)) * ‖V (torusProj d x) - V (torusProj d (x - z))‖
          ≤ G₁ * ρ ^ (-(s + 1)) * (CV * (4 ^ d * π ^ d * χx) * ρ) :=
            mul_le_mul_of_nonneg_left hinc (by positivity)
        _ = G₁ * CV * (4 ^ d * π ^ d) * (χx * (ρ ^ (-(s + 1)) * ρ)) := by ring
        _ = _ := by rw [hρs]
    rw [if_pos hcase]
    have a1 : 0 ≤ (if Rx ≤ 3 * ρ then Rx * ρ ^ (-(s + 1)) else 0) := hpos _ _ (by positivity)
    have a2 : 0 ≤ (if 2 * ρ ≤ Ry then ρ ^ (-s) else 0) := hpos _ _ hp0
    have a3 : 0 ≤ (if Ry ≤ 3 * ρ then Ry * ρ ^ (-(s + 1)) else 0) := hpos _ _ (by positivity)
    have hX : χx * ρ ^ (-s) ≤ χx * (ρ ^ (-s) + (if Rx ≤ 3 * ρ then Rx * ρ ^ (-(s + 1)) else 0)) +
        χy * ((if 2 * ρ ≤ Ry then ρ ^ (-s) else 0) +
          (if Ry ≤ 3 * ρ then Ry * ρ ^ (-(s + 1)) else 0)) := by
      have := mul_nonneg hχx0 a1
      have := mul_nonneg hχy0 (add_nonneg a2 a3)
      nlinarith
    calc _ ≤ G₁ * CV * (4 ^ d * π ^ d) * (χx * ρ ^ (-s)) := hb
      _ ≤ G₁ * CV * (4 ^ d * π ^ d + 1) * (χx * ρ ^ (-s)) := by
          gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  · rw [not_le] at hcase
    have h3x : Rx ≤ 3 * ρ := by linarith [hz]
    have h3y : Ry ≤ 3 * ρ := by
      have := RX_sub_le j c x z
      rw [← hRx, ← hRy] at this
      linarith
    obtain ⟨-, -, hVb, -⟩ := hV
    have hVx := hVb (torusProj d x)
    have hVy := hVb (torusProj d (x - z))
    have hnorm : ‖V (torusProj d x) - V (torusProj d (x - z))‖ ≤ CV * (Rx * χx + Ry * χy) := by
      refine (norm_sub_le _ _).trans ?_
      calc ‖V (torusProj d x)‖ + ‖V (torusProj d (x - z))‖ ≤
            CV * Rx * χx + CV * Ry * χy := add_le_add hVx hVy
        _ = _ := by ring
    have hb : |D (V (torusProj d x) - V (torusProj d (x - z)))| ≤
        G₁ * CV * (χx * (Rx * ρ ^ (-(s + 1))) + χy * (Ry * ρ ^ (-(s + 1)))) := by
      refine hDV.trans ?_
      calc G₁ * ρ ^ (-(s + 1)) * ‖V (torusProj d x) - V (torusProj d (x - z))‖
          ≤ G₁ * ρ ^ (-(s + 1)) * (CV * (Rx * χx + Ry * χy)) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = _ := by ring
    rw [if_pos h3x, if_pos h3y]
    have a1 : 0 ≤ (if 2 * ρ ≤ Rx then ρ ^ (-s) else 0) := hpos _ _ hp0
    have a2 : 0 ≤ (if 2 * ρ ≤ Ry then ρ ^ (-s) else 0) := hpos _ _ hp0
    have hX : χx * (Rx * ρ ^ (-(s + 1))) + χy * (Ry * ρ ^ (-(s + 1))) ≤
        χx * ((if 2 * ρ ≤ Rx then ρ ^ (-s) else 0) + Rx * ρ ^ (-(s + 1))) +
          χy * ((if 2 * ρ ≤ Ry then ρ ^ (-s) else 0) + Ry * ρ ^ (-(s + 1))) := by
      have := mul_nonneg hχx0 a1
      have := mul_nonneg hχy0 a2
      nlinarith
    have hX0 : 0 ≤ χx * (Rx * ρ ^ (-(s + 1))) + χy * (Ry * ρ ^ (-(s + 1))) := by positivity
    calc _ ≤ G₁ * CV * (χx * (Rx * ρ ^ (-(s + 1))) + χy * (Ry * ρ ^ (-(s + 1)))) := hb
      _ ≤ G₁ * CV * (4 ^ d * π ^ d + 1) *
            (χx * (Rx * ρ ^ (-(s + 1))) + χy * (Ry * ρ ^ (-(s + 1)))) := by
          have : G₁ * CV ≤ G₁ * CV * (4 ^ d * π ^ d + 1) := le_mul_of_one_le_right hM (by linarith)
          exact mul_le_mul_of_nonneg_right this hX0
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)

/-- `λ ∑_v w_v ≤ a₀ C_w K^{-ξ} r²` for `λ = a₀ r^{2-ξ}`, `R = K/r`. -/
lemma lam_SW_le {j mexp : ℕ} {ξ a₀ Cw SW : ℝ} (ha₀ : 0 ≤ a₀) (hSW : SW ≤ Cw * locRad mexp j ^ (-ξ)) :
    a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ) * SW ≤
      a₀ * Cw * ((1 + (j : ℝ)) ^ mexp) ^ (-ξ) * (((2 : ℝ) ^ j)⁻¹) ^ (2 : ℝ) := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have h2 : ((2 : ℝ) ^ j) ^ (-ξ) = r ^ ξ := by
    rw [hr, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have hloc : (locRad mexp j) ^ (-ξ) = ((1 + (j : ℝ)) ^ mexp) ^ (-ξ) * r ^ ξ := by
    unfold locRad
    rw [Real.mul_rpow (by positivity) (by positivity), h2]
  have hrr : r ^ (2 - ξ) * r ^ ξ = r ^ (2 : ℝ) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  calc a₀ * r ^ (2 - ξ) * SW ≤ a₀ * r ^ (2 - ξ) * (Cw * locRad mexp j ^ (-ξ)) :=
        mul_le_mul_of_nonneg_left hSW (by positivity)
    _ = a₀ * Cw * ((1 + (j : ℝ)) ^ mexp) ^ (-ξ) * (r ^ (2 - ξ) * r ^ ξ) := by rw [hloc]; ring
    _ = _ := by rw [hrr]

lemma three_le {a b c X Y Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) : a * X + (b * Y + c * Z) ≤ (a + b + c) * (X + Y + Z) := by
  nlinarith [mul_nonneg ha hY, mul_nonneg ha hZ, mul_nonneg hb hX, mul_nonneg hb hZ,
    mul_nonneg hc hX, mul_nonneg hc hY]

/-- **Pair-term bound** (L1112–L1145): `|pairTerm| ≤ A (e(x) + e(x - z))`. -/
theorem abs_pairTerm_le (hd : 2 ≤ d) {s a t : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hξ0 : 0 < 2 + s - t) (mexp : ℕ) {CV : ℝ} (hCV : 0 ≤ CV) {a₀ : ℝ}
    (ha₀ : 0 < a₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (j : ℕ) (κ' : Fin d → ℤ) (V : UnitAddTorus (Fin d) → E d),
      VProps d j κ' CV V → ∀ x z : E d, z ≠ 0 → (∀ i, |z i| ≤ 1 / 2) →
        |pairTerm d j (cellCenter d j κ') s a (2 + s - t) (locRad mexp j)
            (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))) V x z| ≤
          A * (endPt j (cellCenter d j κ') s (((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t)))
                (torusProj d x) ‖z‖ +
              endPt j (cellCenter d j κ') s (((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t)))
                (torusProj d (x - z)) ‖z‖) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨G₁, hG₁, hK1⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  obtain ⟨G₂, hG₂, hK2⟩ := kernel_D2_cell_bound hd hs0 hsd ha
  obtain ⟨Cw, hCw, hSWle⟩ := tsum_locWeight_le hd1 hξ0
  set c1 : ℝ := G₁ * CV * (4 ^ d * π ^ d + 1) with hc1
  set c2 : ℝ := a₀ * Cw * (2 * ((d : ℝ) ^ 2 * G₂)) with hc2
  set c3 : ℝ := a₀ * Cw * (G₁ * (d * π / 4)) with hc3
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  refine ⟨c1 + c2 + c3, by positivity, ?_⟩
  intro j κ' V hV x z hz0 hzc
  unfold pairTerm
  set c := cellCenter d j κ'
  set ξ : ℝ := 2 + s - t with hξ
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set Kx : ℝ := ((1 + (j : ℝ)) ^ mexp) ^ (-ξ) with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  set R : ℝ := locRad mexp j with hR
  have hR1 : 1 ≤ R := one_le_locRad mexp j
  set lam : ℝ := a₀ * r ^ (2 - ξ) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set SW : ℝ := ∑' v : LocIdx d R, rieszWeight d ξ v.1.1 with hSW
  have hSW0 : 0 ≤ SW := tsum_nonneg fun v => rieszWeight_nonneg _ _
  have hlamSW : lam * SW ≤ a₀ * Cw * Kx * r ^ (2 : ℝ) :=
    lam_SW_le ha₀.le (hSWle R (by linarith))
  set ρ : ℝ := ‖z‖ with hρ
  have hz : 0 < ρ := norm_pos_iff.2 hz0
  set χx := chiP d j c (torusProj d x) with hχx
  set χy := chiP d j c (torusProj d (x - z)) with hχy
  have hχx0 : 0 ≤ χx := sq_nonneg _
  have hχy0 : 0 ≤ χy := sq_nonneg _
  have hkerL : kerL d s a = fun y : E d => RieszKernel d s a 0 (torusProj d y) := rfl
  have hDG : ‖fderiv ℝ (kerL d s a) z‖ ≤ G₁ * ρ ^ (-(s + 1)) := by
    rw [hkerL]; exact hK1 z hz0 hzc
  have hD2 : ∀ u : E d, |fderiv ℝ (fderiv ℝ (kerL d s a)) z u u| ≤
      (d : ℝ) ^ 2 * G₂ * ρ ^ (-(s + 2)) * ‖u‖ ^ 2 := by
    intro u
    have := MidFreq.abs_bilin_le_of_entries (fderiv ℝ (fderiv ℝ (kerL d s a)) z)
      (M := G₂ * ρ ^ (-s - 2)) (fun i k => by rw [hkerL]; exact hK2 z hz0 hzc i k) u
    rw [show -s - 2 = -(s + 2) by ring] at this
    calc _ ≤ (d : ℝ) ^ 2 * (G₂ * ρ ^ (-(s + 2))) * ‖u‖ ^ 2 := this
      _ = _ := by ring
  -- first order
  have hF := first_order_le (s := s) hCV hV x z hz (fderiv ℝ (kerL d s a) z) hG₁ hDG
  -- second order
  have hQ : |∑' i : LocIdx d R, fderiv ℝ (fderiv ℝ (kerL d s a)) z
        (locField d j c ξ R i (torusProj d x) - locField d j c ξ R i (torusProj d (x - z)))
        (locField d j c ξ R i (torusProj d x) - locField d j c ξ R i (torusProj d (x - z)))| ≤
      SW * (2 * ((d : ℝ) ^ 2 * G₂ * ρ ^ (-(s + 2))) * (χx + χy)) := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((MidFreq.summable_locWeight hd1 hξ0 R).hasSum.mul_right _)
      fun v => ?_
    rw [Real.norm_eq_abs]
    refine (hD2 _).trans ?_
    have h1 := MidTestCost.norm_locField_sq_le j c ξ R v (torusProj d x)
    have h2 := MidTestCost.norm_locField_sq_le j c ξ R v (torusProj d (x - z))
    have h3 : ‖locField d j c ξ R v (torusProj d x) - locField d j c ξ R v (torusProj d (x - z))‖ ^ 2
        ≤ 2 * (‖locField d j c ξ R v (torusProj d x)‖ ^ 2 +
          ‖locField d j c ξ R v (torusProj d (x - z))‖ ^ 2) := by
      have := norm_sub_le (locField d j c ξ R v (torusProj d x))
        (locField d j c ξ R v (torusProj d (x - z)))
      have h0 := norm_nonneg (locField d j c ξ R v (torusProj d x) -
        locField d j c ξ R v (torusProj d (x - z)))
      nlinarith [sq_nonneg (‖locField d j c ξ R v (torusProj d x)‖ -
        ‖locField d j c ξ R v (torusProj d (x - z))‖)]
    have hw0 := rieszWeight_nonneg (d := d) ξ v.1.1
    have hM0 : 0 ≤ (d : ℝ) ^ 2 * G₂ * ρ ^ (-(s + 2)) := by positivity
    calc (d : ℝ) ^ 2 * G₂ * ρ ^ (-(s + 2)) * ‖locField d j c ξ R v (torusProj d x) -
          locField d j c ξ R v (torusProj d (x - z))‖ ^ 2
        ≤ (d : ℝ) ^ 2 * G₂ * ρ ^ (-(s + 2)) * (2 * (χx * rieszWeight d ξ v.1.1 +
            χy * rieszWeight d ξ v.1.1)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hM0
          linarith
      _ = _ := by ring
  -- acceleration
  have hWp : ∀ y : E d, ‖accW d j c ξ R y‖ ≤ SW * ((d * π / 4) * (2 : ℝ) ^ j *
      chiP d j c (torusProj d y)) := by
    intro y
    refine (norm_accW_le hd1 j c hξ0 hR1 y).trans (mul_le_mul_of_nonneg_left ?_ hSW0)
    have hg := norm_fderiv_HL_le j c y
    have hH0 := MidFreq.HL_nonneg j c y
    have e : chiP d j c (torusProj d y) = MidFreq.HL d j c y ^ 2 := rfl
    rw [e]
    calc MidFreq.HL d j c y * ‖fderiv ℝ (MidFreq.HL d j c) y‖
        ≤ MidFreq.HL d j c y * ((d * π / 4) * (2 : ℝ) ^ j * MidFreq.HL d j c y) :=
          mul_le_mul_of_nonneg_left hg hH0
      _ = _ := by ring
  have hWW : |fderiv ℝ (kerL d s a) z (accW d j c ξ R x - accW d j c ξ R (x - z))| ≤
      G₁ * ρ ^ (-(s + 1)) * (SW * ((d * π / 4) * (2 : ℝ) ^ j * (χx + χy))) := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (kerL d s a) z).le_opNorm _).trans ?_
    have h1 := norm_sub_le (accW d j c ξ R x) (accW d j c ξ R (x - z))
    have h2 := hWp x
    have h3 := hWp (x - z)
    refine mul_le_mul hDG ?_ (norm_nonneg _) (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add h2 h3
      _ = _ := by ring
  -- combine
  have hrr : r ^ (2 : ℝ) * (2 : ℝ) ^ j = r ^ (1 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_one, hr]; field_simp
  set P1x : ℝ := (if 2 * ρ ≤ RX j c (torusProj d x) then ρ ^ (-s) else 0) +
    (if RX j c (torusProj d x) ≤ 3 * ρ then RX j c (torusProj d x) * ρ ^ (-(s + 1)) else 0)
  set P1y : ℝ := (if 2 * ρ ≤ RX j c (torusProj d (x - z)) then ρ ^ (-s) else 0) +
    (if RX j c (torusProj d (x - z)) ≤ 3 * ρ then
      RX j c (torusProj d (x - z)) * ρ ^ (-(s + 1)) else 0)
  set P2 : ℝ := r ^ (2 : ℝ) * ρ ^ (-(s + 2))
  set P3 : ℝ := r ^ (1 : ℝ) * ρ ^ (-(s + 1))
  have hP1x : 0 ≤ P1x := by
    have hR0 : 0 ≤ RX j c (torusProj d x) := hr0.le.trans (r_le_RX j c _)
    simp only [P1x]; split_ifs <;> positivity
  have hP1y : 0 ≤ P1y := by
    have hR0 : 0 ≤ RX j c (torusProj d (x - z)) := hr0.le.trans (r_le_RX j c _)
    simp only [P1y]; split_ifs <;> positivity
  have hP2 : 0 ≤ P2 := by positivity
  have hP3 : 0 ≤ P3 := by positivity
  have hE : endPt j c s Kx (torusProj d x) ρ + endPt j c s Kx (torusProj d (x - z)) ρ =
      (χx * P1x + χy * P1y) + Kx * P2 * (χx + χy) + Kx * P3 * (χx + χy) := by
    simp only [endPt, P1x, P1y, P2, P3, χx, χy]; ring
  rw [hE]
  set Fo := fderiv ℝ (kerL d s a) z (V (torusProj d x) - V (torusProj d (x - z)))
  set Q := ∑' i : LocIdx d R, fderiv ℝ (fderiv ℝ (kerL d s a)) z
        (locField d j c ξ R i (torusProj d x) - locField d j c ξ R i (torusProj d (x - z)))
        (locField d j c ξ R i (torusProj d x) - locField d j c ξ R i (torusProj d (x - z)))
  set WW := fderiv ℝ (kerL d s a) z (accW d j c ξ R x - accW d j c ξ R (x - z))
  have hFo : |Fo| ≤ c1 * (χx * P1x + χy * P1y) := hF
  have hQ' : lam * |Q| ≤ c2 * (Kx * P2 * (χx + χy)) := by
    have := mul_le_mul_of_nonneg_left hQ hlam0
    calc lam * |Q| ≤ lam * (SW * (2 * ((d : ℝ) ^ 2 * G₂ * ρ ^ (-(s + 2))) * (χx + χy))) := this
      _ = (lam * SW) * (2 * ((d : ℝ) ^ 2 * G₂) * ρ ^ (-(s + 2)) * (χx + χy)) := by ring
      _ ≤ (a₀ * Cw * Kx * r ^ (2 : ℝ)) * (2 * ((d : ℝ) ^ 2 * G₂) * ρ ^ (-(s + 2)) * (χx + χy)) :=
          mul_le_mul_of_nonneg_right hlamSW (by positivity)
      _ = _ := by simp only [c2, P2]; ring
  have hW' : lam * |WW| ≤ c3 * (Kx * P3 * (χx + χy)) := by
    have := mul_le_mul_of_nonneg_left hWW hlam0
    calc lam * |WW| ≤ lam * (G₁ * ρ ^ (-(s + 1)) *
          (SW * ((d * π / 4) * (2 : ℝ) ^ j * (χx + χy)))) := this
      _ = (lam * SW) * (G₁ * (d * π / 4) * (2 : ℝ) ^ j * ρ ^ (-(s + 1)) * (χx + χy)) := by ring
      _ ≤ (a₀ * Cw * Kx * r ^ (2 : ℝ)) *
            (G₁ * (d * π / 4) * (2 : ℝ) ^ j * ρ ^ (-(s + 1)) * (χx + χy)) :=
          mul_le_mul_of_nonneg_right hlamSW (by positivity)
      _ = a₀ * Cw * (G₁ * (d * π / 4)) * (Kx * ((r ^ (2 : ℝ) * (2 : ℝ) ^ j) *
            ρ ^ (-(s + 1))) * (χx + χy)) := by ring
      _ = _ := by rw [hrr]
  have habs : |-Fo - lam * (Q + WW)| ≤ |Fo| + (lam * |Q| + lam * |WW|) := by
    have h1 := abs_sub (-Fo) (lam * (Q + WW))
    rw [abs_neg, abs_mul, abs_of_nonneg hlam0] at h1
    have h2 : lam * |Q + WW| ≤ lam * |Q| + lam * |WW| := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le Q WW) hlam0
    linarith
  have hX1 : 0 ≤ χx * P1x + χy * P1y := add_nonneg (mul_nonneg hχx0 hP1x) (mul_nonneg hχy0 hP1y)
  have hX2 : 0 ≤ Kx * P2 * (χx + χy) := mul_nonneg (mul_nonneg hKx0 hP2) (add_nonneg hχx0 hχy0)
  have hX3 : 0 ≤ Kx * P3 * (χx + χy) := mul_nonneg (mul_nonneg hKx0 hP3) (add_nonneg hχx0 hχy0)
  calc |-Fo - lam * (Q + WW)| ≤ |Fo| + (lam * |Q| + lam * |WW|) := habs
    _ ≤ c1 * (χx * P1x + χy * P1y) + (c2 * (Kx * P2 * (χx + χy)) + c3 * (Kx * P3 * (χx + χy))) :=
        add_le_add hFo (add_le_add hQ' hW')
    _ ≤ (c1 + c2 + c3) * ((χx * P1x + χy * P1y) + Kx * P2 * (χx + χy) + Kx * P3 * (χx + χy)) := by
        exact three_le hc10 hc20 hc30 hX1 hX2 hX3

end RieszPoincare.Providers.SmoothCase.MPBandFar
