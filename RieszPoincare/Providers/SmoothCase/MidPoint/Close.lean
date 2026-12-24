module

public import RieszPoincare.Providers.SmoothCase.MidPoint.Steps
public import RieszPoincare.Providers.SmoothCase.MiddleCore.ShellSum
public import RieszPoincare.Providers.SmoothCase.MiddleCore.Profile
public import RieszPoincare.Providers.TorusPair.RegBounds

@[expose] public section

set_option autoImplicit false

/-!
# `CloseStep` from `eq:close` (`eq:middle#first-order-gain-reservation`, L1105–L1110)

`closeStep_of_close : CloseStmt → CloseStep`.  The first-order cost of a close pair is
`|∇G(z)·(V(x) - V(x-z))| ≤ C χ(x)|z|^{-s}`: `|∇G(z)| ≤ C|z|^{-s-1}` (`kernel_D1_cell_bound`),
the mean value inequality with `|∇V| ≤ C_V χ`, and `χ(y) ≤ 4^d π^d χ(x)` for `|x - y| ≤ r`
(`χ ≍ (r/R_x)^d`, `chiP_le`, `le_chiP`).  Choosing `a₀ = 2C/c + 1` makes the cost at most half
of the gain `a₀ r^{2-ξ} c χ(x)|z|^{-t}` (`|z| ≤ r`, `t > s`).
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma tnorm_eq_norm (x : UnitAddTorus (Fin d)) :
    tnorm x = ‖(WithLp.toLp 2 (fun a => ‖x a‖) : E d)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold tnorm
  simp

lemma tnorm_add_le (x y : UnitAddTorus (Fin d)) : tnorm (x + y) ≤ tnorm x + tnorm y := by
  rw [tnorm_eq_norm x, tnorm_eq_norm y]
  refine le_trans ?_ (norm_add_le _ _)
  rw [EuclideanSpace.norm_eq]
  unfold tnorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  simp only [Pi.add_apply, WithLp.toLp_add, PiLp.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

lemma tnorm_proj_le (w : E d) : tnorm (torusProj d w) ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold tnorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact QuotientAddGroup.norm_mk_le_norm

/-- `χ(y) ≤ 4^d π^d χ(x)` when `|x - y| ≤ r`. -/
lemma chiP_comp (j : ℕ) (c : UnitAddTorus (Fin d)) {x y : E d}
    (hxy : ‖x - y‖ ≤ ((2 : ℝ) ^ j)⁻¹) :
    chiP d j c (torusProj d y) ≤ 4 ^ d * π ^ d * chiP d j c (torusProj d x) := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hRy := r_le_RX j c (torusProj d y)
  have hRx := r_le_RX j c (torusProj d x)
  have hRy0 : 0 < RX j c (torusProj d y) := hr0.trans_le hRy
  have hRx0 : 0 < RX j c (torusProj d x) := hr0.trans_le hRx
  have hR : RX j c (torusProj d x) ≤ 2 * RX j c (torusProj d y) := by
    have e : torusProj d x - c = (torusProj d y - c) + torusProj d (x - y) := by
      rw [torusProj_sub]; abel
    have h1 := tnorm_add_le (torusProj d y - c) (torusProj d (x - y))
    have h2 := tnorm_proj_le (x - y)
    unfold RX at hRy ⊢
    rw [e]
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

/-- The increment of a field with the `eq:V` gradient bound over a step `|z| ≤ r`. -/
lemma V_increment {j : ℕ} {κ' : Fin d → ℤ} {CV : ℝ} {V : UnitAddTorus (Fin d) → E d}
    (hV : VProps d j κ' CV V) (x z : E d) (hz : ‖z‖ ≤ ((2 : ℝ) ^ j)⁻¹) :
    ‖V (torusProj d x) - V (torusProj d (x - z))‖ ≤
      CV * (4 ^ d * π ^ d * chiP d j (cellCenter d j κ') (torusProj d x)) * ‖z‖ := by
  obtain ⟨hs, -, -, hD⟩ := hV
  have hdiff : Differentiable ℝ (fun w => V (torusProj d w)) := hs.differentiable (by simp)
  have hCV : 0 ≤ CV := by
    have := (norm_nonneg _).trans (hD 0)
    by_contra h
    push_neg at h
    have hc : 0 < chiP d j (cellCenter d j κ') (torusProj d 0) := by
      unfold chiP profH; positivity
    nlinarith
  have hbd : ∀ w ∈ Metric.closedBall x ‖z‖, ‖fderiv ℝ (fun w => V (torusProj d w)) w‖ ≤
      CV * (4 ^ d * π ^ d * chiP d j (cellCenter d j κ') (torusProj d x)) := by
    intro w hw
    refine (hD w).trans (mul_le_mul_of_nonneg_left (chiP_comp j _ ?_) hCV)
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [norm_sub_rev]; exact hw.trans hz
  have hx : x ∈ Metric.closedBall x ‖z‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hxz : x - z ∈ Metric.closedBall x ‖z‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; simp
  have := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hdiff w) hbd hxz hx
  simpa using this

/-- **`CloseStep` from `eq:close`** (gain reservation). -/
theorem closeStep_of_close (hClose : CloseStmt) : CloseStep := by
  intro d hd s a hs hsd ha t hst htd mexp CV hCV
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨c₁₀, hc₁₀, c, hc, hcl⟩ := hClose d hd s a hs hsd ha t hst htd mexp
  obtain ⟨CK, hCK, hK⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  set Cf : ℝ := CK * (CV * (4 ^ d * π ^ d)) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set a₀ : ℝ := 2 * Cf / c + 1 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have hCfa : Cf ≤ a₀ * c / 2 := by
    rw [ha₀]; field_simp; nlinarith
  refine ⟨a₀, ha₀0, min c₁₀ (1 / 2), lt_min hc₁₀ (by norm_num), a₀ * c / 2, by positivity, ?_⟩
  intro j κ' V hV x z hz hzle
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hK1 : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ mexp := one_le_pow₀ (by linarith [j.cast_nonneg (α := ℝ)])
  have hzr0 : ‖z‖ ≤ min c₁₀ (1 / 2) * r := by
    refine hzle.trans ?_
    exact div_le_self (by positivity) hK1
  have hzr : ‖z‖ ≤ r := hzr0.trans (by
    have : min c₁₀ (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
    nlinarith)
  have hzhalf : ‖z‖ ≤ 1 / 2 := hzr0.trans (by
    have : min c₁₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith)
  have hz₀ : ‖z‖ ≤ c₁₀ * r / (1 + (j : ℝ)) ^ mexp :=
    hzle.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le) (by positivity))
  have hQ := hcl j (cellCenter d j κ') x z hz hz₀
  dsimp only at hQ
  -- the first-order cost
  have hcomp : ∀ i, |z i| ≤ 1 / 2 := fun i => by
    have : |z i| ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z i
      simpa [Real.norm_eq_abs] using this
    linarith
  have hDG := hK z (norm_pos_iff.1 hz) hcomp
  have hinc := V_increment hV x z hzr
  set χx := chiP d j (cellCenter d j κ') (torusProj d x) with hχ
  have hχ0 : 0 ≤ χx := sq_nonneg _
  have hcost : |fderiv ℝ (kerL d s a) z (V (torusProj d x) - V (torusProj d (x - z)))| ≤
      Cf * (χx * ‖z‖ ^ (-s)) := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (kerL d s a) z).le_opNorm _).trans ?_
    have e : ‖z‖ ^ (-(s + 1)) * ‖z‖ = ‖z‖ ^ (-s) := by
      rw [← Real.rpow_add_one hz.ne']; congr 1; ring
    calc ‖fderiv ℝ (kerL d s a) z‖ * ‖V (torusProj d x) - V (torusProj d (x - z))‖
        ≤ (CK * ‖z‖ ^ (-(s + 1))) * (CV * (4 ^ d * π ^ d * χx) * ‖z‖) :=
          mul_le_mul hDG hinc (norm_nonneg _) (by positivity)
      _ = Cf * (χx * ‖z‖ ^ (-s)) := by rw [hCf, ← e]; ring
  -- exponents
  have hexp : (2 : ℝ) - (2 + s - t) = t - s := by ring
  have hsplit : ‖z‖ ^ (-s) = ‖z‖ ^ (t - s) * ‖z‖ ^ (-t) := by
    rw [← Real.rpow_add hz]; congr 1; ring
  have hzt : ‖z‖ ^ (t - s) ≤ r ^ (t - s) :=
    Real.rpow_le_rpow (norm_nonneg _) hzr (by linarith)
  set P : ℝ := r ^ (t - s) * χx * ‖z‖ ^ (-t) with hP
  have hzt0 : 0 ≤ ‖z‖ ^ (-t) := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hcostP : χx * ‖z‖ ^ (-s) ≤ P := by
    rw [hsplit, hP]
    have := mul_le_mul_of_nonneg_left hzt (mul_nonneg hχ0 hzt0)
    nlinarith
  unfold pairTerm
  rw [hexp]
  set Q := (∑' i, fderiv ℝ (fderiv ℝ (kerL d s a)) z
      (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j) i (torusProj d x) -
        locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j) i (torusProj d (x - z)))
      (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j) i (torusProj d x) -
        locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j) i (torusProj d (x - z)))) +
    fderiv ℝ (kerL d s a) z (accW d j (cellCenter d j κ') (2 + s - t) (locRad mexp j) x -
      accW d j (cellCenter d j κ') (2 + s - t) (locRad mexp j) (x - z)) with hQdef
  have hQ' : Q ≤ -c * χx * ‖z‖ ^ (-t) := hQ
  have hlamQ : a₀ * r ^ (t - s) * (c * χx * ‖z‖ ^ (-t)) ≤ -(a₀ * r ^ (t - s) * Q) := by
    have hl : 0 ≤ a₀ * r ^ (t - s) := by positivity
    have := mul_le_mul_of_nonneg_left hQ' hl
    nlinarith
  have hgain : a₀ * r ^ (t - s) * (c * χx * ‖z‖ ^ (-t)) = a₀ * c * P := by rw [hP]; ring
  have hc1 := le_abs_self (fderiv ℝ (kerL d s a) z (V (torusProj d x) - V (torusProj d (x - z))))
  have hc2 : Cf * (χx * ‖z‖ ^ (-s)) ≤ Cf * P := mul_le_mul_of_nonneg_left hcostP hCf0
  have hc3 : Cf * P ≤ a₀ * c / 2 * P := mul_le_mul_of_nonneg_right hCfa hP0
  have hfin : a₀ * c / 2 * r ^ (t - s) * χx * ‖z‖ ^ (-t) = a₀ * c / 2 * P := by rw [hP]; ring
  rw [hfin]
  linarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
