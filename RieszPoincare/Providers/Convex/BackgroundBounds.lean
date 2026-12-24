module

public import RieszPoincare.Providers.Convex.LiftEquivalence
public import RieszPoincare.Providers.TorusKernel.KernelRegularity
public import RieszPoincare.Defs.torusRep
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

set_option autoImplicit false

/-!
# Background bounds from torus semiconvexity (graph node `eq:torus-background-bounds`)

Source: main L133–L139.  If `b` is continuous on `𝕋^d`, `∫ e^b = 1`, and the periodic lift
`b̃(x) = b(x mod ℤ^d)` makes `b̃ + κ|x|²/2` convex on `ℝ^d`, then `κ ≥ 0`,
`|∇b̃| ≤ √d κ/2`, `osc b ≤ dκ/4` and `e^{-dκ/4} ≤ e^b ≤ e^{dκ/4}`.


oscillation bound.  Convexity between `y`, `y + e_j` (resp. `y + δ e_j - e_j`) and periodicity give
the one-dimensional bound `|b̃(y + δ e_j) - b̃(y)| ≤ κ/2 · δ(1-δ) ≤ κ/2 · |δ|` for `|δ| ≤ 1`;
chaining coordinates gives `|b̃(y+v) - b̃(y)| ≤ κ/2 Σ|v_j|`, hence `b̃` is `√d κ/2`-Lipschitz
(so `‖Db̃‖ ≤ √d κ/2` wherever it exists, and `b̃` is a.e. differentiable by Rademacher), and
`osc b ≤ dκ/4` (coordinates reduced to `|v_j| ≤ 1/2`).  Normalization gives the density bounds.
-/

open MeasureTheory Set
open RieszPoincareDraft

namespace RieszPoincare.Providers.Convex

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `torusProj` is invariant under integer translations. -/
theorem torusProj_add_int (x w : E) (hw : ∀ j, ∃ m : ℤ, w j = m) :
    torusProj d (x + w) = torusProj d x := by
  funext j
  obtain ⟨m, hm⟩ := hw j
  simp only [torusProj, PiLp.add_apply, hm]
  rw [AddCircle.coe_add, show ((m : ℝ)) = m • (1 : ℝ) by simp, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

theorem torusProj_torusRep' (x : UnitAddTorus (Fin d)) : torusProj d (torusRep d x) = x := by
  funext j
  simp only [torusProj, torusRep]
  exact AddCircle.coe_equivIco

section OneCoordinate

theorem coord_up {f : E → ℝ} {κ : ℝ} (hconv : ConvexOn ℝ univ (fun x : E => f x + κ / 2 * ‖x‖ ^ 2)) {e : E}
    (he : ‖e‖ = 1) (hper : ∀ z, f (z + e) = f z) (y : E) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    f (y + δ • e) - f y ≤ κ / 2 * δ * (1 - δ) := by
  have H := hconv.2 (mem_univ y) (mem_univ (y + e)) (sub_nonneg.2 h1) h0 (by ring)
  have hpt : (1 - δ) • y + δ • (y + e) = y + δ • e := by module
  rw [hpt] at H
  simp only [smul_eq_mul, hper] at H
  have n1 : ‖y + δ • e‖ ^ 2 = ‖y‖ ^ 2 + 2 * δ * inner ℝ y e + δ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, he, Real.norm_eq_abs, sq_abs]
    ring
  have n2 : ‖y + e‖ ^ 2 = ‖y‖ ^ 2 + 2 * inner ℝ y e + 1 := by
    rw [norm_add_sq_real, he]; ring
  rw [n1, n2] at H
  linear_combination H

theorem coord_down {f : E → ℝ} {κ : ℝ} (hconv : ConvexOn ℝ univ (fun x : E => f x + κ / 2 * ‖x‖ ^ 2)) {e : E}
    (he : ‖e‖ = 1) (hper : ∀ z, f (z - e) = f z) (y : E) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    f y - f (y + δ • e) ≤ κ / 2 * δ * (1 - δ) := by
  have H := hconv.2 (mem_univ (y + δ • e)) (mem_univ (y + δ • e - e)) (sub_nonneg.2 h1) h0
    (by ring)
  have hpt : (1 - δ) • (y + δ • e) + δ • (y + δ • e - e) = y := by module
  rw [hpt] at H
  simp only [smul_eq_mul, hper] at H
  have n1 : ‖y + δ • e‖ ^ 2 = ‖y‖ ^ 2 + 2 * δ * inner ℝ y e + δ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, he, Real.norm_eq_abs, sq_abs]
    ring
  have n2 : ‖y + δ • e - e‖ ^ 2 = ‖y‖ ^ 2 + 2 * (δ - 1) * inner ℝ y e + (δ - 1) ^ 2 := by
    rw [show y + δ • e - e = y + (δ - 1) • e by module, norm_add_sq_real, inner_smul_right,
      norm_smul, mul_pow, he, Real.norm_eq_abs, sq_abs]
    ring
  rw [n1, n2] at H
  linear_combination H

theorem coord_abs {f : E → ℝ} {κ : ℝ} (hconv : ConvexOn ℝ univ (fun x : E => f x + κ / 2 * ‖x‖ ^ 2)) (hκ : 0 ≤ κ)
    {e : E} (he : ‖e‖ = 1) (hper : ∀ z, f (z + e) = f z) (y : E) {δ : ℝ} (hδ : |δ| ≤ 1) :
    |f (y + δ • e) - f y| ≤ κ / 2 * |δ| := by
  have hper' : ∀ z, f (z - e) = f z := fun z => by rw [← hper (z - e), sub_add_cancel]
  rcases le_total 0 δ with h0 | h0
  · rw [abs_of_nonneg h0] at hδ ⊢
    have u := coord_up hconv he hper y h0 hδ
    have v := coord_down hconv he hper' y h0 hδ
    have w : κ / 2 * δ * (1 - δ) ≤ κ / 2 * δ := by nlinarith [mul_nonneg hκ (sq_nonneg δ)]
    rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonpos h0] at hδ ⊢
    have h0' : 0 ≤ -δ := by linarith
    have hy : y + δ • e + (-δ) • e = y := by module
    have u := coord_up hconv he hper (y + δ • e) h0' hδ
    have v := coord_down hconv he hper' (y + δ • e) h0' hδ
    rw [hy] at u v
    have w : κ / 2 * -δ * (1 - -δ) ≤ κ / 2 * -δ := by nlinarith [mul_nonneg hκ (sq_nonneg δ)]
    rw [abs_le]; constructor <;> linarith

end OneCoordinate

section Lift

theorem lift_periodic {b : UnitAddTorus (Fin d) → ℝ} (j : Fin d) (z : E) :
    b (torusProj d (z + EuclideanSpace.single j 1)) = b (torusProj d z) := by
  rw [torusProj_add_int]
  intro k
  by_cases h : k = j
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

theorem norm_single_one (j : Fin d) : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  simp

/-- Chained coordinate bound: `|b̃(y + v) - b̃(y)| ≤ κ/2 Σ_j |v_j|` when every `|v_j| ≤ 1`. -/
theorem lift_sum_bound {b : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hconv : ConvexOn ℝ univ (fun x : E => b (torusProj d x) + κ / 2 * ‖x‖ ^ 2)) (hκ : 0 ≤ κ)
    (v : E) (hv : ∀ j, |v j| ≤ 1) (y : E) :
    |b (torusProj d (y + v)) - b (torusProj d y)| ≤ κ / 2 * ∑ j, |v j| := by
  have key : ∀ S : Finset (Fin d), ∀ y : E,
      |b (torusProj d (y + ∑ j ∈ S, v j • EuclideanSpace.single j (1 : ℝ))) - b (torusProj d y)|
        ≤ κ / 2 * ∑ j ∈ S, |v j| := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro y; simp
    | insert a S ha ih =>
      intro y
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc]
      have h1 := ih (y + v a • EuclideanSpace.single a 1)
      have h2 := coord_abs (f := fun x => b (torusProj d x)) hconv hκ (norm_single_one a)
        (fun z => lift_periodic a z) y (hv a)
      calc _ ≤ |b (torusProj d (y + v a • EuclideanSpace.single a 1 +
              ∑ j ∈ S, v j • EuclideanSpace.single j 1)) -
              b (torusProj d (y + v a • EuclideanSpace.single a 1))| +
            |b (torusProj d (y + v a • EuclideanSpace.single a 1)) - b (torusProj d y)| :=
            abs_sub_le _ _ _
        _ ≤ κ / 2 * ∑ j ∈ S, |v j| + κ / 2 * |v a| := add_le_add h1 h2
        _ = κ / 2 * (|v a| + ∑ j ∈ S, |v j|) := by ring
  have hv' : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have := key Finset.univ y
  rwa [← hv'] at this

theorem sum_abs_le_sqrt_mul_norm (v : E) : ∑ j, |v j| ≤ Real.sqrt d * ‖v‖ := by
  have hs : (∑ j, |v j|) ^ 2 ≤ d * ‖v‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun j => |v j|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at this
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using this
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.le_sqrt_of_sq_le hs

/-- The rounded residual `v - round v`, coordinatewise. -/
noncomputable def roundResidual (v : E) : E := WithLp.toLp 2 (fun j => v j - round (v j))

theorem roundResidual_apply (v : E) (j : Fin d) : roundResidual v j = v j - round (v j) := rfl

theorem lift_add_roundResidual {b : UnitAddTorus (Fin d) → ℝ} (y v : E) :
    b (torusProj d (y + v)) = b (torusProj d (y + roundResidual v)) := by
  have : y + v = (y + roundResidual v) + (v - roundResidual v) := by abel
  rw [this, torusProj_add_int]
  intro j
  exact ⟨round (v j), by simp [roundResidual_apply]⟩

end Lift

/-- **Node `eq:torus-background-bounds`** (source main L133–L139).  For continuous `b` on `𝕋^d`
(`d ≥ 1`) with `∫ e^b = 1` and `x ↦ b(x mod ℤ^d) + κ/2 ‖x‖²` convex on `ℝ^d`:
`κ ≥ 0`; the lift is `√d κ/2`-Lipschitz, hence a.e. differentiable with
`|∇b| ≤ √d κ/2` (at every point, `fderiv` being `0` off differentiability points);
`osc b ≤ dκ/4`; and `e^{-dκ/4} ≤ e^b ≤ e^{dκ/4}`. -/
theorem torus_background_bounds (d : ℕ) (hd : 1 ≤ d) (b : UnitAddTorus (Fin d) → ℝ)
    (hb : Continuous b) (κ : ℝ) (hnorm : ∫ x, Real.exp (b x) = 1)
    (hconv : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) => b (torusProj d x) + κ / 2 * ‖x‖ ^ 2)) :
    0 ≤ κ ∧
    LipschitzWith (Real.toNNReal (Real.sqrt d * κ / 2)) (fun x => b (torusProj d x)) ∧
    (∀ᵐ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ (fun y => b (torusProj d y)) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun y => b (torusProj d y)) x‖ ≤ Real.sqrt d * κ / 2) ∧
    (∀ x y : UnitAddTorus (Fin d), b x - b y ≤ d * κ / 4) ∧
    (∀ x : UnitAddTorus (Fin d),
      Real.exp (-(d * κ / 4)) ≤ Real.exp (b x) ∧ Real.exp (b x) ≤ Real.exp (d * κ / 4)) := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => b (torusProj d x) with hf_def
  have hfc : Continuous f := hb.comp (continuous_torusProj d)
  -- κ ≥ 0
  have hκ : 0 ≤ κ := by
    have j : Fin d := ⟨0, hd⟩
    have h := (convexOn_iff_secondDiff hfc κ).1 hconv 0 (EuclideanSpace.single j 1)
    have hp : f (0 - EuclideanSpace.single j 1) = f 0 := by
      have := lift_periodic (b := b) j (0 - EuclideanSpace.single j 1)
      simpa [f] using this.symm
    have hp' : f (0 + EuclideanSpace.single j 1) = f 0 := lift_periodic (b := b) j 0
    rw [hp, hp', norm_single_one] at h
    linarith
  -- Lipschitz
  have hlipb : ∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ Real.sqrt d * κ / 2 * ‖x - y‖ := by
    intro x y
    have hx : f x = f (y + roundResidual (x - y)) := by
      have := lift_add_roundResidual (b := b) y (x - y)
      simpa [f] using this
    rw [hx]
    have hr : ∀ j, |roundResidual (x - y) j| ≤ 1 := fun j => by
      rw [roundResidual_apply]; linarith [abs_sub_round ((x - y) j)]
    refine (lift_sum_bound hconv hκ _ hr y).trans ?_
    have hs : ∑ j, |roundResidual (x - y) j| ≤ ∑ j, |(x - y) j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [roundResidual_apply]
      simpa using round_le ((x - y) j) 0
    have := sum_abs_le_sqrt_mul_norm (x - y)
    calc κ / 2 * ∑ j, |roundResidual (x - y) j| ≤ κ / 2 * (Real.sqrt d * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hs.trans this) (by linarith)
      _ = Real.sqrt d * κ / 2 * ‖x - y‖ := by ring
  have hL0 : 0 ≤ Real.sqrt d * κ / 2 := by positivity
  have hlip : LipschitzWith (Real.toNNReal (Real.sqrt d * κ / 2)) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0]
    exact hlipb x y
  -- oscillation
  have hosc : ∀ p q : UnitAddTorus (Fin d), b p - b q ≤ d * κ / 4 := by
    intro p q
    set x := torusRep d p
    set y := torusRep d q
    have hp : b p = f (y + roundResidual (x - y)) := by
      have := lift_add_roundResidual (b := b) y (x - y)
      simp only [add_sub_cancel] at this
      calc b p = b (torusProj d x) := by simp [x, torusProj_torusRep']
        _ = _ := this
    have hq : b q = f y := by simp [f, y, torusProj_torusRep']
    have hr : ∀ j, |roundResidual (x - y) j| ≤ 1 / 2 := fun j => by
      rw [roundResidual_apply]; exact abs_sub_round _
    have h := lift_sum_bound hconv hκ _ (fun j => (hr j).trans (by norm_num)) y
    have hs : ∑ j, |roundResidual (x - y) j| ≤ d * (1 / 2) := by
      calc ∑ j, |roundResidual (x - y) j| ≤ ∑ _j : Fin d, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun j _ => hr j
        _ = d * (1 / 2) := by simp
    rw [hp, hq]
    have := (le_abs_self _).trans h
    have : κ / 2 * ∑ j, |roundResidual (x - y) j| ≤ κ / 2 * (d * (1 / 2)) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith
  -- density bounds
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hexpc : Continuous fun x => Real.exp (b x) := Real.continuous_exp.comp hb
  have hexpi : Integrable fun x => Real.exp (b x) :=
    hexpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨ymin, -, hymin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hb.continuousOn
  obtain ⟨ymax, -, hymax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hb.continuousOn
  have hmin : b ymin ≤ 0 := by
    have : ∫ _x : UnitAddTorus (Fin d), Real.exp (b ymin) ≤ ∫ x, Real.exp (b x) :=
      integral_mono (integrable_const _) hexpi fun x =>
        Real.exp_le_exp.2 (hymin (mem_univ x))
    rw [hnorm, integral_const, probReal_univ, one_smul] at this
    simpa using this
  have hmax : 0 ≤ b ymax := by
    have : ∫ x, Real.exp (b x) ≤ ∫ _x : UnitAddTorus (Fin d), Real.exp (b ymax) :=
      integral_mono hexpi (integrable_const _) fun x =>
        Real.exp_le_exp.2 (hymax (mem_univ x))
    rw [hnorm, integral_const, probReal_univ, one_smul] at this
    simpa using this
  refine ⟨hκ, hlip, hlip.ae_differentiableAt, fun x => ?_, hosc, fun x => ⟨?_, ?_⟩⟩
  · have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
    rwa [Real.coe_toNNReal _ hL0] at this
  · exact Real.exp_le_exp.2 (by linarith [hosc ymax x])
  · exact Real.exp_le_exp.2 (by linarith [hosc x ymin])

end RieszPoincare.Providers.Convex
