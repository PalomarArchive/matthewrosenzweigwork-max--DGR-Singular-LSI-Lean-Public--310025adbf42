module

public import RieszPoincare.Providers.PlanarModulus.Phi
public import RieszPoincare.Providers.PlanarModulus.Divergence
public import RieszPoincare.Providers.PlanarModulus.Kernel

@[expose] public section

/-!
# `th:planar#modulus-interaction` (App. B.4, L5380–L5422)

The pointwise lower bound for the weighted divergence of the corrected velocity
`V_i = W_i / q(x_i)` minus the interaction drift, at every collision-free configuration:

  `∑_i q(x_i)⁻¹ (∂_{t_i} W_i - W_i β ∂_{t_i} H_N) ≥ q₊⁻¹ J^{1-η} (n_* - η⁻¹)_+ - C N`
  (`modulus_interaction`),

with `C` depending only on `d, s, a, B, q₋, q₊, ω` (through the choice `K₀`, then `r₀`).

Route as in the source: `V_j - V_i ≥ -2δ/q₋ - 2ω(R)` (`vel_diff_lower`, from
`W_j - W_i ≥ -2δ`), the singular pair term is at least `-(β c s/N)(2/q₋ + 2) h(δ)` for
`R ≤ r₀` (domination `ψ(R) ≤ h(δ)`), absorbed by `eq:extra` once `2K₀/q₊ ≥ B c s (2/q₋ + 2)`;
the kernel remainder and the far pairs contribute `≥ -(β/N)(4/q₋) max(C_loc, C_far)` each
(`pair_bound`). Constants: source `3` for `|W|` is `2` here.
-/

set_option autoImplicit false

open Finset MeasureTheory Set Filter
open RieszPoincare.Providers.Planar
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarModulus

/-! ### Real-number lemmas -/

/-- `V_j - V_i ≥ -2δ/q₋ - 2ω` from `W_j - W_i ≥ -2δ`, `|W_i| ≤ 2`, `|1/Q_j - 1/Q_i| ≤ ω`. -/
lemma vel_diff_lower {Wi Wj Qi Qj δ ω qlo : ℝ} (hqlo : 0 < qlo) (hQi : qlo ≤ Qi) (hQj : qlo ≤ Qj)
    (hδ : 0 ≤ δ) (hW : -2 * δ ≤ Wj - Wi) (hWi : |Wi| ≤ 2) (hω : |1 / Qj - 1 / Qi| ≤ ω) :
    -2 * δ / qlo - 2 * ω ≤ Wj / Qj - Wi / Qi := by
  have hQj0 : 0 < Qj := hqlo.trans_le hQj
  have hQi0 : 0 < Qi := hqlo.trans_le hQi
  have e : Wj / Qj - Wi / Qi = (Wj - Wi) / Qj + Wi * (1 / Qj - 1 / Qi) := by
    field_simp; ring
  have h1 : -2 * δ / qlo ≤ (Wj - Wi) / Qj := by
    calc -2 * δ / qlo ≤ -2 * δ / Qj := by
          rw [div_le_div_iff₀ hqlo hQj0]; nlinarith
      _ ≤ (Wj - Wi) / Qj := div_le_div_of_nonneg_right hW hQj0.le
  have h2 : -(2 * ω) ≤ Wi * (1 / Qj - 1 / Qi) := by
    have : |Wi * (1 / Qj - 1 / Qi)| ≤ 2 * ω := by
      rw [abs_mul]
      exact mul_le_mul hWi hω (abs_nonneg _) (by norm_num)
    exact (abs_le.1 this).1
  rw [e]
  linarith

/-- The singular weight bound: `R^{-s-2}((2/q₋) z² + 2ω|z|) ≤ (2/q₋ + 2) ψ(R)` for `|z| ≤ R`. -/
lemma singular_weight_le {s w : ℝ} {R z qlo : ℝ} (hR : 0 < R) (hzR : |z| ≤ R) (hw : 0 ≤ w)
    (hqlo : 0 < qlo) :
    R ^ (-s - 2) * ((2 / qlo) * z ^ 2 + 2 * w * |z|) ≤
      (2 / qlo + 2) * (R ^ (-s) + w * R ^ (-s - 1)) := by
  have hRs : 0 < R ^ (-s) := Real.rpow_pos_of_pos hR _
  have e2 : R ^ (-s - 2) = R ^ (-s) / R ^ 2 := by
    rw [Real.rpow_sub hR, Real.rpow_two]
  have e1 : R ^ (-s - 1) = R ^ (-s) / R := by
    rw [Real.rpow_sub hR, Real.rpow_one]
  rw [e2, e1]
  have hz2 : z ^ 2 ≤ R ^ 2 := by
    have := abs_nonneg z
    rw [← sq_abs]; nlinarith
  have ha : R ^ (-s) / R ^ 2 * ((2 / qlo) * z ^ 2) ≤ (2 / qlo) * R ^ (-s) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ 2 / qlo := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hz2 (mul_nonneg this hRs.le)]
  have hb : R ^ (-s) / R ^ 2 * (2 * w * |z|) ≤ 2 * (w * (R ^ (-s) / R)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h' : R ^ (-s) * (2 * w * |z|) ≤ R ^ (-s) * (2 * w * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzR (by positivity)) hRs.le
    have e : 2 * (w * (R ^ (-s) / R)) * R ^ 2 = R ^ (-s) * (2 * w * R) := by
      field_simp
    rw [e]; exact h'
  have hc : 0 ≤ w * (R ^ (-s) / R) := mul_nonneg hw (div_nonneg hRs.le hR.le)
  have hd : 0 ≤ 2 / qlo := by positivity
  nlinarith

/-- **Pair bound** (L5394–L5419): the pair contribution plus its `eq:extra` share is bounded
below, uniformly in the configuration. -/
lemma pair_bound {s c β B K₀ qlo qhi C1 C2 r₀ : ℝ} (hs : 0 < s) (hc : 0 < c) (hβ : 0 ≤ β)
    (hβB : β ≤ B) (hqlo : 0 < qlo) (hK₀ : B * c * s * (2 / qlo + 2) * qhi / 2 ≤ K₀)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {Va Vb Qa Qb z R ω D Hval : ℝ} (hQa : qlo ≤ Qa ∧ Qa ≤ qhi) (hQb : qlo ≤ Qb ∧ Qb ≤ qhi)
    (hVa : |Va| ≤ 2 / qlo) (hVb : |Vb| ≤ 2 / qlo) (hR : 0 < R) (hzR : |z| ≤ R) (hω : 0 ≤ ω)
    (hrank1 : 0 ≤ z → -2 * z / qlo - 2 * ω ≤ Va - Vb)
    (hrank2 : z < 0 → -2 * (-z) / qlo - 2 * ω ≤ Vb - Va)
    (hH0 : 0 ≤ Hval) (hHψ : 0 < |z| → R ≤ r₀ → R ^ (-s) + ω * R ^ (-s - 1) ≤ Hval)
    (hnear : R ≤ r₀ → |D + c * s * R ^ (-s - 2) * z| ≤ C1)
    (hfar : r₀ < R → |D| ≤ C2) :
    -(B * (4 / qlo) * max C1 C2) ≤ -β * (Va - Vb) * D + K₀ * (Hval / Qa + Hval / Qb) := by
  have hQa0 : 0 < Qa := hqlo.trans_le hQa.1
  have hQb0 : 0 < Qb := hqlo.trans_le hQb.1
  have hqhi : 0 < qhi := hQa0.trans_le hQa.2
  have hB : 0 ≤ B := hβ.trans hβB
  have hdV : |Va - Vb| ≤ 4 / qlo := by
    have e4 : (4 : ℝ) / qlo = 2 / qlo + 2 / qlo := by ring
    have := abs_sub Va Vb
    linarith
  have hK₀0 : 0 ≤ K₀ := le_trans (by positivity) hK₀
  have hextra0 : 0 ≤ K₀ * (Hval / Qa + Hval / Qb) := by positivity
  have hM : 0 ≤ B * (4 / qlo) * max C1 C2 :=
    mul_nonneg (mul_nonneg hB (by positivity)) (le_max_of_le_left hC1)
  -- generic bound for a term `-β (Va - Vb) E` with `|E| ≤ C`
  have hrem : ∀ E C : ℝ, |E| ≤ C → C ≤ max C1 C2 →
      -(B * (4 / qlo) * max C1 C2) ≤ -β * (Va - Vb) * E := by
    intro E C hE hC
    have hE' : |E| ≤ max C1 C2 := hE.trans hC
    have h4 : 0 ≤ 4 / qlo := by positivity
    have hb : |β * (Va - Vb) * E| ≤ B * (4 / qlo) * max C1 C2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ]
      exact mul_le_mul (mul_le_mul hβB hdV (abs_nonneg _) hB) hE' (abs_nonneg _)
        (mul_nonneg hB h4)
    have h5 := (abs_le.1 hb).2
    have e : -β * (Va - Vb) * E = -(β * (Va - Vb) * E) := by ring
    rw [e]
    linarith
  rcases le_or_gt R r₀ with hRr | hRr
  · -- near pair
    set E := D + c * s * R ^ (-s - 2) * z with hE
    have hD : D = -(c * s * R ^ (-s - 2) * z) + E := by rw [hE]; ring
    have hEb := hnear hRr
    have h1 := hrem E C1 hEb (le_max_left _ _)
    -- singular part
    have hT : -((2 / qlo) * z ^ 2 + 2 * ω * |z|) ≤ (Va - Vb) * z := by
      rcases le_or_gt 0 z with hz | hz
      · have h := mul_le_mul_of_nonneg_right (hrank1 hz) hz
        have e : (-2 * z / qlo - 2 * ω) * z = -((2 / qlo) * z ^ 2 + 2 * ω * z) := by ring
        rw [abs_of_nonneg hz]; linarith
      · have h := mul_le_mul_of_nonneg_right (hrank2 hz) (le_of_lt (neg_pos.2 hz))
        have e1 : (-2 * -z / qlo - 2 * ω) * -z = -((2 / qlo) * z ^ 2 + 2 * ω * -z) := by ring
        have e2 : (Vb - Va) * -z = (Va - Vb) * z := by ring
        rw [abs_of_neg hz]; linarith
    have hRpow : 0 < R ^ (-s - 2) := Real.rpow_pos_of_pos hR _
    have hsing : -(β * c * s * ((2 / qlo + 2) * Hval)) ≤
        β * c * s * R ^ (-s - 2) * ((Va - Vb) * z) := by
      have hW := singular_weight_le (s := s) hR hzR hω hqlo
      have hbound : R ^ (-s - 2) * ((2 / qlo) * z ^ 2 + 2 * ω * |z|) ≤ (2 / qlo + 2) * Hval := by
        rcases eq_or_lt_of_le (abs_nonneg z) with hz0 | hz0
        · rw [← hz0]
          have : z = 0 := abs_eq_zero.1 hz0.symm
          subst this
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero]
          positivity
        · exact hW.trans (mul_le_mul_of_nonneg_left (hHψ hz0 hRr) (by positivity))
      have hbcs : 0 ≤ β * c * s := by positivity
      have := mul_le_mul_of_nonneg_left
        (show -((2 / qlo) * z ^ 2 + 2 * ω * |z|) * R ^ (-s - 2) ≤ (Va - Vb) * z * R ^ (-s - 2)
          from mul_le_mul_of_nonneg_right hT hRpow.le) hbcs
      nlinarith
    have hext : β * c * s * ((2 / qlo + 2) * Hval) ≤ K₀ * (Hval / Qa + Hval / Qb) := by
      have h2 : 2 * Hval / qhi ≤ Hval / Qa + Hval / Qb := by
        have ha : Hval / qhi ≤ Hval / Qa := div_le_div_of_nonneg_left hH0 hQa0 hQa.2
        have hb : Hval / qhi ≤ Hval / Qb := div_le_div_of_nonneg_left hH0 hQb0 hQb.2
        have : 2 * Hval / qhi = Hval / qhi + Hval / qhi := by ring
        linarith
      have hK : β * c * s * (2 / qlo + 2) ≤ K₀ * 2 / qhi := by
        rw [le_div_iff₀ hqhi]
        have : β * c * s * (2 / qlo + 2) * qhi ≤ B * c * s * (2 / qlo + 2) * qhi := by
          have : 0 ≤ c * s * (2 / qlo + 2) * qhi := by positivity
          nlinarith
        linarith
      calc β * c * s * ((2 / qlo + 2) * Hval) = (β * c * s * (2 / qlo + 2)) * Hval := by ring
        _ ≤ (K₀ * 2 / qhi) * Hval := mul_le_mul_of_nonneg_right hK hH0
        _ = K₀ * (2 * Hval / qhi) := by ring
        _ ≤ K₀ * (Hval / Qa + Hval / Qb) := mul_le_mul_of_nonneg_left h2 hK₀0
    have e : -β * (Va - Vb) * D =
        β * c * s * R ^ (-s - 2) * ((Va - Vb) * z) + -β * (Va - Vb) * E := by
      rw [hD]; ring
    rw [e]
    linarith
  · -- far pair
    have h1 := hrem D C2 (hfar hRr) (le_max_right _ _)
    linarith

/-! ### Geometry of a pair -/

section Pair
variable {d N : ℕ}

lemma fract_eq_of_coe_eq {x y : ℝ} (h : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    Int.fract x = Int.fract y := by
  rw [← equivIco_coe x, ← equivIco_coe y, h]

/-- With `z = (minImage (x_a - x_b))_k`: `{t_a - t_b} = z` if `z ≥ 0`. -/
lemma fract_coordT_sub_of_nonneg (k : Fin d) (X : Configuration d N) (a b : Fin N)
    (hz : 0 ≤ minImage (X a - X b) k) :
    Int.fract (coordT k X a - coordT k X b) = minImage (X a - X b) k := by
  have h : ((coordT k X a - coordT k X b : ℝ) : UnitAddCircle) =
      ((minImage (X a - X b) k : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_coordT, coe_coordT, coe_minImage]
    rfl
  rw [fract_eq_of_coe_eq h, Int.fract_eq_self.2 ⟨hz, by linarith [(minImage_mem (X a - X b) k).2]⟩]

/-- `{t_b - t_a} = -z` if `z < 0`. -/
lemma fract_coordT_sub_of_neg (k : Fin d) (X : Configuration d N) (a b : Fin N)
    (hz : minImage (X a - X b) k < 0) :
    Int.fract (coordT k X b - coordT k X a) = -minImage (X a - X b) k := by
  have h : ((coordT k X b - coordT k X a : ℝ) : UnitAddCircle) =
      ((-minImage (X a - X b) k : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_coordT, coe_coordT, AddCircle.coe_neg, coe_minImage]
    simp
  rw [fract_eq_of_coe_eq h, Int.fract_eq_self.2 ⟨by linarith, by linarith [(minImage_mem (X a - X b) k).1]⟩]

/-- `‖t_a - t_b‖_𝕋 = |z|` (and the same for `t_b - t_a`). -/
lemma norm_coordT_sub (k : Fin d) (X : Configuration d N) (a b : Fin N) :
    ‖((coordT k X a - coordT k X b : ℝ) : UnitAddCircle)‖ = |minImage (X a - X b) k| := by
  have h : ((coordT k X a - coordT k X b : ℝ) : UnitAddCircle) =
      ((minImage (X a - X b) k : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_coordT, coe_coordT, coe_minImage]
    rfl
  rw [h, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2]
  simpa using abs_minImage_le (X a - X b) k

lemma norm_coordT_sub' (k : Fin d) (X : Configuration d N) (a b : Fin N) :
    ‖((coordT k X b - coordT k X a : ℝ) : UnitAddCircle)‖ = |minImage (X a - X b) k| := by
  rw [← norm_coordT_sub k X a b, ← norm_neg, ← AddCircle.coe_neg, neg_sub]

/-- The modulus along the minimal image: `|1/q(x_a) - 1/q(x_b)| ≤ ω(‖z_{ab}‖)`. -/
lemma modulus_minImage (q : UnitAddTorus (Fin d) → ℝ) (w : ℝ → ℝ)
    (hmod : ∀ x y : EuclideanSpace ℝ (Fin d),
      |1 / q (torusProj d x) - 1 / q (torusProj d y)| ≤ w ‖x - y‖)
    (X : Configuration d N) (a b : Fin N) :
    |1 / q (X a) - 1 / q (X b)| ≤ w ‖minImage (X a - X b)‖ := by
  have h := hmod (minImage (X b) + minImage (X a - X b)) (minImage (X b))
  rwa [torusProj_add, torusProj_minImage, torusProj_minImage, add_sub_cancel,
    add_sub_cancel_left] at h

end Pair

end RieszPoincare.Providers.PlanarModulus
