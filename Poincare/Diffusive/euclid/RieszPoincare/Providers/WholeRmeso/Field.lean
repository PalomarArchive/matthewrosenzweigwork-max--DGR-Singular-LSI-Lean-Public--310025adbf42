import RieszPoincare.Providers.WholeRmeso.FieldScalar
import RieszPoincare.Providers.WholeRmeso.CoreSteps

set_option autoImplicit false

/-!
# `FieldStep` (`sec:Rlocal#newtonian-field`, field part, L3001–L3010)

`W₀(y) = G(|y|²) y` (`FieldScalar.lean`) has `div W₀(y) = d G + 2|y|² G' = Φ(|y|²) = ψ(y +
(1/2,…))`, `|W₀(y)| ≤ C|y|(1+|y|²)^{-d/2}`, `‖DW₀(y)‖ ≤ C(1+|y|²)^{-d/2}`.  For the cell
`Q = (j, κ)` with centre `c` and side `r`, `W(x) = r W₀((x − c)/r)` has `DW(x) = DW₀((x−c)/r)`,
hence `div W = ψ_Q`, `|W| ≤ C R_x χ`, `|∇W| ≤ C χ` with `χ = (1 + |x−c|²/r²)^{-d/2}`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-- The unit-scale radial field `W₀(y) = G(|y|²) y`. -/
noncomputable def fieldW0 (d : ℕ) (y : OneParticle d) : OneParticle d := fieldG d (‖y‖ ^ 2) • y

/-- The cell field `W(x) = r W₀((x − c)/r)`. -/
noncomputable def fieldW (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) : OneParticle d :=
  side j • fieldW0 d ((side j)⁻¹ • (x - cellCenter j κ))

lemma contDiff_fieldW0 (hd : 2 ≤ d) : ContDiff ℝ ∞ (fieldW0 d) := by
  unfold fieldW0
  exact ((contDiff_fieldG hd).comp (contDiff_norm_sq ℝ)).smul contDiff_id

lemma fderiv_fieldW0_apply (hd : 2 ≤ d) (y v : OneParticle d) :
    fderiv ℝ (fieldW0 d) y v = fieldG d (‖y‖ ^ 2) • v +
      (2 * deriv (fieldG d) (‖y‖ ^ 2) * ⟪y, v⟫) • y := by
  have hG : HasDerivAt (fieldG d) (deriv (fieldG d) (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
    (((contDiff_fieldG hd).differentiable (by simp)) _).hasDerivAt
  have hn : HasFDerivAt (fun x : OneParticle d => ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hc := hG.comp_hasFDerivAt y hn
  have hW := hc.smul (hasFDerivAt_id y)
  have e : fieldW0 d = (fieldG d ∘ fun x : OneParticle d => ‖x‖ ^ 2) • id := rfl
  rw [e, hW.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply, id,
    innerSL_apply_apply, smul_eq_mul]
  congr 2; ring

lemma div_fieldW0 (hd : 2 ≤ d) (y : OneParticle d) :
    ∑ k, (fderiv ℝ (fieldW0 d) y (EuclideanSpace.single k 1)) k = bumpProfile d (‖y‖ ^ 2) := by
  rw [← fieldG_ode hd (sq_nonneg ‖y‖)]
  have hsq : ∑ k, y k * y k = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have hk : ∀ k, (fderiv ℝ (fieldW0 d) y (EuclideanSpace.single k 1)) k =
      fieldG d (‖y‖ ^ 2) + 2 * deriv (fieldG d) (‖y‖ ^ 2) * (y k * y k) := by
    intro k
    rw [fderiv_fieldW0_apply hd]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
      one_mul, starRingEnd_apply, star_trivial]
    rw [show (EuclideanSpace.single k (1 : ℝ) : OneParticle d) k = 1 by simp]
    ring
  simp_rw [hk]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hsq]
  ring

lemma norm_fderiv_fieldW0_le (hd : 2 ≤ d) (y : OneParticle d) :
    ‖fderiv ℝ (fieldW0 d) y‖ ≤
      fieldG d (‖y‖ ^ 2) + 2 * ‖y‖ ^ 2 * |deriv (fieldG d) (‖y‖ ^ 2)| := by
  have hG0 := fieldG_nonneg hd (sq_nonneg ‖y‖)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_fieldW0_apply hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG0]
  have hcs : |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
  have : |2 * deriv (fieldG d) (‖y‖ ^ 2) * ⟪y, v⟫| * ‖y‖ ≤
      2 * ‖y‖ ^ 2 * |deriv (fieldG d) (‖y‖ ^ 2)| * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left hcs
      (by positivity : (0 : ℝ) ≤ 2 * |deriv (fieldG d) (‖y‖ ^ 2)|)
    nlinarith [norm_nonneg y, norm_nonneg v, abs_nonneg (deriv (fieldG d) (‖y‖ ^ 2))]
  nlinarith

/-! ### The cell field -/

lemma cellCoord_sub_halfPt (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) :
    cellCoord j κ x - halfPt d = (side j)⁻¹ • (x - cellCenter j κ) := by
  ext k
  simp only [cellCoord, halfPt, cellCenter, PiLp.sub_apply, PiLp.toLp_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hs := side_mul_two_pow j
  have hs0 := side_pos j
  have : (side j)⁻¹ = (2 : ℝ) ^ j := by
    unfold side; rw [inv_inv]
  rw [this, mul_sub, ← mul_assoc, mul_comm ((2 : ℝ) ^ j) (side j), hs, one_mul]
  ring

lemma fderiv_fieldW (hd : 2 ≤ d) (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) :
    fderiv ℝ (fieldW j κ) x =
      fderiv ℝ (fieldW0 d) ((side j)⁻¹ • (x - cellCenter j κ)) := by
  have hs0 := (side_pos j).ne'
  set y := (side j)⁻¹ • (x - cellCenter j κ)
  have hA : HasFDerivAt (fun x : OneParticle d => (side j)⁻¹ • (x - cellCenter j κ))
      ((side j)⁻¹ • ContinuousLinearMap.id ℝ (OneParticle d)) x := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (cellCenter j κ)).const_smul ((side j)⁻¹ : ℝ)
  have hW0 : HasFDerivAt (fieldW0 d) (fderiv ℝ (fieldW0 d) y) y :=
    (((contDiff_fieldW0 hd).differentiable (by simp)) y).hasFDerivAt
  have hcomp : HasFDerivAt (side j •
      (fieldW0 d ∘ fun x : OneParticle d => (side j)⁻¹ • (x - cellCenter j κ)))
      (side j • ((fderiv ℝ (fieldW0 d) y).comp
        ((side j)⁻¹ • ContinuousLinearMap.id ℝ (OneParticle d)))) x :=
    (hW0.comp x hA).const_smul (side j)
  have e : fieldW j κ = side j •
      (fieldW0 d ∘ fun x : OneParticle d => (side j)⁻¹ • (x - cellCenter j κ)) := rfl
  rw [e, hcomp.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.map_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul]

lemma contDiff_fieldW (hd : 2 ≤ d) (j : ℕ) (κ : Fin d → ℤ) : ContDiff ℝ ∞ (fieldW j κ) := by
  unfold fieldW
  have h1 : ContDiff ℝ ∞ fun x : OneParticle d => (side j)⁻¹ • (x - cellCenter j κ) :=
    (contDiff_id.sub contDiff_const).const_smul _
  exact ((contDiff_fieldW0 hd).comp h1).const_smul _

lemma chiP_eq (j : ℕ) (c x : OneParticle d) :
    chiP j c x = (1 + ‖(side j)⁻¹ • (x - c)‖ ^ 2) ^ (-(d : ℝ) / 2) := by
  unfold chiP profH
  have hs0 := side_pos j
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, mul_pow, inv_pow, inv_mul_eq_div,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

lemma RX_eq (j : ℕ) (c x : OneParticle d) :
    RX j c x = side j * (1 + ‖(side j)⁻¹ • (x - c)‖) := by
  unfold RX
  have hs0 := side_pos j
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, mul_add, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hs0.ne', one_mul]

/-- **`FieldStep`** (`sec:Rlocal#newtonian-field`, field part). -/
theorem fieldStep : FieldStep := by
  intro d hd
  obtain ⟨CG, hCG0, hCG⟩ := fieldG_decay hd
  obtain ⟨CD, hCD0, hCD⟩ := fieldG_deriv_decay hd
  refine ⟨CG + CD, by positivity, fun j κ => ⟨fieldW j κ, ⟨contDiff_fieldW hd j κ, ?_, ?_⟩, ?_⟩⟩
  · -- `|W| ≤ C R_x χ`
    intro x
    set y := (side j)⁻¹ • (x - cellCenter j κ)
    have hs0 := side_pos j
    have hG0 := fieldG_nonneg hd (sq_nonneg ‖y‖)
    have hw : 0 < (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hchi : chiP j (cellCenter j κ) x * (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) = 1 := by
      rw [chiP_eq, ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have hGle : fieldG d (‖y‖ ^ 2) ≤ CG * chiP j (cellCenter j κ) x := by
      have h1 := hCG _ (sq_nonneg ‖y‖)
      have : fieldG d (‖y‖ ^ 2) = fieldG d (‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) *
          chiP j (cellCenter j κ) x := by
        rw [mul_assoc, mul_comm _ (chiP _ _ _), hchi, mul_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 (by unfold chiP; positivity)
    have hnorm : ‖fieldW j κ x‖ = side j * (fieldG d (‖y‖ ^ 2) * ‖y‖) := by
      unfold fieldW fieldW0
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0,
        abs_of_nonneg hG0]
    rw [hnorm, RX_eq]
    have hchi0 : 0 ≤ chiP j (cellCenter j κ) x := by unfold chiP; positivity
    calc side j * (fieldG d (‖y‖ ^ 2) * ‖y‖) ≤ side j * (CG * chiP j (cellCenter j κ) x *
          (1 + ‖y‖)) := by
          gcongr
          · linarith [norm_nonneg y]
      _ ≤ (CG + CD) * (side j * (1 + ‖y‖)) * chiP j (cellCenter j κ) x := by
          have : 0 ≤ side j * (1 + ‖y‖) * chiP j (cellCenter j κ) x := by positivity
          nlinarith
  · -- `|∇W| ≤ C χ`
    intro x
    set y := (side j)⁻¹ • (x - cellCenter j κ)
    rw [fderiv_fieldW hd]
    refine (norm_fderiv_fieldW0_le hd y).trans ?_
    have h1 := hCD _ (sq_nonneg ‖y‖)
    have hchi : chiP j (cellCenter j κ) x * (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) = 1 := by
      rw [chiP_eq, ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have hchi0 : 0 ≤ chiP j (cellCenter j κ) x := by unfold chiP; positivity
    set A := fieldG d (‖y‖ ^ 2) + 2 * ‖y‖ ^ 2 * |deriv (fieldG d) (‖y‖ ^ 2)|
    have : A = A * (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) * chiP j (cellCenter j κ) x := by
      rw [mul_assoc, mul_comm _ (chiP _ _ _), hchi, mul_one]
    rw [this]
    calc A * (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) * chiP j (cellCenter j κ) x ≤
        CD * chiP j (cellCenter j κ) x := mul_le_mul_of_nonneg_right h1 hchi0
      _ ≤ (CG + CD) * chiP j (cellCenter j κ) x := by nlinarith
  · -- `div W = ψ_Q`
    intro x
    rw [fderiv_fieldW hd, div_fieldW0 hd]
    unfold psiQ cubeBump
    rw [cellCoord_sub_halfPt]

end RieszPoincare.Providers.WholeRmeso
