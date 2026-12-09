module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Basic
public import UniformLSI.Lib.UpperLap.Lift

/-!
# One-site slices of smooth labeled tests

For a configuration `X` and a label `i`, the slice `Y ↦ f(X^{i → Y 0})` of a smooth labeled test
`f` is a smooth test on `Config d 1`; its gradient is block `i` of `∇f` at `X^{i → Y 0}`
(`norm_sq_labeledGradient_slice`), and `‖∇f‖² = ∑_i |∇_i f|²` (`norm_sq_eq_sum_blk`).

The one-site potential of the heat-smoothed kernel is the charge potential of the point charges
`(β/N) δ_{x_j}`, `j ≠ i`, of total mass at most `β` (`sitePot_heatSmooth_eq`,
`siteCharge_univ_le`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.GlobalPI

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.ReplGap

variable {d N : ℕ}

/-! ### Insertion of one particle in cover coordinates -/

/-- Insertion of a one-particle cover point into block `i` (linear part). -/
noncomputable def insertLin (i : Fin N) : Cover d 1 →ₗ[ℝ] Cover d N where
  toFun y := WithLp.toLp 2 fun c : Fin N × Fin d => if c.1 = i then y (0, c.2) else 0
  map_add' y y' := by
    ext c
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' r y := by
    ext c
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Insertion of a one-particle cover point into block `i`. -/
noncomputable def insertL (i : Fin N) : Cover d 1 →L[ℝ] Cover d N :=
  LinearMap.toContinuousLinearMap (insertLin i)

theorem insertL_apply (i : Fin N) (y : Cover d 1) (c : Fin N × Fin d) :
    insertL i y c = if c.1 = i then y (0, c.2) else 0 := rfl

/-- The representative of `X` with block `i` cleared. -/
noncomputable def insertBase (X : Config d N) (i : Fin N) : Cover d N :=
  WithLp.toLp 2 fun c : Fin N × Fin d => if c.1 = i then 0 else coverRep X c

theorem insertBase_apply (X : Config d N) (i : Fin N) (c : Fin N × Fin d) :
    insertBase X i c = if c.1 = i then 0 else coverRep X c := rfl

theorem coverProj_insert (X : Config d N) (i : Fin N) (y : Cover d 1) :
    coverProj (insertBase X i + insertL i y) = Function.update X i (coverProj y 0) := by
  funext j k
  have hX := congrFun (congrFun (Calculus.coverProj_coverRep X) j) k
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    show (((insertBase X j + insertL j y) (j, k) : ℝ) : UnitAddCircle) = ((y (0, k) : ℝ) : _)
    rw [PiLp.add_apply, insertBase_apply, insertL_apply]
    simp
  · rw [Function.update_of_ne hj]
    show (((insertBase X i + insertL i y) (j, k) : ℝ) : UnitAddCircle) = X j k
    rw [PiLp.add_apply, insertBase_apply, insertL_apply]
    simp only [hj, ↓reduceIte, add_zero]
    exact hX

theorem insertL_single (i : Fin N) (c : Fin 1 × Fin d) :
    insertL i (EuclideanSpace.single c (1 : ℝ)) = EuclideanSpace.single (i, c.2) (1 : ℝ) := by
  obtain ⟨c1, c2⟩ := c
  have hc1 : c1 = 0 := Subsingleton.elim _ _
  subst hc1
  ext ⟨j, k⟩
  rw [insertL_apply]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-! ### The slice of a smooth test -/

/-- The slice `Y ↦ f(X^{i → Y 0})`. -/
def slice (f : Config d N → ℝ) (X : Config d N) (i : Fin N) (Y : Config d 1) : ℝ :=
  f (Function.update X i (Y 0))

theorem slice_comp_coverProj (f : Config d N → ℝ) (X : Config d N) (i : Fin N) :
    slice f X i ∘ coverProj = (f ∘ coverProj) ∘ fun y => insertBase X i + insertL i y := by
  funext y
  simp only [Function.comp_apply, slice, coverProj_insert]

theorem isSmoothTest_slice {f : Config d N → ℝ} (hf : IsSmoothTest f) (X : Config d N)
    (i : Fin N) : IsSmoothTest (slice f X i) := by
  unfold IsSmoothTest
  rw [slice_comp_coverProj]
  exact hf.comp (contDiff_const.add (insertL i).contDiff)

theorem labeledGradient_slice_apply {f : Config d N → ℝ} (hf : IsSmoothTest f) (X : Config d N)
    (i : Fin N) (Y : Config d 1) (c : Fin 1 × Fin d) :
    labeledGradient (slice f X i) (isSmoothTest_slice hf X i) Y c =
      labeledGradient f hf (Function.update X i (Y 0)) (i, c.2) := by
  have hF : Differentiable ℝ (f ∘ coverProj) := hf.differentiable (by simp)
  have he : ∀ y : Cover d 1, HasFDerivAt (fun y => insertBase X i + insertL i y)
      (insertL i : Cover d 1 →L[ℝ] Cover d N) y := fun y =>
    (insertL i).hasFDerivAt.const_add _
  unfold labeledGradient
  rw [slice_comp_coverProj, Poincare.gradient_apply, Poincare.gradient_apply,
    fderiv_comp _ (hF _) (he _).differentiableAt, (he _).fderiv, ContinuousLinearMap.comp_apply,
    insertL_single, ← Poincare.gradient_apply, ← Poincare.gradient_apply]
  have h : coverProj (coverRep (Function.update X i (Y 0))) =
      coverProj (insertBase X i + insertL i (coverRep Y)) := by
    rw [Calculus.coverProj_coverRep, coverProj_insert, Calculus.coverProj_coverRep]
  rw [Calculus.gradient_comp_coverProj_eq f h]

/-! ### Blocks of the gradient -/

/-- `|v_i|²`: squared norm of block `i`. -/
def blk (v : Cover d N) (i : Fin N) : ℝ := ∑ k, v (i, k) ^ 2

theorem blk_nonneg (v : Cover d N) (i : Fin N) : 0 ≤ blk v i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_eq_sum_blk (v : Cover d N) : ‖v‖ ^ 2 = ∑ i, blk v i := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs, blk]

theorem norm_sq_labeledGradient_slice {f : Config d N → ℝ} (hf : IsSmoothTest f)
    (X : Config d N) (i : Fin N) (Y : Config d 1) :
    ‖labeledGradient (slice f X i) (isSmoothTest_slice hf X i) Y‖ ^ 2 =
      blk (labeledGradient f hf (Function.update X i (Y 0))) i := by
  rw [norm_sq_eq_sum_blk, Fin.sum_univ_one]
  unfold blk
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [labeledGradient_slice_apply]

theorem continuous_blk_gradient {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) :
    Continuous fun y => blk (gradient (f ∘ coverProj) y) i :=
  continuous_finsetSum _ fun k _ =>
    ((EuclideanSpace.proj (i, k) : Cover d N →L[ℝ] ℝ).continuous.comp
      (UpperLap.continuous_gradient_of_isSmoothTest hf)).pow 2

theorem bm_blk_labeledGradient {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) :
    BM (fun X => blk (labeledGradient f hf X) i) := by
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep _ (continuous_blk_gradient hf i)
  refine ⟨(continuous_blk_gradient hf i).measurable.comp Calculus.measurable_coverRep, C,
    fun X => ?_⟩
  have := hC X
  rwa [Real.norm_eq_abs] at this

/-! ### The one-site potential as a charge potential -/

/-- The point charges `(β/N) δ_{x_j}`, `j ≠ i`. -/
noncomputable def siteCharge (β : ℝ) (X : Config d N) (i : Fin N) : Measure (Torus d) :=
  ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N) • Measure.dirac (X j)

theorem sitePot_heatSmooth_eq (G : Torus d → ℝ) (ε : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β)
    (X : Config d N) (i : Fin N) :
    sitePot (heatSmooth G ε) β X i = chargePotential G ε (siteCharge β X i) := by
  funext z
  unfold sitePot chargePotential siteCharge
  rw [integral_finsetSum_measure fun j _ =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg hβ (Nat.cast_nonneg N)), smul_eq_mul]

theorem siteCharge_univ_le {β B : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) (X : Config d N) (i : Fin N) :
    siteCharge β X i Set.univ ≤ ENNReal.ofReal B := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have h1 : siteCharge β X i Set.univ = ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N) := by
    unfold siteCharge
    rw [Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hreal : ((N - 1 : ℕ) : ℝ) * (β / N) ≤ B :=
    calc ((N - 1 : ℕ) : ℝ) * (β / N) ≤ N * (β / N) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1)
            (div_nonneg hβ hN.le)
      _ = β := by field_simp
      _ ≤ B := hβB
  rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

end UniformLSI.Lib.GlobalPI
