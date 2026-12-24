module

public import RieszPoincare.Providers.SmoothCase.MBWeak.DiagonalCutoff2

@[expose] public section

set_option autoImplicit false

/-!
# Smooth fields, `∇g` and the `eq:weak` pair kernel on `𝕋^d`

Tools for `eq:weak#cylinder-ibp` (L757–L758: the symmetrized pair kernel is `O_v(1 + |x-y|^{-s})`)
and `eq:weak#localization` (L778–L779: the pair bound).

* `continuous_of_lift`: a function on `𝕋^d` whose periodic lift is continuous is continuous
  (local continuous sections of `torusProj` through `AddCircle.equivIco`).
* `fderiv_lift_eq`: derivatives of periodic lifts agree at points with the same projection.
* `gradG`: `gradG (torusProj z) = ∇G(z)`, continuity off `0`, measurability, oddness, and
  `|∇g(x)| ≤ C_g |x|^{-s-1}` (`ext:crs#periodic-riesz-local-expansion`, via the audited
  `TorusPair.kernel_D1_cell_bound`).
* `pairK`: symmetric, continuous off the diagonal, measurable, and
  `|pairK w x y| ≤ C_g M |x - y|^{-s}` whenever `‖D w̃‖ ≤ M` (mean value theorem).
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBWeak

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusKernel

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Local sections and continuity from the lift -/

/-- A local continuous section of `torusProj` around `x₀`. -/
noncomputable def locSec (x₀ x : UnitAddTorus (Fin d)) : E d :=
  WithLp.toLp 2 (fun j => (AddCircle.equivIco (1 : ℝ) (torusRep d x₀ j + 1 / 2) (x j) : ℝ))

theorem torusProj_locSec (x₀ x : UnitAddTorus (Fin d)) : torusProj d (locSec x₀ x) = x := by
  funext j
  simp only [torusProj, locSec]
  exact AddCircle.coe_equivIco

theorem coe_ne_coe_add_half (t : ℝ) :
    ((t : ℝ) : AddCircle (1 : ℝ)) ≠ ((t + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  have h2 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have := congrArg (fun z => z - ((t : ℝ) : AddCircle (1 : ℝ))) h
    simp only [sub_self, AddCircle.coe_add, add_sub_cancel_left] at this
    exact this.symm
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
  rw [zsmul_eq_mul, mul_one] at hn
  have h3 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; rw [hn]; norm_num
  have h4 : 2 * n = 1 := by exact_mod_cast h3
  omega

theorem continuousAt_locSec (x₀ : UnitAddTorus (Fin d)) : ContinuousAt (locSec x₀) x₀ := by
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun j => ?_)
  refine continuous_subtype_val.continuousAt.comp
    ((AddCircle.continuousAt_equivIco (1 : ℝ) (torusRep d x₀ j + 1 / 2) ?_).comp
      (continuous_apply j).continuousAt)
  have h1 : x₀ j = ((torusRep d x₀ j : ℝ) : AddCircle (1 : ℝ)) :=
    (congrFun (torusProj_torusRep d x₀) j).symm
  rw [h1]
  exact coe_ne_coe_add_half _

theorem continuousAt_of_lift {Y : Type*} [TopologicalSpace Y] {f : UnitAddTorus (Fin d) → Y}
    {F : (E d) → Y} (hfF : ∀ z, f (torusProj d z) = F z) (x₀ : UnitAddTorus (Fin d))
    (hF : ContinuousAt F (locSec x₀ x₀)) : ContinuousAt f x₀ := by
  have e : f = F ∘ locSec x₀ := funext fun x => by
    simp only [Function.comp]; rw [← hfF, torusProj_locSec]
  rw [e]
  exact hF.comp (continuousAt_locSec x₀)

theorem continuous_of_lift {Y : Type*} [TopologicalSpace Y] {f : UnitAddTorus (Fin d) → Y}
    {F : (E d) → Y} (hfF : ∀ z, f (torusProj d z) = F z) (hF : Continuous F) : Continuous f :=
  continuous_iff_continuousAt.2 fun x₀ => continuousAt_of_lift hfF x₀ hF.continuousAt

/-! ### Derivatives of periodic lifts -/

theorem fderiv_lift_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : UnitAddTorus (Fin d) → Y) {z w : E d} (h : torusProj d z = torusProj d w) :
    fderiv ℝ (fun y => f (torusProj d y)) z = fderiv ℝ (fun y => f (torusProj d y)) w := by
  obtain ⟨n, hn⟩ := exists_int_of_torusProj_eq h
  set p : E d := WithLp.toLp 2 (fun j => (n j : ℝ)) with hp
  have hz : z = w + p := by
    ext j; simp only [PiLp.add_apply, hp]; linarith [hn j]
  rw [hz, ← fderiv_comp_add_right]
  congr 1
  funext y
  rw [torusProj_add, hp, torusProj_intVec, add_zero]

theorem fderiv_lift_torusRep' {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : UnitAddTorus (Fin d) → Y) (z : E d) :
    fderiv ℝ (fun y => f (torusProj d y)) (torusRep d (torusProj d z)) =
      fderiv ℝ (fun y => f (torusProj d y)) z :=
  fderiv_lift_eq f (torusProj_torusRep d _)

/-- A continuous periodic lift is bounded. -/
theorem exists_norm_lift_le {Y : Type*} [NormedAddCommGroup Y] {F : (E d) → Y}
    (hF : Continuous F) (hper : ∀ z, F z = F (torusRep d (torusProj d z))) :
    ∃ M, 0 ≤ M ∧ ∀ z, ‖F z‖ ≤ M := by
  obtain ⟨C, hC⟩ := (unitBox_compact d).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  rw [hper z]
  exact (hC _ (torusRep_mem_unitBox d _)).trans (le_max_left _ _)

/-! ### Smooth fields -/

theorem smoothField_continuous {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Continuous v :=
  continuous_of_lift (F := fun z => v (torusProj d z)) (fun _ => rfl) hv.continuous

theorem smoothField_differentiable {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Differentiable ℝ (fun z => v (torusProj d z)) :=
  hv.differentiable (by simp)

theorem smoothField_continuous_fderiv {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Continuous (fderiv ℝ (fun z => v (torusProj d z))) :=
  ContDiff.continuous_fderiv hv (by simp)

theorem smoothField_exists_norm_le {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_lift_le (F := fun z => v (torusProj d z)) hv.continuous
    (fun z => by simp only [torusProj_torusRep])
  exact ⟨M, hM0, fun x => by have := hM (torusRep d x); rwa [torusProj_torusRep] at this⟩

theorem smoothField_exists_norm_fderiv_le {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ M, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ (fun z => v (torusProj d z)) z‖ ≤ M :=
  exists_norm_lift_le (smoothField_continuous_fderiv hv) fun z => (fderiv_lift_torusRep' v z).symm

/-- The `j`-th coordinate of the derivative. -/
theorem fderiv_coord {w : (E d) → E d} {z : E d} (hw : DifferentiableAt ℝ w z) (j : Fin d)
    (e : E d) : fderiv ℝ (fun y => w y j) z e = fderiv ℝ w z e j := by
  have h := ((EuclideanSpace.proj j : (E d) →L[ℝ] ℝ).hasFDerivAt.comp z hw.hasFDerivAt).fderiv
  have e1 : (fun y => w y j) = (EuclideanSpace.proj j : (E d) →L[ℝ] ℝ) ∘ w := rfl
  rw [e1, h]
  rfl

/-- `div v` read on the lift: `div v(x) = ∑_j (Dṽ(z) e_j)_j` at any lift `z` of `x`. -/
theorem torusDiv_proj {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) (z : E d) :
    torusDiv v (torusProj d z) =
      ∑ j, fderiv ℝ (fun y => v (torusProj d y)) z (EuclideanSpace.single j 1) j := by
  unfold torusDiv
  refine sum_congr rfl fun j _ => ?_
  have h := fderiv_lift_torusRep' (fun x => v x j) z
  simp only at h
  rw [h]
  exact fderiv_coord (smoothField_differentiable hv z) j _

theorem smoothField_continuous_torusDiv {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Continuous (torusDiv v) :=
  continuous_of_lift (torusDiv_proj hv) (continuous_finsetSum _ fun j _ =>
    (EuclideanSpace.proj j : (E d) →L[ℝ] ℝ).continuous.comp
      ((smoothField_continuous_fderiv hv).clm_apply continuous_const))

theorem abs_torusDiv_sub_le {v w : UnitAddTorus (Fin d) → E d} (hv : SmoothField v)
    (hw : SmoothField w) {ε : ℝ}
    (hε : ∀ z, ‖fderiv ℝ (fun z => v (torusProj d z)) z -
      fderiv ℝ (fun z => w (torusProj d z)) z‖ ≤ ε) (x : UnitAddTorus (Fin d)) :
    |torusDiv v x - torusDiv w x| ≤ d * ε := by
  rw [← torusProj_torusRep d x, torusDiv_proj hv, torusDiv_proj hw, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j : Fin d, |fderiv ℝ (fun y => v (torusProj d y)) (torusRep d x)
      (EuclideanSpace.single j 1) j - fderiv ℝ (fun y => w (torusProj d y)) (torusRep d x)
      (EuclideanSpace.single j 1) j| ≤ ε := fun j => by
    set A := fderiv ℝ (fun y => v (torusProj d y)) (torusRep d x) -
      fderiv ℝ (fun y => w (torusProj d y)) (torusRep d x)
    have e : fderiv ℝ (fun y => v (torusProj d y)) (torusRep d x)
        (EuclideanSpace.single j 1) j - fderiv ℝ (fun y => w (torusProj d y)) (torusRep d x)
        (EuclideanSpace.single j 1) j = A (EuclideanSpace.single j 1) j := by
      simp [A]
    rw [e, ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ j).trans ((A.le_opNorm _).trans ?_)
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hε _
  calc ∑ j, |_| ≤ ∑ _j : Fin d, ε := sum_le_sum fun j _ => this j
    _ = d * ε := by simp

/-- Mean value theorem on the torus: `|w(x) - w(y)| ≤ M |x - y|` when `‖Dw̃‖ ≤ M`. -/
theorem norm_sub_le_of_fderiv {w : UnitAddTorus (Fin d) → E d}
    (hw : Differentiable ℝ (fun z => w (torusProj d z))) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ (fun z => w (torusProj d z)) z‖ ≤ M) (x y : UnitAddTorus (Fin d)) :
    ‖w x - w y‖ ≤ M * torusDist x y := by
  have hx : w x = w (torusProj d (torusRep d y + shortLift d (x - y))) := by
    rw [torusProj_add, torusProj_torusRep, torusProj_shortLift]
    congr 1; abel
  have hy : w y = w (torusProj d (torusRep d y)) := by rw [torusProj_torusRep]
  rw [hx, hy, torusDist_eq]
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hw z) (fun z _ => hM z)
    (mem_univ (torusRep d y)) (mem_univ (torusRep d y + shortLift d (x - y)))
  simpa using this

/-! ### `∇g` -/

theorem gradG_proj (s a : ℝ) (z : E d) :
    gradG d s a (torusProj d z) = gradient (fun y => RieszKernel d s a 0 (torusProj d y)) z := by
  unfold gradG gradient
  rw [fderiv_lift_torusRep' (RieszKernel d s a 0) z]

theorem continuousAt_gradG {s a : ℝ} (hsd : s < (d : ℝ)) {x : UnitAddTorus (Fin d)}
    (hx : x ≠ 0) : ContinuousAt (gradG d s a) x := by
  refine continuousAt_of_lift (gradG_proj s a) x ?_
  have hz : torusProj d (locSec x x) ≠ 0 := by rw [torusProj_locSec]; exact hx
  have h1 := ((contDiffAt_kernelLift (a := a) hsd hz).fderiv_right (m := 0) (by simp)).continuousAt
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.continuousAt.comp h1

theorem measurable_gradG (s a : ℝ) : Measurable (gradG d s a) := by
  have h1 : Measurable (gradient (fun y : E d => RieszKernel d s a 0 (torusProj d y))) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  exact h1.comp (torusRep_measurable d)

theorem fderiv_even {G : (E d) → ℝ} (hG : ∀ y, G (-y) = G y) (p : E d) :
    fderiv ℝ G (-p) = -fderiv ℝ G p := by
  have e : G ∘ (ContinuousLinearEquiv.neg ℝ : (E d) ≃L[ℝ] E d) = G := funext fun y => by
    simp [hG]
  have h := (ContinuousLinearEquiv.neg ℝ : (E d) ≃L[ℝ] E d).comp_right_fderiv (f := G) (x := p)
  rw [e] at h
  rw [h]
  ext u
  simp

theorem gradG_neg (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (x : UnitAddTorus (Fin d)) : gradG d s a (-x) = -gradG d s a x := by
  have hev : ∀ y : E d, RieszKernel d s a 0 (torusProj d (-y)) =
      RieszKernel d s a 0 (torusProj d y) := fun y => by
    rw [torusProj_neg]; exact (rieszKernel_facts d hd s a hs hsd ha).2.2.1 _
  have e1 : -x = torusProj d (-torusRep d x) := by rw [torusProj_neg, torusProj_torusRep]
  rw [e1, gradG_proj, ← torusProj_torusRep d x, gradG_proj, torusProj_torusRep]
  unfold gradient
  rw [fderiv_even hev, map_neg]

theorem exists_gradG_bound (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) :
    ∃ Cg, 0 ≤ Cg ∧ ∀ x : UnitAddTorus (Fin d), x ≠ 0 →
      ‖gradG d s a x‖ ≤ Cg * torusDist x 0 ^ (-(s + 1)) := by
  obtain ⟨C, hC, h⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  refine ⟨C, hC, fun x hx => ?_⟩
  have e : gradG d s a x = gradient (fun y => RieszKernel d s a 0 (torusProj d y))
      (shortLift d x) := by
    rw [← gradG_proj, torusProj_shortLift]
  rw [e, norm_gradient_eq, torusDist_eq, sub_zero]
  exact h _ (shortLift_ne_zero hx) (abs_shortLift_le x)

/-! ### The pair kernel -/

theorem pairK_self (s a : ℝ) (v : UnitAddTorus (Fin d) → E d) (x : UnitAddTorus (Fin d)) :
    pairK s a v x x = 0 := by
  simp [pairK]

theorem pairK_comm (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (v : UnitAddTorus (Fin d) → E d) (x y : UnitAddTorus (Fin d)) :
    pairK s a v y x = pairK s a v x y := by
  unfold pairK
  rw [show y - x = -(x - y) by abel, gradG_neg hd hs hsd ha, inner_neg_right, ← inner_neg_left,
    neg_sub]

theorem continuousOn_pairK {s a : ℝ} (hsd : s < (d : ℝ)) {v : UnitAddTorus (Fin d) → E d}
    (hv : Continuous v) :
    ContinuousOn (Function.uncurry (pairK s a v)) {p | p.1 ≠ p.2} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      v q.1 - v q.2) p := ((hv.comp continuous_fst).sub (hv.comp continuous_snd)).continuousAt
  have h2 : ContinuousAt (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      gradG d s a (q.1 - q.2)) p :=
    ContinuousAt.comp (g := gradG d s a)
      (f := fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => q.1 - q.2)
      (continuousAt_gradG hsd (sub_ne_zero.2 hp)) (continuous_fst.sub continuous_snd).continuousAt
  exact h1.inner h2

theorem measurable_pairK (s a : ℝ) {v : UnitAddTorus (Fin d) → E d} (hv : Continuous v) :
    Measurable (Function.uncurry (pairK s a v)) := by
  have h1 : Measurable (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => v q.1 - v q.2) :=
    ((hv.comp continuous_fst).sub (hv.comp continuous_snd)).measurable
  have h2 : Measurable (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      gradG d s a (q.1 - q.2)) :=
    (measurable_gradG s a).comp (continuous_fst.sub continuous_snd).measurable
  exact h1.inner h2

/-- **The pair bound**: `|pairK w x y| ≤ C_g M |x - y|^{-s}` when `‖D w̃‖ ≤ M`. -/
theorem abs_pairK_le {s a Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (hCg : ∀ x : UnitAddTorus (Fin d), x ≠ 0 → ‖gradG d s a x‖ ≤ Cg * torusDist x 0 ^ (-(s + 1)))
    {w : UnitAddTorus (Fin d) → E d} (hw : Differentiable ℝ (fun z => w (torusProj d z)))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, ‖fderiv ℝ (fun z => w (torusProj d z)) z‖ ≤ M)
    (x y : UnitAddTorus (Fin d)) :
    |pairK s a w x y| ≤ Cg * M * torusDist x y ^ (-s) := by
  by_cases hxy : x = y
  · subst hxy
    rw [pairK_self, abs_zero]
    exact mul_nonneg (mul_nonneg hCg0 hM0) (Real.rpow_nonneg (torusDist_nonneg _ _) _)
  · have hρ := torusDist_pos hxy
    have h1 := norm_sub_le_of_fderiv hw hM x y
    have h2 := hCg (x - y) (sub_ne_zero.2 hxy)
    rw [torusDist_sub_zero] at h2
    unfold pairK
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖w x - w y‖ * ‖gradG d s a (x - y)‖
        ≤ (M * torusDist x y) * (Cg * torusDist x y ^ (-(s + 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = Cg * M * (torusDist x y ^ (-(s + 1)) * torusDist x y) := by ring
      _ = Cg * M * torusDist x y ^ (-s) := by
          rw [← Real.rpow_add_one hρ.ne']; congr 2; ring

/-- `eq:weak#cylinder-ibp`, kernel size: `|pairK v x y| ≤ C_v (1 + |x - y|^{-s})`. -/
theorem exists_pairK_bound (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ Cv : ℝ, ∀ x y, |pairK s a v x y| ≤ Cv * (1 + torusDist x y ^ (-s)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gradG_bound hd (by linarith : 0 < s) hsd ha
  obtain ⟨M, hM0, hM⟩ := smoothField_exists_norm_fderiv_le hv
  refine ⟨Cg * M, fun x y => (abs_pairK_le hCg0 hCg (smoothField_differentiable hv) hM0 hM x y).trans ?_⟩
  have := Real.rpow_nonneg (torusDist_nonneg x y) (-s)
  nlinarith [mul_nonneg hCg0 hM0]

end RieszPoincare.Providers.SmoothCase.MBWeak
