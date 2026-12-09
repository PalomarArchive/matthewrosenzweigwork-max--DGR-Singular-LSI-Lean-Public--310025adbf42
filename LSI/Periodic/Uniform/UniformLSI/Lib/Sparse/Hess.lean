module

public import Mathlib
public import UniformLSI.Lib.Sparse.Fiber
public import UniformLSI.Lib.Mobile.Blocks
public import UniformLSI.Lib.SelSeeds.KLap
public import UniformLSI.Lib.Mobile.HeatSmoothC2

/-!
# Hessians of chart compositions on `Config d m`

For `F ∘ coverProj = g ∘ (a₀ + ∑ₖ σₖ yₖ)` with `g` a `C²` function on `ℝ^d`, the cover Hessian
entries of `F` are `σₖ σₖ' D²g(·)(e_p, e_{p'})`.  We record the contraction of such Hessians with
a matrix, and the pointwise Laplacian bound of a smooth kernel with a weak upper Laplacian bound.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState

noncomputable section

variable {d m : ℕ}

/-- `posE` as a continuous linear map. -/
def posL (k : Fin m) : Cover d m →L[ℝ] Eucl d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => posE y k
      map_add' := fun y y' => by ext p; simp [posE]
      map_smul' := fun a y => by ext p; simp [posE] }

theorem posL_apply (k : Fin m) (y : Cover d m) : posL k y = posE y k := rfl

theorem posE_single (k k' : Fin m) (p : Fin d) :
    posE (EuclideanSpace.single (k, p) (1 : ℝ) : Cover d m) k' =
      if k' = k then EuclideanSpace.single p 1 else 0 := by
  ext p'
  by_cases h : k' = k
  · subst h
    simp [posE, Prod.ext_iff, eq_comm]
  · simp [posE, h]

/-- The linear map `y ↦ ∑ₖ σₖ yₖ`. -/
def combL (σ : Fin m → ℝ) : Cover d m →L[ℝ] Eucl d := ∑ k, σ k • posL k

theorem combL_apply (σ : Fin m → ℝ) (y : Cover d m) :
    combL σ y = ∑ k, σ k • posE y k := by
  simp [combL, posL_apply]

theorem combL_single (σ : Fin m → ℝ) (k : Fin m) (p : Fin d) :
    combL σ (EuclideanSpace.single (k, p) (1 : ℝ) : Cover d m) =
      σ k • EuclideanSpace.single p 1 := by
  rw [combL_apply]
  simp only [posE_single, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Hessian entries of a chart composition. -/
theorem hessEntry_of_comp {F : Config d m → ℝ} {g : Eucl d → ℝ} (hg : ContDiff ℝ 2 g)
    (a0 : Eucl d) (σ : Fin m → ℝ) (hF : F ∘ coverProj = fun y => g (a0 + combL σ y))
    (u : Config d m) (k k' : Fin m) (p p' : Fin d) :
    hessEntry F u (k, p) (k', p') =
      σ k * σ k' * fderiv ℝ (fderiv ℝ g) (a0 + combL σ (coverRep u))
        (EuclideanSpace.single p 1) (EuclideanSpace.single p' 1) := by
  set A : Cover d m → Eucl d := fun y => a0 + combL σ y with hAdef
  have hA : ∀ y, HasFDerivAt A (combL σ) y := fun y =>
    (combL σ).hasFDerivAt.const_add a0
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : ∀ y, fderiv ℝ (F ∘ coverProj) y = (fderiv ℝ g (A y)).comp (combL σ) := fun y => by
    rw [hF]
    exact ((hgd (A y)).hasFDerivAt.comp y (hA y)).fderiv
  unfold hessEntry
  simp only [h1, ContinuousLinearMap.comp_apply]
  have h2 : HasFDerivAt (fun y => fderiv ℝ g (A y))
      ((fderiv ℝ (fderiv ℝ g) (A (coverRep u))).comp (combL σ)) (coverRep u) :=
    (hg1 _).hasFDerivAt.comp _ (hA _)
  have h3 := h2.clm_apply (hasFDerivAt_const (combL σ (EuclideanSpace.single (k', p') 1))
    (coverRep u))
  rw [h3.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  rw [combL_single, combL_single]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The cover Laplacian of a function on `Config d 1` of the form `g ∘ (first block)`. -/
theorem laplacian_one_of_comp {F : Config d 1 → ℝ} {g : Eucl d → ℝ} (hg : ContDiff ℝ 2 g)
    (hF : F ∘ coverProj = fun y => g (posE y 0)) (y : Cover d 1) :
    Laplacian.laplacian (F ∘ coverProj) y =
      ∑ p, fderiv ℝ (fderiv ℝ g) (posE y 0) (EuclideanSpace.single p 1)
        (EuclideanSpace.single p 1) := by
  have hF' : F ∘ coverProj = fun y => g (0 + combL (fun _ => (1 : ℝ)) y) := by
    rw [hF]; funext y; simp [combL_apply]
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [laplacian_eq_sum_fderiv, Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  -- second derivative of `g ∘ posL 0`
  have hA : ∀ y, HasFDerivAt (fun y : Cover d 1 => posE y 0) (posL 0) y := fun y =>
    (posL (d := d) (0 : Fin 1)).hasFDerivAt
  have h1 : fderiv ℝ (F ∘ coverProj) = fun y => (fderiv ℝ g (posE y 0)).comp (posL 0) := by
    funext y
    rw [hF]
    exact ((hgd _).hasFDerivAt.comp y (hA y)).fderiv
  rw [h1]
  have h2 : HasFDerivAt (fun y : Cover d 1 => (fderiv ℝ g (posE y 0)).comp (posL 0))
      (((ContinuousLinearMap.compL ℝ (Cover d 1) (Eucl d) ℝ).flip (posL 0)).comp
        ((fderiv ℝ (fderiv ℝ g) (posE y 0)).comp (posL 0))) y := by
    have := ((hg1 _).hasFDerivAt.comp y (hA y))
    exact ((ContinuousLinearMap.compL ℝ (Cover d 1) (Eucl d) ℝ).flip (posL 0)).hasFDerivAt.comp y
      this
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  have hs : posL (d := d) (0 : Fin 1) (EuclideanSpace.single ((0 : Fin 1), p) 1) =
      EuclideanSpace.single p 1 := by
    rw [posL_apply, posE_single]; simp
  rw [hs]

/-- The Euclidean Laplacian `∑ₚ D²g(w)(eₚ, eₚ)`. -/
def lapE (g : Eucl d → ℝ) (w : Eucl d) : ℝ :=
  ∑ p, fderiv ℝ (fderiv ℝ g) w (EuclideanSpace.single p 1) (EuclideanSpace.single p 1)

/-- The contraction `∑ₚ,q E_pq D²g(w)(eₚ, e_q)`. -/
def contr (E : Matrix (Fin d) (Fin d) ℝ) (g : Eucl d → ℝ) (w : Eucl d) : ℝ :=
  ∑ p, ∑ q, E p q * fderiv ℝ (fderiv ℝ g) w (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)

/-- The chart lift `x ↦ G(liftE x)` of a torus function. -/
def chartFn (G : Torus d → ℝ) : Eucl d → ℝ := fun w => G (liftE d w)

/-- The embedding `ℝ^d → Cover d 1`. -/
def embOne (w : Eucl d) : Cover d 1 := WithLp.toLp 2 fun kp : Fin 1 × Fin d => w kp.2

theorem posE_embOne (w : Eucl d) : posE (embOne w) 0 = w := by
  ext p; rfl

theorem coverProj_embOne (w : Eucl d) : coverProj (embOne w) 0 = liftE d w := rfl

theorem comp_coverProj_one (G : Torus d → ℝ) :
    (fun Y : Config d 1 => G (Y 0)) ∘ coverProj = fun y => chartFn G (posE y 0) := rfl

theorem contDiff_chartFn {G : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => G (Y 0)) :
    ContDiff ℝ ∞ (chartFn G) := by
  have h : chartFn G = ((fun Y : Config d 1 => G (Y 0)) ∘ coverProj) ∘ embOne := by
    funext w; rfl
  rw [h]
  refine hG.comp ?_
  exact PiLp.contDiff_toLp.comp (contDiff_pi.2 fun kp =>
    (EuclideanSpace.proj kp.2 : Eucl d →L[ℝ] ℝ).contDiff)

/-- **Pointwise Laplacian bound** in the chart. -/
theorem lapE_le_of_lapBound {G : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => G (Y 0))
    {ε : ℝ≥0} {K a : ℝ} (ha : 0 ≤ a) (hL : Seeds.LapBound G ε K a) (w : Eucl d) :
    lapE (chartFn G) w ≤ K := by
  have h2 : ContDiff ℝ 2 (chartFn G) := (contDiff_chartFn hG).of_le (by simp)
  have h := SelSeeds.covLap_le_of_lapBound hG ha hL (coverProj (embOne w))
  rw [SelSeeds.covLap_coverProj, laplacian_one_of_comp h2 (comp_coverProj_one G),
    posE_embOne] at h
  exact h

/-! ### Additivity of cover derivatives -/

theorem gradEntry_add {f g : Config d m → ℝ} (hf : IsSmoothTest f) (hg : IsSmoothTest g)
    (X : Config d m) (c : Fin m × Fin d) :
    gradEntry (fun X => f X + g X) X c = gradEntry f X c + gradEntry g X c := by
  unfold gradEntry
  have hfd : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X) := (hf.differentiable (by simp)) _
  have hgd : DifferentiableAt ℝ (g ∘ coverProj) (coverRep X) := (hg.differentiable (by simp)) _
  have : ((fun X => f X + g X) ∘ coverProj) = fun y => (f ∘ coverProj) y + (g ∘ coverProj) y :=
    rfl
  have h : HasFDerivAt (fun y => (f ∘ coverProj) y + (g ∘ coverProj) y)
      (fderiv ℝ (f ∘ coverProj) (coverRep X) + fderiv ℝ (g ∘ coverProj) (coverRep X))
      (coverRep X) := hfd.hasFDerivAt.add hgd.hasFDerivAt
  rw [this, h.fderiv]
  rfl

theorem gradEntry_const_mul (r : ℝ) {f : Config d m → ℝ} (hf : IsSmoothTest f) (X : Config d m)
    (c : Fin m × Fin d) :
    gradEntry (fun X => r * f X) X c = r * gradEntry f X c := by
  unfold gradEntry
  have hfd : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X) := (hf.differentiable (by simp)) _
  have : ((fun X => r * f X) ∘ coverProj) = fun y => r * (f ∘ coverProj) y := rfl
  rw [this, (hfd.hasFDerivAt.const_mul r).fderiv]
  rfl

theorem isSmoothTest_sum {ι : Type*} (s : Finset ι) {f : ι → Config d m → ℝ}
    (hf : ∀ k ∈ s, IsSmoothTest (f k)) : IsSmoothTest fun X => ∑ k ∈ s, f k X := by
  unfold IsSmoothTest
  have : ((fun X => ∑ k ∈ s, f k X) ∘ coverProj) = fun y => ∑ k ∈ s, (f k ∘ coverProj) y := rfl
  rw [this]
  exact ContDiff.sum fun k hk => hf k hk

theorem gradEntry_sum {ι : Type*} (s : Finset ι) {f : ι → Config d m → ℝ}
    (hf : ∀ k ∈ s, IsSmoothTest (f k)) (X : Config d m) (c : Fin m × Fin d) :
    gradEntry (fun X => ∑ k ∈ s, f k X) X c = ∑ k ∈ s, gradEntry (f k) X c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradEntry, Function.comp_def]
  | insert a s ha ih =>
    have hs : ∀ k ∈ s, IsSmoothTest (f k) := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    rw [gradEntry_add (hf a (Finset.mem_insert_self a s)) (isSmoothTest_sum s hs), ih hs]

theorem hessEntry_add {f g : Config d m → ℝ} (hf : IsSmoothTest f) (hg : IsSmoothTest g)
    (X : Config d m) (c c' : Fin m × Fin d) :
    hessEntry (fun X => f X + g X) X c c' = hessEntry f X c c' + hessEntry g X c c' := by
  rw [hessEntry_eq, hessEntry_eq, hessEntry_eq]
  simp_rw [gradEntry_add hf hg]
  exact gradEntry_add (isSmoothTest_gradEntry hf c') (isSmoothTest_gradEntry hg c') X c

theorem hessEntry_const_mul (r : ℝ) {f : Config d m → ℝ} (hf : IsSmoothTest f) (X : Config d m)
    (c c' : Fin m × Fin d) :
    hessEntry (fun X => r * f X) X c c' = r * hessEntry f X c c' := by
  rw [hessEntry_eq, hessEntry_eq]
  simp_rw [gradEntry_const_mul r hf]
  exact gradEntry_const_mul r (isSmoothTest_gradEntry hf c') X c

theorem hessEntry_sum {ι : Type*} (s : Finset ι) {f : ι → Config d m → ℝ}
    (hf : ∀ k ∈ s, IsSmoothTest (f k)) (X : Config d m) (c c' : Fin m × Fin d) :
    hessEntry (fun X => ∑ k ∈ s, f k X) X c c' = ∑ k ∈ s, hessEntry (f k) X c c' := by
  rw [hessEntry_eq]
  simp_rw [gradEntry_sum s hf]
  rw [gradEntry_sum s (fun k hk => isSmoothTest_gradEntry (hf k hk) c')]
  exact Finset.sum_congr rfl fun k _ => (hessEntry_eq _ _ _ _).symm

/-! ### Torus compositions -/

theorem liftE_zsmul (n : ℤ) (v : Eucl d) : liftE d ((n : ℝ) • v) = n • liftE d v := by
  funext j
  simp only [liftE, PosSplit.liftTorus, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]
  rw [← zsmul_eq_mul]
  rfl

theorem liftE_zero' : liftE d 0 = 0 := by
  funext j
  simp [liftE, PosSplit.liftTorus]

theorem liftE_sum {ι : Type*} (s : Finset ι) (v : ι → Eucl d) :
    liftE d (∑ k ∈ s, v k) = ∑ k ∈ s, liftE d (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftE_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftE_add, ih]

/-- The chart Hessian, read at the minimal representative. -/
def hessT (G : Torus d → ℝ) (t : Torus d) (p p' : Fin d) : ℝ :=
  fderiv ℝ (fderiv ℝ (chartFn G)) (torusRep d t) (EuclideanSpace.single p 1)
    (EuclideanSpace.single p' 1)

theorem chartFn_periodic (G : Torus d → ℝ) {n : Eucl d} (hn : liftE d n = 0) (w : Eucl d) :
    chartFn G (w + n) = chartFn G w := by
  simp [chartFn, liftE_add, hn]

theorem fderiv2_chartFn_lift (G : Torus d → ℝ) {w : Eucl d} {t : Torus d} (hw : liftE d w = t) :
    fderiv ℝ (fderiv ℝ (chartFn G)) w = fderiv ℝ (fderiv ℝ (chartFn G)) (torusRep d t) := by
  have hn : liftE d (w - torusRep d t) = 0 := by
    rw [liftE_sub, hw, (torusRep_spec d t).1, sub_self]
  have h1 : ∀ x, fderiv ℝ (chartFn G) (x + (w - torusRep d t)) = fderiv ℝ (chartFn G) x :=
    fun x => fderiv_periodic (fun y => chartFn_periodic G hn y) x
  have h2 := fderiv_periodic (F := fderiv ℝ (chartFn G)) h1 (torusRep d t)
  rw [show torusRep d t + (w - torusRep d t) = w by abel] at h2
  exact h2

/-- `u ↦ G(x + ∑ₖ σₖ uₖ)`. -/
def termT (G : Torus d → ℝ) (x : Torus d) (σ : Fin m → ℤ) (u : Config d m) : ℝ :=
  G (x + ∑ k, σ k • u k)

theorem liftE_posE' (y : Cover d m) (k : Fin m) : liftE d (posE y k) = coverProj y k := rfl

theorem liftE_comb (x : Torus d) (σ : Fin m → ℤ) (y : Cover d m) :
    liftE d (torusRep d x + combL (fun k => (σ k : ℝ)) y) = x + ∑ k, σ k • coverProj y k := by
  rw [combL_apply, liftE_add, (torusRep_spec d x).1, liftE_sum]
  simp_rw [liftE_zsmul, liftE_posE']

theorem termT_comp (G : Torus d → ℝ) (x : Torus d) (σ : Fin m → ℤ) :
    termT G x σ ∘ coverProj =
      fun y => chartFn G (torusRep d x + combL (fun k => (σ k : ℝ)) y) := by
  funext y
  simp only [Function.comp, chartFn, liftE_comb]
  rfl

theorem isSmoothTest_termT {G : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => G (Y 0))
    (x : Torus d) (σ : Fin m → ℤ) : IsSmoothTest (termT G x σ) := by
  unfold IsSmoothTest
  rw [termT_comp]
  exact (contDiff_chartFn hG).comp (contDiff_const.add (combL _).contDiff)

theorem hessEntry_termT {G : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => G (Y 0))
    (x : Torus d) (σ : Fin m → ℤ) (u : Config d m) (k k' : Fin m) (p p' : Fin d) :
    hessEntry (termT G x σ) u (k, p) (k', p') =
      (σ k : ℝ) * σ k' * hessT G (x + ∑ l, σ l • u l) p p' := by
  rw [hessEntry_of_comp ((contDiff_chartFn hG).of_le (by simp)) _ _ (termT_comp G x σ)]
  unfold hessT
  rw [fderiv2_chartFn_lift G (liftE_comb x σ (coverRep u))]
  simp_rw [coverProj_coverRep]

end

end UniformLSI.Lib.Sparse
