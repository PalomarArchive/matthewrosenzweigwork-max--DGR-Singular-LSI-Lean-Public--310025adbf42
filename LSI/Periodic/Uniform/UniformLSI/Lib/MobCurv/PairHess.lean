module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.MobCurv.Fourier
public import UniformLSI.Lib.MobCurv.WHeat

/-!
# The Hessian of the pair energy on the cover
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem hess_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {ι : Type*}
    (s : Finset ι) (L : ι → E →L[ℝ] Eucl d) (g : Eucl d → ℝ) (hg1 : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (fderiv ℝ g)) (lam : ℝ) (y v w : E) :
    fderiv ℝ (fun y' => fderiv ℝ (fun y'' => lam * ∑ p ∈ s, g (L p y'')) y' w) y v =
      lam * ∑ p ∈ s, fderiv ℝ (fderiv ℝ g) (L p y) (L p v) (L p w) := by
  have h1 : ∀ y', HasFDerivAt (fun y'' => lam * ∑ p ∈ s, g (L p y''))
      (lam • ∑ p ∈ s, (fderiv ℝ g (L p y')).comp (L p)) y' := by
    intro y'
    have hp : ∀ p ∈ s, HasFDerivAt (fun y'' => g (L p y'')) ((fderiv ℝ g (L p y')).comp (L p)) y' :=
      fun p _ => ((hg1 (L p y')).hasFDerivAt).comp y' (L p).hasFDerivAt
    exact (HasFDerivAt.fun_sum hp).const_mul lam |>.congr_fderiv (by ext; simp)
  have h2 : (fun y' => fderiv ℝ (fun y'' => lam * ∑ p ∈ s, g (L p y'')) y' w) =
      fun y' => lam * ∑ p ∈ s, fderiv ℝ g (L p y') (L p w) := by
    funext y'
    rw [(h1 y').fderiv]
    simp
  rw [h2]
  have h3 : ∀ p ∈ s, HasFDerivAt (fun y' => fderiv ℝ g (L p y') (L p w))
      ((fderiv ℝ (fderiv ℝ g) (L p y)).comp (L p) |>.flip (L p w)) y := by
    intro p _
    have hc : HasFDerivAt (fun y' => fderiv ℝ g (L p y'))
        ((fderiv ℝ (fderiv ℝ g) (L p y)).comp (L p)) y :=
      ((hg2 (L p y)).hasFDerivAt).comp y (L p).hasFDerivAt
    have := hc.clm_apply (hasFDerivAt_const (L p w) y)
    simpa using this
  have h4 := ((HasFDerivAt.fun_sum h3).const_mul lam)
  rw [h4.fderiv]
  simp

/-- the coordinate-block projection `y ↦ y_i` -/
def posL (d m : ℕ) (i : Fin m) : Cover d m →L[ℝ] Eucl d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => posE y i
      map_add' := fun y y' => by ext; simp [posE]
      map_smul' := fun c y => by ext; simp [posE] }

theorem posL_apply {d m : ℕ} (i : Fin m) (y : Cover d m) : posL d m i y = posE y i := rfl

theorem posL_single {d m : ℕ} (i k : Fin m) (r : Fin d) :
    posL d m i (EuclideanSpace.single (k, r) (1 : ℝ)) =
      if i = k then (EuclideanSpace.single r (1 : ℝ) : Eucl d) else 0 := by
  ext q
  by_cases h : i = k
  · subst h
    simp [posL_apply, posE]
  · simp [posL_apply, posE, h]

/-- the difference `y ↦ y_i - y_j` -/
def Lp (d m : ℕ) (p : Fin m × Fin m) : Cover d m →L[ℝ] Eucl d := posL d m p.1 - posL d m p.2

def pairs (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2

/-- the pair interaction on the cover -/
def Gc (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0) (z : Eucl d) : ℝ :=
  coreG d hd a ha w ε (liftE d z)

theorem Gc_eq (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0) :
    Gc d hd a ha w ε = fun z => gt d hd a ha ε z + heatSmooth w ε (liftE d z) := rfl

theorem Gc_diff1 (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) :
    Differentiable ℝ (Gc d hd a ha w ε) := by
  rw [Gc_eq]
  exact (gt_differentiable d hd a ha ε hε).add fun z => (wt_diff hw ε hε z).1

theorem fderiv_Gc (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) :
    fderiv ℝ (Gc d hd a ha w ε) = fun z => fderiv ℝ (gt d hd a ha ε) z +
      fderiv ℝ (fun z => heatSmooth w ε (liftE d z)) z := by
  funext z
  rw [Gc_eq]
  exact fderiv_add (gt_differentiable d hd a ha ε hε z) (wt_diff hw ε hε z).1

theorem Gc_diff2 (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) :
    Differentiable ℝ (fderiv ℝ (Gc d hd a ha w ε)) := by
  rw [fderiv_Gc d hd a ha hw ε hε]
  exact (gt_differentiable2 d hd a ha ε hε).add fun z => (wt_diff hw ε hε z).2

theorem mcEnergy_comp (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0)
    (m : ℕ) (lam : ℝ) :
    mcEnergy d hd a ha w ε m lam ∘ coverProj =
      fun y : Cover d m => lam * ∑ p ∈ pairs m, Gc d hd a ha w ε (Lp d m p y) := by
  funext y
  simp only [Function.comp, mcEnergy, pairEnergy, pairs]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ite_true]
    simp [Gc, Lp, posL_apply, liftE_sub, liftE_posE]
  · simp [h]

theorem hessEntry_mcEnergy (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (m : ℕ) (lam : ℝ) (X : Config d m)
    (c c' : Fin m × Fin d) :
    hessEntry (mcEnergy d hd a ha w ε m lam) X c c' =
      lam * ∑ p ∈ pairs m, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (Lp d m p (coverRep X))
        (Lp d m p (EuclideanSpace.single c 1)) (Lp d m p (EuclideanSpace.single c' 1)) := by
  unfold hessEntry
  rw [mcEnergy_comp]
  exact hess_sum (pairs m) (Lp d m) (Gc d hd a ha w ε) (Gc_diff1 d hd a ha hw ε hε)
    (Gc_diff2 d hd a ha hw ε hε) lam (coverRep X) (EuclideanSpace.single c 1)
    (EuclideanSpace.single c' 1)

/-- coefficient of `e_k` in `y_i - y_j` -/
def alp {m : ℕ} (p : Fin m × Fin m) (k : Fin m) : ℝ :=
  (if p.1 = k then 1 else 0) - (if p.2 = k then 1 else 0)

theorem Lp_single {d m : ℕ} (p : Fin m × Fin m) (k : Fin m) (r : Fin d) :
    Lp d m p (EuclideanSpace.single (k, r) (1 : ℝ)) =
      alp p k • (EuclideanSpace.single r (1 : ℝ) : Eucl d) := by
  unfold Lp alp
  rw [sub_apply, posL_single, posL_single]
  by_cases h1 : p.1 = k <;> by_cases h2 : p.2 = k <;> simp [h1, h2]

theorem sum_alp {m : ℕ} (p : Fin m × Fin m) (f : Fin m → Fin m → ℝ) :
    ∑ k, ∑ k', alp p k * alp p k' * f k k' =
      f p.1 p.1 - f p.1 p.2 - f p.2 p.1 + f p.2 p.2 := by
  simp only [alp, sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] (s : Finset γ) (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c ∈ s, f a b c = ∑ c ∈ s, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c ∈ s, f a b c = ∑ a, ∑ c ∈ s, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ s, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem hess_contraction (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (m : ℕ) (lam : ℝ) (X : Config d m)
    (B : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    ∑ c, ∑ c', B c c' * hessEntry (mcEnergy d hd a ha w ε m lam) X c c' =
      lam * ∑ p ∈ pairs m, ∑ r, ∑ s,
        fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (Lp d m p (coverRep X))
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) *
        (B (p.1, r) (p.1, s) - B (p.1, r) (p.2, s) - B (p.2, r) (p.1, s) + B (p.2, r) (p.2, s)) := by
  set D2 := fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) with hD2
  have e1 : ∀ c c' : Fin m × Fin d, B c c' * hessEntry (mcEnergy d hd a ha w ε m lam) X c c' =
      ∑ p ∈ pairs m, lam * (B c c' * D2 (Lp d m p (coverRep X))
        (Lp d m p (EuclideanSpace.single c 1)) (Lp d m p (EuclideanSpace.single c' 1))) := by
    intro c c'
    rw [hessEntry_mcEnergy d hd a ha hw ε hε m lam X, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp_rw [e1]
  rw [sum_comm3]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Lp_single, map_smul, smul_apply, smul_eq_mul]
  have hre : ∀ (F : Fin m → Fin d → Fin m → Fin d → ℝ),
      ∑ k, ∑ r, ∑ k', ∑ s, F k r k' s = ∑ r, ∑ s, ∑ k, ∑ k', F k r k' s := by
    intro F
    calc ∑ k, ∑ r, ∑ k', ∑ s, F k r k' s = ∑ r, ∑ k, ∑ k', ∑ s, F k r k' s := Finset.sum_comm
      _ = ∑ r, ∑ k, ∑ s, ∑ k', F k r k' s :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ k, ∑ k', F k r k' s :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
  rw [hre]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have := sum_alp p (fun k k' => B (k, r) (k', s))
  calc _ = ∑ k, ∑ k', alp p k * alp p k' * B (k, r) (k', s) *
        (D2 ((Lp d m p) (coverRep X))) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
    _ = (∑ k, ∑ k', alp p k * alp p k' * B (k, r) (k', s)) *
        (D2 ((Lp d m p) (coverRep X))) (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = _ := by rw [this]; ring

end

end UniformLSI.Lib.MobCurv
