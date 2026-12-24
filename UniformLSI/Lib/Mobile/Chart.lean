module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Defs
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Frozen.Kernel

/-!
# Chart transfer between `ℝ^d` and the torus

`liftE` reads a Euclidean point through the covering map; `torusRep` is a representative in
`[-1/2, 1/2)^d`, so that the torus distance is the Euclidean norm of the representative.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

def liftE (d : ℕ) (y : Eucl d) : Torus d := liftTorus (fun j => y j)

theorem liftE_add {d : ℕ} (y z : Eucl d) : liftE d (y + z) = liftE d y + liftE d z := by
  funext j
  simp [liftE, liftTorus]

theorem liftE_sub {d : ℕ} (y z : Eucl d) : liftE d (y - z) = liftE d y - liftE d z := by
  funext j
  simp [liftE, liftTorus]

theorem norm_coe_circle {t : ℝ} (ht : |t| ≤ 1 / 2) : ‖(t : UnitAddCircle)‖ = |t| := by
  rw [AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)]
  simpa using ht

theorem torusDist_eq_norm_of {d : ℕ} {x : Torus d} {y : Eucl d} (h : ∀ j, ‖x j‖ = |y j|) :
    torusDist x = ‖y‖ := by
  rw [torusDist, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j, Real.norm_eq_abs]

theorem torusDist_liftE {d : ℕ} {y : Eucl d} (hy : ‖y‖ ≤ 1 / 2) :
    torusDist (liftE d y) = ‖y‖ := by
  refine torusDist_eq_norm_of fun j => ?_
  have hj : |y j| ≤ 1 / 2 := by
    have := PiLp.norm_apply_le y j
    rw [Real.norm_eq_abs] at this
    linarith
  exact norm_coe_circle hj

/-- Representative of a torus point in `[-1/2, 1/2)^d`. -/
def torusRep (d : ℕ) (x : Torus d) : Eucl d :=
  WithLp.toLp 2 fun j => ((AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j) :
    Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1)) : ℝ)

theorem torusRep_spec (d : ℕ) (x : Torus d) :
    liftE d (torusRep d x) = x ∧ ‖torusRep d x‖ = torusDist x := by
  have hc : ∀ j, (((AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j) :
      Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1)) : ℝ) : UnitAddCircle) = x j :=
    fun j => AddCircle.coe_equivIco
  have hb : ∀ j, |((AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j) :
      Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1)) : ℝ)| ≤ 1 / 2 := fun j => by
    have h := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j)).2
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  constructor
  · funext j
    exact hc j
  · refine (torusDist_eq_norm_of (x := x) (y := torusRep d x) fun j => ?_).symm
    calc ‖x j‖ = ‖((((AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j) :
          Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1)) : ℝ)) : UnitAddCircle)‖ := by rw [hc j]
      _ = |((AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j) :
          Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1)) : ℝ)| := norm_coe_circle (hb j)
      _ = |(torusRep d x) j| := rfl

end

end UniformLSI.Lib.Mobile
