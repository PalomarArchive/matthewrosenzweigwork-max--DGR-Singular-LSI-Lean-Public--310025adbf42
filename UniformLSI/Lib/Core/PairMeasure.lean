module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Lib.Port.Collision

/-!
# Law of a pair difference under `m^{⊗N}`

For `i ≠ j`, the map `X ↦ X i - X j` pushes `m^{⊗N}` forward to `m`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Core

open UniformLSI

variable {d N : ℕ}

instance instIsAddRightInvariantTorusHaar : (torusHaar d).IsAddRightInvariant := by
  unfold torusHaar; infer_instance

/-- `(u, v) ↦ u - v` pushes `m ⊗ m` to `m`. -/
theorem measurePreserving_torus_sub :
    MeasurePreserving (fun z : Torus d × Torus d => z.1 - z.2)
      ((torusHaar d).prod (torusHaar d)) (torusHaar d) :=
  (measurePreserving_fst (μ := torusHaar d) (ν := torusHaar d)).comp
    (measurePreserving_sub_prod (torusHaar d) (torusHaar d))

/-- **The pair difference is `m`-distributed.** -/
theorem measurePreserving_pairSub {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun X : Config d N => X i - X j) (configHaar d N) (torusHaar d) := by
  have hji : ¬ j = i := fun h => hij h.symm
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => torusHaar d)
    (fun k => k = i)
  let : Fintype {k // k = i} := Subtype.fintype (fun k => k = i)
  have h1 : MeasurePreserving (fun a : {k // k = i} → Torus d => a ⟨i, rfl⟩)
      (Measure.pi fun _ : {k // k = i} => torusHaar d) (torusHaar d) :=
    measurePreserving_eval (fun _ : {k // k = i} => torusHaar d) ⟨i, rfl⟩
  have h2 : MeasurePreserving (fun b : {k // ¬ k = i} → Torus d => b ⟨j, hji⟩)
      (Measure.pi fun _ : {k // ¬ k = i} => torusHaar d) (torusHaar d) :=
    measurePreserving_eval (fun _ : {k // ¬ k = i} => torusHaar d) ⟨j, hji⟩
  have h3 := (measurePreserving_torus_sub (d := d)).comp ((h1.prod h2).comp hmp)
  unfold configHaar
  exact h3

end UniformLSI.Lib.Core
