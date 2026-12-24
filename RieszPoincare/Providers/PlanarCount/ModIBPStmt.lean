module

public import RieszPoincare.Providers.PlanarCount.DirAux
public import RieszPoincare.Providers.Misc.CanonicalLawProb
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# Verbatim copy of T-P3's interface `LineIBPStmt` (App. B.4, `th:planar#modulus-ibp`)

The definitions `coordT`, `lineCfg` (Velocity.lean), `partialEnergy` (Kernel.lean) and the
Prop `LineIBPStmt` (Count.lean) of `work/planar-b4/RieszPoincare/Providers/PlanarModulus/` are
copied here by script, text unchanged (only the enclosing namespace differs:
`RieszPoincare.Providers.PlanarCount.ModIBP`), so that the proof in `ModulusIBP.lean` states the
exact Prop; all bodies are definitionally identical to the originals.
-/

set_option autoImplicit false

open Finset MeasureTheory Set Filter
open scoped Topology ContDiff
open RieszPoincare.Providers.Planar
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarCount.ModIBP

section Copied
variable {d N : ℕ}

/-- `t_i ∈ [0,1)`: representative of the `k`-th coordinate of `x_i`. -/
noncomputable def coordT (k : Fin d) (X : Configuration d N) (i : Fin N) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (X i k) : ℝ)

/-- The line `t ↦ X[i,k := t]` through `X` in the `k`-th coordinate of particle `i`. -/
noncomputable def lineCfg (X : Configuration d N) (i : Fin N) (k : Fin d) (t : ℝ) :
    Configuration d N :=
  Function.update X i (Function.update (X i) k (t : UnitAddCircle))

/-- `∂_{t_i} H_N` along the line through `X` (L5065–L5076). -/
noncomputable def partialEnergy (g : UnitAddTorus (Fin d) → ℝ) (X : Configuration d N)
    (i : Fin N) (k : Fin d) : ℝ :=
  deriv (fun t => PairEnergy g (lineCfg X i k t)) (coordT k X i)

end Copied

/-- **Shared-infrastructure interface** (Fubini along `(i,k)` + 1-D AC integration by parts
against `f²·` Gibbs density); see the module docstring. -/
def LineIBPStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : 0 < s) (_hs1 : s < 1) (_ha : 0 < a)
    (N : ℕ) (β : ℝ) (_hβ : 0 ≤ β)
    (q : UnitAddTorus (Fin d) → ℝ) (_hqm : Measurable q) (qlo qhi : ℝ) (_hqlo : 0 < qlo)
    (_hq : ∀ x, qlo ≤ q x ∧ q x ≤ qhi) (_hq1 : ∫ x, q x = 1)
    (k : Fin d) (i : Fin N) (W DW : Configuration d N → ℝ)
    (_hWm : Measurable W) (_hDWm : Measurable DW) (M K : ℝ) (_hWb : ∀ X, |W X| ≤ M)
    (_hDWline : ∀ X, IntervalIntegrable (fun u => DW (lineCfg X i k u)) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, |DW (lineCfg X i k u)| ≤ K)
    (_hAC : ∀ X, ∀ t ∈ Icc (0 : ℝ) 1,
      W (lineCfg X i k t) - W (lineCfg X i k 0) = ∫ u in (0 : ℝ)..t, DW (lineCfg X i k u))
    (f : Configuration d N → ℝ) (_hf : f ∈ SmoothCore d N),
    Integrable (fun X => f X ^ 2 *
        ((DW X - W X * β * partialEnergy (RieszKernel d s a 0) X i k) / q (X i)))
      (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) ∧
    ∫ X, f X ^ 2 * ((DW X - W X * β * partialEnergy (RieszKernel d s a 0) X i k) / q (X i))
        ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β) =
      -2 * ∫ X, f X * (W X / q (X i)) * CoordinateGradient f X (i, k)
        ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β)

end RieszPoincare.Providers.PlanarCount.ModIBP
