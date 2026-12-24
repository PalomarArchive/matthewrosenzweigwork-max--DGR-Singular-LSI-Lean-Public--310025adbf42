module

public import Mathlib
public import UniformLSI.Lib.Mobile.GProfile
public import UniformLSI.Lib.Mobile.IBP
public import UniformLSI.Lib.Mobile.CoverNorm
public import UniformLSI.Lib.Mobile.CoverCurv
public import UniformLSI.Frozen.PairEnergy

/-!
# Definitions for the mobile Coulomb curvature theorem
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

/-- The pair interaction `G_ε = g_ε + w_ε`, `g` the Coulomb kernel at `s = d - 2`. -/
def coreG (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0)
    (x : Torus d) : ℝ :=
  gKernel d hd a ha ε x + heatSmooth w ε x

/-- `H_m = λ ∑_{i<j} G_ε(x_i - x_j)`. -/
def mcEnergy (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0) (m : ℕ)
    (lam : ℝ) (X : Config d m) : ℝ :=
  lam * pairEnergy (coreG d hd a ha w ε) X

/-- `u_i = λ ∑_{j ≠ i} G_ε(x_i - x_j)`. -/
def mcRow (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0) (m : ℕ)
    (lam : ℝ) (X : Config d m) (i : Fin m) : ℝ :=
  lam * ∑ j ∈ Finset.univ.erase i, coreG d hd a ha w ε (X i - X j)

/-- `δ_i = min_{j ≠ i} dist(x_i, x_j)` (`0` if there is no other label). -/
def mcNear {d m : ℕ} (X : Config d m) (i : Fin m) : ℝ :=
  ⨅ j : {j : Fin m // j ≠ i}, torusDist (X i - X j)

/-- `Θ_{m,h}` with `h = √ε`, `τ = d - α`; set to `0` when `m ≤ 1`. -/
def mcTheta (d : ℕ) (α : ℝ) (m : ℕ) (lam : ℝ) (ε : ℝ≥0) (X : Config d m) : ℝ :=
  if 2 ≤ m then
    lam * (m : ℝ) ^ (α / (d : ℝ)) *
        ∑ i, (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) +
      lam * ∑ i, ∑ j ∈ Finset.Ioi i, hk d (ε : ℝ) (X i - X j)
  else 0

/-- Dyadic scales `ℓ_k = 2^{-(k+2)}`, all `≤ 1/4`. -/
def mcScale (k : ℕ) : ℝ := (1 / 4) * (1 / 2) ^ k

/-- the scales used: `h ≤ ℓ ≤ b_m = min (1/4) (m^{-1/d})`. -/
def mcScaleOn (d m : ℕ) (ε : ℝ≥0) (k : ℕ) : Prop :=
  Real.sqrt ε ≤ mcScale k ∧ mcScale k ≤ min (1 / 4) ((m : ℝ) ^ (-(1 / (d : ℝ))))

open Classical in
/-- The weighted matrix `B^q` of (eq:mobile-matrix-decomposition) for the chart weight `b`, the
fixed large `L`, the diagonal multiplier `M`, with `w_ℓ = (m^{1/d} ℓ)^α`. -/
def mcBq (d m : ℕ) (b : Torus d → ℝ) (L M α : ℝ) (ε : ℝ≥0) (q : Fin m → Torus d → ℝ)
    (X : Config d m) : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  fun I J =>
    if I.1 = J.1 then (if I.2 = J.2 then M / q I.1 (X I.1) else 0)
    else (q I.1 (X I.1) * q J.1 (X J.1))⁻¹ *
      ∑' k : ℕ, if mcScaleOn d m ε k then
        ((m : ℝ) ^ (1 / (d : ℝ)) * mcScale k) ^ α * Eell d m b (mcScale k) L (coverRep X) I J
      else 0

/-- measurable references with common two-sided bounds -/
def MeasRef {d : ℕ} (m : ℕ) (qlo qhi : ℝ) (q : Fin m → Torus d → ℝ) : Prop :=
  (∀ i, Measurable (q i)) ∧ ∀ i x, qlo ≤ q i x ∧ q i x ≤ qhi

/-- `p = (d - α)/(d - 2)` -/
def mcExp (d : ℕ) (α : ℝ) : ℝ := ((d : ℝ) - α) / ((d : ℝ) - 2)

end

end UniformLSI.Lib.MobCurv
