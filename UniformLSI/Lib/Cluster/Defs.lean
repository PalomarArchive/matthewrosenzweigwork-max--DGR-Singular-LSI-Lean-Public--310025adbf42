module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Defs
public import UniformLSI.Lib.ReplGap.Defs

/-!
# Large-cluster moments: definitions

* `sortedDist X i n`: the distances `δ_{i,n+1}` from `x_i` to all labels (including `i`), sorted
  increasingly;
* `rowSum s K X i = ∑_{n=K}^N δ_{i,n}^{-s}`;
* `clusterCount s β T K X = M_T = #{i : (β/N) ∑_{n=K}^N δ_{i,n}^{-s} > T/2}`;
* `MarginalBound L P`: each `j`-label marginal of `P` has density at most `L^j` w.r.t. Haar.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Cluster

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.ReplGap

noncomputable section

/-- Distances from `x_i` to ALL labels (including `i` itself), sorted increasingly:
`sortedDist X i n = δ_{i,n+1}` (0-indexed). -/
def sortedDist {d N : ℕ} (X : Config d N) (i : Fin N) : Fin N → ℝ :=
  fun n => torusDist (X i - X (Tuple.sort (fun j => torusDist (X i - X j)) n))

/-- `∑_{n=K}^N δ_{i,n}^{-s}` (1-indexed): the row of `i` after deleting the `K-1` nearest labels
(the first of which is `i` itself). -/
def rowSum {d N : ℕ} (s : ℝ) (K : ℕ) (X : Config d N) (i : Fin N) : ℝ :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin N => K - 1 ≤ (n : ℕ)), sortedDist X i n ^ (-s)

/-- `M_T = #{i : (β/N) ∑_{n=K}^N δ_{i,n}^{-s} > T/2}`. -/
def clusterCount {d N : ℕ} (s β T : ℝ) (K : ℕ) (X : Config d N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => T / 2 < β / N * rowSum s K X i).card

/-- Each `j`-label marginal of `P` has density at most `L^j` with respect to Haar. -/
def MarginalBound {d N : ℕ} (L : ℝ) (P : Measure (Config d N)) : Prop :=
  ∀ I : Finset (Fin N), P.map (fun (X : Config d N) (i : I) => X i) ≤
    ENNReal.ofReal (L ^ I.card) • Measure.pi (fun _ : I => torusHaar d)

theorem sortedDist_monotone {d N : ℕ} (X : Config d N) (i : Fin N) :
    Monotone (sortedDist X i) :=
  Tuple.monotone_sort (fun j => torusDist (X i - X j))

theorem sortedDist_perm {d N : ℕ} (X : Config d N) (i : Fin N) :
    Multiset.map (sortedDist X i) Finset.univ.val =
      Multiset.map (fun j => torusDist (X i - X j)) Finset.univ.val := by
  have h : Multiset.map (Tuple.sort (fun j => torusDist (X i - X j))) Finset.univ.val =
      Finset.univ.val := by
    have := congrArg Finset.val
      (Finset.map_univ_equiv (Tuple.sort (fun j => torusDist (X i - X j))))
    rw [Finset.map_val] at this
    exact this
  conv_rhs => rw [← h]
  rw [Multiset.map_map]
  rfl

theorem sortedDist_zero {d N : ℕ} (X : Config d N) (i : Fin N) (hN : 0 < N) :
    sortedDist X i ⟨0, hN⟩ = 0 := by
  set σ := Tuple.sort (fun j => torusDist (X i - X j)) with hσ
  have h0 : torusDist (X i - X i) = 0 := by simp [torusDist]
  have hnn : ∀ j, 0 ≤ torusDist (X i - X j) := fun j => Real.sqrt_nonneg _
  have hmono := sortedDist_monotone X i
  have hle : sortedDist X i ⟨0, hN⟩ ≤ sortedDist X i (σ.symm i) :=
    hmono (Fin.le_def.2 (Nat.zero_le _))
  have : sortedDist X i (σ.symm i) = 0 := by
    show torusDist (X i - X (σ (σ.symm i))) = 0
    rw [Equiv.apply_symm_apply]
    exact h0
  have hge : 0 ≤ sortedDist X i ⟨0, hN⟩ := hnn _
  linarith

end

end UniformLSI.Lib.Cluster

end
