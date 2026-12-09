module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.CondSplit
public import UniformLSI.Lib.SmallStrength.PairUpper

/-!
# The conditional pair bound `PairBound` for a Gibbs measure
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI UniformLSI.Lib.Reveal

noncomputable section

variable {d k : ℕ}

/-- products of tori are standard Borel (the nested `pi` instance does not unfold on its own) -/
instance instStandardBorelPiTorus {ι : Type*} [Countable ι] : StandardBorelSpace (ι → Torus d) :=
  StandardBorelSpace.pi_countable

theorem Cx_GB {G : Data d (Fin k)} {M b D : ℝ} (hok : G.Ok M) (hD : 1 ≤ D) (hSm : Sm M D b)
    (hconv : ∀ᵐ x ∂torusHaar d, convH G.v x ≤ D * aH G.v * hFun G.v x)
    (hbud : (∫ u, G.φ u ∂torusHaar d) + k * a₁ G.v ≤ b) (A : Finset (Fin k))
    (xA : {i // i ∈ A} → Torus d) : Cx (GB G A xA) M b D where
  good :=
    { toOk := GB_ok hok A xA
      bud := Bud_GB hok A xA hbud
      Mb := by have := hSm.hMb; have := hSm.hb0; nlinarith }
  hD := hD
  conv := hconv

theorem pairBound_gibbs {G : Data d (Fin k)} {M b D : ℝ} (hok : G.Ok M) (hS : G.S = Finset.univ)
    (hD : 1 ≤ D) (hSm : Sm M D b)
    (hconv : ∀ᵐ x ∂torusHaar d, convH G.v x ≤ D * aH G.v * hFun G.v x)
    (hbud : (∫ u, G.φ u ∂torusHaar d) + k * a₁ G.v ≤ b) :
    haveI := Qm_isProb hok
    PairBound (X := fun _ : Fin k => Torus d) (Aconst M b * a₁ G.v) (Qm G) := by
  have := Qm_isProb hok
  intro A
  have := condKer_isMarkov hok A
  have heq := eq_condKernel_of_measure_eq_compProd (condKer G A) (split_eq_compProd hok hS A)
  filter_upwards [heq] with xA hx i j hi hj hij
  have hker : condLaw (Qm G) A xA = Qm (GB G A xA) := by
    show (splitMeasure (Qm G) A).condKernel xA = _
    rw [← hx, condKer_eq_Qm hok]
  unfold pairLaw
  rw [hker]
  have hf : Measurable fun y : {i // i ∉ A} → Torus d => (y ⟨i, hi⟩, y ⟨j, hj⟩) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have e1 : ((Qm (GB G A xA)).map fun y : {i // i ∉ A} → Torus d => (y ⟨i, hi⟩, y ⟨j, hj⟩)).fst =
      (Qm (GB G A xA)).map fun y => y ⟨i, hi⟩ := by
    rw [Measure.fst, Measure.map_map measurable_fst hf]; rfl
  have e2 : ((Qm (GB G A xA)).map fun y : {i // i ∉ A} → Torus d => (y ⟨i, hi⟩, y ⟨j, hj⟩)).snd =
      (Qm (GB G A xA)).map fun y => y ⟨j, hj⟩ := by
    rw [Measure.snd, Measure.map_map measurable_snd hf]; rfl
  rw [e1, e2]
  have hne : (⟨i, hi⟩ : {i // i ∉ A}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
  exact pair_upper_core (Cx_GB hok hD hSm hconv hbud A xA) hSm (Finset.mem_univ _)
    (Finset.mem_univ _) hne

end

end UniformLSI.Lib.SmallStrength
