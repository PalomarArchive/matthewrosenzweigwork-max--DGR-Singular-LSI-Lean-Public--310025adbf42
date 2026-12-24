module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Site

/-!
# Splitting a Gibbs weight along a set `A` of coordinates

For `G` on `Fin k` with full active set, `wt G (merge xA y) = wt (GA G A) xA * wt (GB G A xA) y`,
where `GB G A xA` is the Gibbs data of the remaining particles in the field of the frozen ones.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI UniformLSI.Lib.Reveal

noncomputable section

variable {d k : ℕ}

theorem peS_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Torus d → ℝ} (S : Finset ι)
    (Z : ι → Torus d) :
    peS v S Z = (1 / 2) * (∑ a ∈ S, ∑ b ∈ S, v (Z a - Z b) - ∑ _a ∈ S, v 0) := by
  unfold peS
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_erase_eq_sub ha, sub_self]

theorem peS_split {v : Torus d → ℝ} (hve : ∀ x, v (-x) = v x) (A : Finset (Fin k))
    (Z : Fin k → Torus d) :
    peS v (Finset.univ : Finset (Fin k)) Z =
      peS v (Finset.univ : Finset {i // i ∈ A}) (fun a => Z a.1) +
        peS v (Finset.univ : Finset {i // i ∉ A}) (fun b => Z b.1) +
        ∑ b : {i // i ∉ A}, ∑ a : {i // i ∈ A}, v (Z b.1 - Z a.1) := by
  have hsplit : ∀ F : Fin k → ℝ,
      ∑ a, F a = ∑ a : {i // i ∈ A}, F a.1 + ∑ a : {i // i ∉ A}, F a.1 := fun F => by
    convert (Fintype.sum_subtype_add_sum_subtype (fun i : Fin k => i ∈ A) F).symm
  have e1 : ∑ a : Fin k, ∑ b : Fin k, v (Z a - Z b) =
      (∑ a : {i // i ∈ A}, ∑ b : {i // i ∈ A}, v (Z a.1 - Z b.1) +
        ∑ a : {i // i ∈ A}, ∑ b : {i // i ∉ A}, v (Z a.1 - Z b.1)) +
      (∑ a : {i // i ∉ A}, ∑ b : {i // i ∈ A}, v (Z a.1 - Z b.1) +
        ∑ a : {i // i ∉ A}, ∑ b : {i // i ∉ A}, v (Z a.1 - Z b.1)) := by
    rw [hsplit (fun a => ∑ b : Fin k, v (Z a - Z b))]
    simp only [hsplit (fun b => v (Z _ - Z b))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e2 : ∑ a : {i // i ∈ A}, ∑ b : {i // i ∉ A}, v (Z a.1 - Z b.1) =
      ∑ b : {i // i ∉ A}, ∑ a : {i // i ∈ A}, v (Z b.1 - Z a.1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← hve (Z a.1 - Z b.1), neg_sub]
  have e3 : ∑ a : Fin k, v 0 = ∑ a : {i // i ∈ A}, v 0 + ∑ a : {i // i ∉ A}, v 0 := hsplit (fun _ => v 0)
  rw [peS_eq_sum, peS_eq_sum, peS_eq_sum, e1, e3, e2]
  ring

/-- the data of the frozen particles `A` -/
def GA (G : Data d (Fin k)) (A : Finset (Fin k)) : Data d {i // i ∈ A} :=
  ⟨G.v, G.φ, fun a => G.q a.1, Finset.univ⟩

/-- the data of the remaining particles in the field of the frozen ones -/
def GB (G : Data d (Fin k)) (A : Finset (Fin k)) (xA : {i // i ∈ A} → Torus d) :
    Data d {i // i ∉ A} :=
  ⟨G.v, fun u => G.φ u + ∑ a, G.v (u - xA a), fun b => G.q b.1, Finset.univ⟩

theorem splitEquiv_symm_mem (A : Finset (Fin k)) (xA : {i // i ∈ A} → Torus d)
    (y : {i // i ∉ A} → Torus d) (a : {i // i ∈ A}) :
    (splitEquiv (X := fun _ : Fin k => Torus d) A).symm (xA, y) a.1 = xA a := by
  simp [splitEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]

theorem splitEquiv_symm_notMem (A : Finset (Fin k)) (xA : {i // i ∈ A} → Torus d)
    (y : {i // i ∉ A} → Torus d) (b : {i // i ∉ A}) :
    (splitEquiv (X := fun _ : Fin k => Torus d) A).symm (xA, y) b.1 = y b := by
  simp [splitEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, b.2]

theorem wt_split (G : Data d (Fin k)) (hve : ∀ x, G.v (-x) = G.v x) (hS : G.S = Finset.univ)
    (A : Finset (Fin k)) (xA : {i // i ∈ A} → Torus d) (y : {i // i ∉ A} → Torus d) :
    wt G ((splitEquiv (X := fun _ : Fin k => Torus d) A).symm (xA, y)) =
      wt (GA G A) xA * wt (GB G A xA) y := by
  set Z := (splitEquiv (X := fun _ : Fin k => Torus d) A).symm (xA, y) with hZ
  have hA : ∀ a : {i // i ∈ A}, Z a.1 = xA a := splitEquiv_symm_mem A xA y
  have hB : ∀ b : {i // i ∉ A}, Z b.1 = y b := splitEquiv_symm_notMem A xA y
  have hpe := peS_split hve A Z
  have hpA : (fun a : {i // i ∈ A} => Z a.1) = xA := funext hA
  have hpB : (fun b : {i // i ∉ A} => Z b.1) = y := funext hB
  rw [hpA, hpB] at hpe
  have hφ : ∑ a : Fin k, G.φ (Z a) =
      ∑ a : {i // i ∈ A}, G.φ (xA a) + ∑ b : {i // i ∉ A}, G.φ (y b) := by
    have := Fintype.sum_subtype_add_sum_subtype (fun i : Fin k => i ∈ A) (fun a => G.φ (Z a))
    simp only [hA, hB] at this
    convert this.symm
  have hq : ∏ a : Fin k, G.q a (Z a) =
      (∏ a : {i // i ∈ A}, G.q a.1 (xA a)) * ∏ b : {i // i ∉ A}, G.q b.1 (y b) := by
    have := Fintype.prod_subtype_mul_prod_subtype (fun i : Fin k => i ∈ A) (fun a => G.q a (Z a))
    simp only [hA, hB] at this
    convert this.symm
  have hcross : ∑ b : {i // i ∉ A}, ∑ a : {i // i ∈ A}, G.v (Z b.1 - Z a.1) =
      ∑ b : {i // i ∉ A}, ∑ a : {i // i ∈ A}, G.v (y b - xA a) := by
    simp only [hA, hB]
  unfold wt
  simp only [GA, GB, hS]
  rw [hpe, hφ, hq, hcross]
  simp only [Finset.sum_add_distrib]
  have key : ∀ a b c e f : ℝ, Real.exp (-(a + b + c + (e + f))) =
      Real.exp (-(a + e)) * Real.exp (-(b + (f + c))) := fun a b c e f => by
    rw [← Real.exp_add]; congr 1; ring
  rw [key]; ring

end

end UniformLSI.Lib.SmallStrength
