module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.PairMain

/-!
# The pair bound for a Gibbs measure: `P₍ij₎ ≤ (1 + A a₁) P_i ⊗ P_j`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_upper_core {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : Sm M D b) {i j : ι}
    (hi : i ∈ G.S) (hj : j ∈ G.S) (hij : i ≠ j) :
    (Qm G).map (fun Z => (Z i, Z j)) ≤
      ENNReal.ofReal (1 + Aconst M b * a₁ G.v) •
        ((Qm G).map fun Z => Z i).prod ((Qm G).map fun Z => Z j) := by
  have hG := hC.good
  have hok := hG.toOk
  have hn := Qm_isProb hok
  set m := torusHaar d with hm
  have hρm := measurable_rho hok i j
  have hρ0 := rho_nonneg hG i j
  have hρi : Integrable (rho G i j) (m.prod m) :=
    integrable_of_bdd hρm (ZN (G2 G i j) / ZN G * (M * M)) fun p => by
      rw [abs_of_nonneg (hρ0 p)]; exact rho_le hG i j p
  have hTpair : Measurable fun Z : ι → Torus d => (Z i, Z j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  -- the pair law
  have hpair : (Qm G).map (fun Z => (Z i, Z j)) =
      (m.prod m).withDensity (fun p => ENNReal.ofReal (rho G i j p)) := by
    refine map_eq_withDensity (Qm G) hTpair (m.prod m) hρ0 hρi fun s hs => ?_
    have h := integral_pair hG hi hj hij (Hp := s.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hs) (B := 1) (fun p => by
        by_cases hp : p ∈ s <;> simp [Set.indicator, hp])
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ s <;> simp [Set.indicator, hp]
  set ρ₁ : Torus d → ℝ := fun x => ∫ z, rho G i j (x, z) ∂m with hρ₁
  set ρ₂ : Torus d → ℝ := fun z => ∫ x, rho G i j (x, z) ∂m with hρ₂
  have hρ₁m : Measurable ρ₁ := hρm.stronglyMeasurable.integral_prod_right'.measurable
  have hρ₂m : Measurable ρ₂ := (hρm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hρ₁0 : ∀ x, 0 ≤ ρ₁ x := fun x => integral_nonneg fun z => hρ0 _
  have hρ₂0 : ∀ z, 0 ≤ ρ₂ z := fun z => integral_nonneg fun x => hρ0 _
  have hρ₁i : Integrable ρ₁ m := hρi.integral_prod_left
  have hρ₂i : Integrable ρ₂ m := hρi.integral_prod_right
  have hmap1 : (Qm G).map (fun Z => Z i) = m.withDensity (fun x => ENNReal.ofReal (ρ₁ x)) := by
    refine map_eq_withDensity (Qm G) (measurable_pi_apply i) m hρ₁0 hρ₁i fun s hs => ?_
    have h := integral_pair hG hi hj hij (Hp := (s ×ˢ (Set.univ : Set (Torus d))).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator (hs.prod MeasurableSet.univ)) (B := 1) (fun p => by
        by_cases hp : p ∈ s ×ˢ (Set.univ : Set (Torus d)) <;> simp [Set.indicator, hp])
    have e1 : ∀ Z : ι → Torus d, s.indicator (fun _ => (1 : ℝ)) (Z i) =
        (s ×ˢ (Set.univ : Set (Torus d))).indicator (fun _ => (1 : ℝ)) (Z i, Z j) := fun Z => by
      by_cases hp : Z i ∈ s <;> simp [Set.indicator, hp]
    simp only [e1]
    rw [h, integral_prod _ (by
      have : Integrable (fun p : Torus d × Torus d =>
          (s ×ˢ (Set.univ : Set (Torus d))).indicator (fun _ => (1 : ℝ)) p * rho G i j p) (m.prod m) :=
        hρi.bdd_mul (c := 1) (measurable_const.indicator (hs.prod MeasurableSet.univ)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            by_cases hp : p ∈ s ×ˢ (Set.univ : Set (Torus d)) <;> simp [Set.indicator, hp])
      exact this)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s
    · simp [Set.indicator, hx, hρ₁, hm]
    · simp [Set.indicator, hx]
  have hmap2 : (Qm G).map (fun Z => Z j) = m.withDensity (fun z => ENNReal.ofReal (ρ₂ z)) := by
    refine map_eq_withDensity (Qm G) (measurable_pi_apply j) m hρ₂0 hρ₂i fun s hs => ?_
    have h := integral_pair hG hi hj hij (Hp := ((Set.univ : Set (Torus d)) ×ˢ s).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator (MeasurableSet.univ.prod hs)) (B := 1) (fun p => by
        by_cases hp : p ∈ (Set.univ : Set (Torus d)) ×ˢ s <;> simp [Set.indicator, hp])
    have e1 : ∀ Z : ι → Torus d, s.indicator (fun _ => (1 : ℝ)) (Z j) =
        ((Set.univ : Set (Torus d)) ×ˢ s).indicator (fun _ => (1 : ℝ)) (Z i, Z j) := fun Z => by
      by_cases hp : Z j ∈ s <;> simp [Set.indicator, hp]
    simp only [e1]
    rw [h, integral_prod_symm _ (by
      have : Integrable (fun p : Torus d × Torus d =>
          ((Set.univ : Set (Torus d)) ×ˢ s).indicator (fun _ => (1 : ℝ)) p * rho G i j p) (m.prod m) :=
        hρi.bdd_mul (c := 1) (measurable_const.indicator (MeasurableSet.univ.prod hs)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            by_cases hp : p ∈ (Set.univ : Set (Torus d)) ×ˢ s <;> simp [Set.indicator, hp])
      exact this)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ s
    · simp [Set.indicator, hz, hρ₂, hm]
    · simp [Set.indicator, hz]
  rw [hpair, hmap1, hmap2]
  have hA0 : 0 ≤ Aconst M b := by unfold Aconst; have := hS.hM0; have := hS.hb0; positivity
  have ha₁ := a₁_nonneg hok
  exact withDensity_prod_le m (rho G i j) hρ₁m hρ₂m hρ₁0 (1 + Aconst M b * a₁ G.v)
    (by positivity) (rho_ratio hC hS hi hj hij)

end

end UniformLSI.Lib.SmallStrength
