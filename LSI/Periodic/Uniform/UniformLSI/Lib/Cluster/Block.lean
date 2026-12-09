module

public import Mathlib
public import UniformLSI.Lib.Cluster.Cylinder
public import UniformLSI.Lib.PosSplit.ShortProfile

/-!
# Integration of anchored cluster events (`prop:large-cluster-moments`)

* `lintegral_le_marginal`: a cylinder function is integrated against `P` at the cost `L^{|I|}`
  compared with Haar;
* `star_bound`: integrating out the non-anchor labels of one cluster (Fubini, one label at a time);
* `block_bound`: the Haar integral of a product of anchored cluster events over a family of
  pairwise disjoint clusters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Cluster

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

/-- The restriction map to the labels in `I` is measure preserving for Haar. -/
theorem measurePreserving_restrict (I : Finset (Fin N)) :
    MeasurePreserving (fun (X : Config d N) (i : I) => X i) (configHaar d N)
      (Measure.pi fun _ : I => torusHaar d) := by
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => torusHaar d) (· ∈ I)
  have h2 := MeasurePreserving.comp measurePreserving_fst h
  have e1 : (fun (X : Config d N) (i : I) => X i) = Prod.fst ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Torus d) (· ∈ I)) := by
    funext X i; rfl
  rw [e1]
  convert h2 using 1 <;> first | rfl | (congr 1; exact Subsingleton.elim _ _)

/-- Integrating a cylinder function against a law with bounded marginals. -/
theorem lintegral_le_marginal {L : ℝ} {P : Measure (Config d N)} (hP : MarginalBound L P)
    (I : Finset (Fin N)) {G : Config d N → ℝ≥0∞} (hGm : Measurable G) (hGd : DepOn I G) :
    ∫⁻ X, G X ∂P ≤ ENNReal.ofReal (L ^ I.card) * ∫⁻ X, G X ∂configHaar d N := by
  classical
  let r : Config d N → (I → Torus d) := fun X i => X i
  have hrm : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
  let E : (I → Torus d) → Config d N := fun y k => if h : k ∈ I then y ⟨k, h⟩ else 0
  have hEm : Measurable E := by
    refine Measurable.of_eval fun k => ?_
    by_cases hk : k ∈ I
    · simp only [E, hk, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [E, hk, ↓reduceDIte]; exact measurable_const
  have hGE : ∀ X, G X = (G ∘ E) (r X) := by
    intro X
    refine hGd X _ (fun i hi => ?_)
    simp [E, r, hi]
  have hG'm : Measurable (G ∘ E) := hGm.comp hEm
  have mp := measurePreserving_restrict (d := d) (N := N) I
  calc ∫⁻ X, G X ∂P = ∫⁻ X, (G ∘ E) (r X) ∂P := lintegral_congr hGE
    _ = ∫⁻ y, (G ∘ E) y ∂(P.map r) := (lintegral_map hG'm hrm).symm
    _ ≤ ∫⁻ y, (G ∘ E) y ∂(ENNReal.ofReal (L ^ I.card) • Measure.pi fun _ : I => torusHaar d) :=
        lintegral_mono' (hP I) le_rfl
    _ = ENNReal.ofReal (L ^ I.card) * ∫⁻ y, (G ∘ E) y ∂(Measure.pi fun _ : I => torusHaar d) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (L ^ I.card) * ∫⁻ X, G X ∂configHaar d N := by
        rw [← mp.lintegral_comp hG'm]
        congr 1
        exact (lintegral_congr hGE).symm

/-- The indicator that `x_k` lies within `ρ` of `x_m`. -/
def nearInd (ρ : ℝ) (m k : Fin N) (X : Config d N) : ℝ≥0∞ :=
  if torusDist (X m - X k) ≤ ρ then 1 else 0

theorem measurable_nearInd (ρ : ℝ) (m k : Fin N) : Measurable (nearInd (d := d) ρ m k) := by
  unfold nearInd
  refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
  exact continuous_torusDist.measurable.comp
    ((measurable_pi_apply m).sub (measurable_pi_apply k))

/-- Integrating out the non-anchor labels `R` of one cluster with anchor `m ∉ R`. -/
theorem star_bound (m : Fin N) (ρ : ℝ) (v : ℝ≥0∞)
    (hv : ∀ y : Torus d, ∫⁻ z, (if torusDist (y - z) ≤ ρ then (1 : ℝ≥0∞) else 0) ∂torusHaar d ≤ v)
    (H : Config d N → ℝ≥0∞) (hHm : Measurable H) (R : Finset (Fin N)) :
    m ∉ R → (∀ X X' : Config d N, (∀ i ∉ R, X i = X' i) → H X = H X') →
      ∫⁻ X, H X * ∏ k ∈ R, nearInd ρ m k X ∂configHaar d N ≤
        v ^ R.card * ∫⁻ X, H X ∂configHaar d N := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | insert k R hkR ih =>
    intro hm hH
    have hmR : m ∉ R := fun h => hm (mem_insert_of_mem h)
    have hmk : m ≠ k := fun h => hm (h ▸ mem_insert_self _ _)
    have hHR : ∀ X X' : Config d N, (∀ i ∉ R, X i = X' i) → H X = H X' := by
      intro X X' h
      exact hH X X' (fun i hi => h i (fun hiR => hi (mem_insert_of_mem hiR)))
    have hF : Measurable fun X => H X * ∏ k' ∈ insert k R, nearInd ρ m k' X :=
      hHm.mul (Finset.measurable_prod _ fun k' _ => measurable_nearInd ρ m k')
    rw [lintegral_update_gen k hF]
    have hpt : ∀ X : Config d N, ∀ z : Torus d,
        H (Function.update X k z) * ∏ k' ∈ insert k R, nearInd ρ m k' (Function.update X k z) =
          (H X * ∏ k' ∈ R, nearInd ρ m k' X) *
            (if torusDist (X m - z) ≤ ρ then (1 : ℝ≥0∞) else 0) := by
      intro X z
      have h1 : H (Function.update X k z) = H X := by
        refine hH _ _ (fun i hi => ?_)
        have hik : i ≠ k := fun h => hi (h ▸ mem_insert_self _ _)
        simp [hik]
      rw [h1, Finset.prod_insert hkR]
      have h2 : nearInd ρ m k (Function.update X k z) =
          if torusDist (X m - z) ≤ ρ then (1 : ℝ≥0∞) else 0 := by
        simp [nearInd, hmk]
      have h3 : ∏ k' ∈ R, nearInd ρ m k' (Function.update X k z) =
          ∏ k' ∈ R, nearInd ρ m k' X := by
        refine Finset.prod_congr rfl fun k' hk' => ?_
        have hk'k : k' ≠ k := fun h => hkR (h ▸ hk')
        simp [nearInd, hk'k, hmk]
      rw [h2, h3]; ring
    have hinner : ∀ X : Config d N,
        ∫⁻ z, H (Function.update X k z) * ∏ k' ∈ insert k R,
            nearInd ρ m k' (Function.update X k z) ∂torusHaar d ≤
          (H X * ∏ k' ∈ R, nearInd ρ m k' X) * v := by
      intro X
      simp_rw [hpt X]
      have hme : Measurable fun z : Torus d =>
          (if torusDist (X m - z) ≤ ρ then (1 : ℝ≥0∞) else 0) := by
        refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const
          measurable_const
        exact continuous_torusDist.measurable.comp (measurable_const.sub measurable_id)
      rw [lintegral_const_mul _ hme]
      exact mul_le_mul_right (hv (X m)) _
    calc _ ≤ ∫⁻ X, (H X * ∏ k' ∈ R, nearInd ρ m k' X) * v ∂configHaar d N :=
          lintegral_mono hinner
      _ = v * ∫⁻ X, H X * ∏ k' ∈ R, nearInd ρ m k' X ∂configHaar d N := by
          rw [lintegral_mul_const (f := fun X => H X * ∏ k' ∈ R, nearInd ρ m k' X) _
            (hHm.mul (Finset.measurable_prod _ fun k' _ => measurable_nearInd ρ m k')),
            mul_comm]
      _ ≤ v * (v ^ R.card * ∫⁻ X, H X ∂configHaar d N) :=
          mul_le_mul_right (ih hmR hHR) _
      _ = v ^ (insert k R).card * ∫⁻ X, H X ∂configHaar d N := by
          rw [Finset.card_insert_of_notMem hkR, pow_succ]; ring

/-- Anchored cluster event: all other labels of `A` lie within `2 r_{|A|}` of the smallest one. -/
def clusterInd (r : ℕ → ℝ) (X : Config d N) (A : Finset (Fin N)) : ℝ≥0∞ :=
  if h : A.Nonempty then ∏ k ∈ A.erase (A.min' h), nearInd (2 * r A.card) (A.min' h) k X else 0

theorem measurable_clusterInd (r : ℕ → ℝ) (A : Finset (Fin N)) :
    Measurable fun X : Config d N => clusterInd r X A := by
  by_cases h : A.Nonempty
  · simp only [clusterInd, h, ↓reduceDIte]
    exact Finset.measurable_prod _ fun k _ => measurable_nearInd _ _ _
  · simp only [clusterInd, h, ↓reduceDIte]
    exact measurable_const

theorem clusterInd_dep (r : ℕ → ℝ) (A : Finset (Fin N)) :
    DepOn A (fun X : Config d N => clusterInd r X A) := by
  intro X X' h
  by_cases hA : A.Nonempty
  · simp only [clusterInd, hA, ↓reduceDIte]
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [nearInd]
    rw [h _ (A.min'_mem hA), h k (mem_of_mem_erase hk)]
  · simp [clusterInd, hA]

theorem clusterInd_eq_one (r : ℕ → ℝ) (X : Config d N) (A : Finset (Fin N)) (hA : A.Nonempty)
    (h : ∀ a ∈ A, ∀ a' ∈ A, torusDist (X a - X a') ≤ 2 * r A.card) : clusterInd r X A = 1 := by
  simp only [clusterInd, hA, ↓reduceDIte]
  refine Finset.prod_eq_one fun k hk => ?_
  simp only [nearInd, h _ (A.min'_mem hA) k (mem_of_mem_erase hk), ↓reduceIte]

/-- The Haar integral of a product of anchored events over disjoint clusters. -/
theorem block_bound (r : ℕ → ℝ) (V : ℕ → ℝ≥0∞)
    (hV : ∀ n (y : Torus d),
      ∫⁻ z, (if torusDist (y - z) ≤ 2 * r n then (1 : ℝ≥0∞) else 0) ∂torusHaar d ≤ V n) :
    ∀ 𝒜 : Finset (Finset (Fin N)), (𝒜 : Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ A ∈ 𝒜, A.Nonempty) →
      ∫⁻ X, ∏ A ∈ 𝒜, clusterInd r X A ∂configHaar d N ≤ ∏ A ∈ 𝒜, V A.card ^ (A.card - 1) := by
  classical
  intro 𝒜
  induction 𝒜 using Finset.induction_on with
  | empty => intro _ _; simp
  | insert A 𝒜 hA ih =>
    intro hdisj hne
    have hAne : A.Nonempty := hne A (mem_insert_self _ _)
    have hdisj' : (𝒜 : Set (Finset (Fin N))).PairwiseDisjoint id :=
      hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hne' : ∀ A' ∈ 𝒜, A'.Nonempty := fun A' h => hne A' (mem_insert_of_mem h)
    have hAA' : ∀ A' ∈ 𝒜, Disjoint A A' := fun A' h =>
      hdisj (by simp) (by simp [h]) (fun e => hA (e ▸ h))
    set m := A.min' hAne with hm
    set R := A.erase m with hR
    have hmR : m ∉ R := notMem_erase _ _
    set H : Config d N → ℝ≥0∞ := fun X => ∏ A' ∈ 𝒜, clusterInd r X A' with hH
    have hHm : Measurable H := Finset.measurable_prod _ fun A' _ => measurable_clusterInd r A'
    have hHd : ∀ X X' : Config d N, (∀ i ∉ R, X i = X' i) → H X = H X' := by
      intro X X' h
      refine Finset.prod_congr rfl fun A' hA' => clusterInd_dep r A' X X' (fun i hi => ?_)
      refine h i (fun hiR => ?_)
      exact Finset.disjoint_left.1 (hAA' A' hA') (mem_of_mem_erase hiR) hi
    have e : ∀ X : Config d N, ∏ A' ∈ insert A 𝒜, clusterInd r X A' =
        H X * ∏ k ∈ R, nearInd (2 * r A.card) m k X := by
      intro X
      rw [Finset.prod_insert hA, mul_comm]
      simp only [clusterInd, hAne, ↓reduceDIte, hH, hR, hm]
    simp_rw [e]
    have hst := star_bound m (2 * r A.card) (V A.card) (hV A.card) H hHm R hmR hHd
    rw [Finset.card_erase_of_mem (A.min'_mem hAne)] at hst
    rw [Finset.prod_insert hA]
    exact hst.trans (mul_le_mul' le_rfl (ih hdisj' hne'))

end

end UniformLSI.Lib.Cluster

end
