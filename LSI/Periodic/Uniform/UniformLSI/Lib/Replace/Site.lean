module

public import Mathlib
public import UniformLSI.Lib.Regular.Cond
public import UniformLSI.Lib.Regular.Smooth

/-!
# One-site bookkeeping with a remainder

A one-site LSI with a weighted variance remainder for the hole laws of a Gibbs measure bounds the
integrated conditional entropies by the block energy plus the weighted replacement integral
`∫_P W(X) ∫ |f(X) - f(X^{i→z})|² dκ_X(z)`, `κ_X` the hole law at `X`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.SmallStrength
  UniformLSI.Lib.Reveal UniformLSI.Lib.GlobalPI UniformLSI.Lib.Regular UniformLSI.Lib.ReplGap

noncomputable section

/-- The variance against a point: `(c - ν g)² ≤ ∫ (c - g)² dν`. -/
theorem sq_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → ℝ} (hg : MemLp g 2 ν) (c : ℝ) :
    (c - ∫ z, g z ∂ν) ^ 2 ≤ ∫ z, (c - g z) ^ 2 ∂ν := by
  have hh : MemLp (fun z => c - g z) 2 ν := (memLp_const c).sub hg
  have h1 := variance_nonneg (fun z => c - g z) ν
  rw [variance_eq_sub hh] at h1
  have e : ∫ z, (c - g z) ∂ν = c - ∫ z, g z ∂ν := by
    rw [integral_sub (integrable_const c) (hg.integrable one_le_two), integral_const]
    simp
  have e2 : ∫ z, ((fun z => c - g z) ^ 2) z ∂ν = ∫ z, (c - g z) ^ 2 ∂ν := rfl
  rw [e2, e] at h1
  linarith

variable {d : ℕ}

/-- **One-site bookkeeping with a remainder.** -/
theorem site_bound_extra {N : ℕ} {G : Data d (Fin N)} {M : ℝ} (hG : G.Ok M)
    (hS : G.S = Finset.univ) (P : Measure (Config d N)) [IsProbabilityMeasure P] (hP : P = Qm G)
    {u : Config d N → ℝ} (hu : IsSmoothTest u) (i : Fin N) {C k : ℝ} (hC0 : 0 ≤ C)
    (hk0 : 0 ≤ k) (κ : Config d N → Measure (Config d 1))
    (hκ : ∀ xA y, κ ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
      (xA, y)) = condRef (G.q i) (holePot G i xA))
    {W : Config d N → ℝ} (hW : BM W) (hW0 : ∀ X, 0 ≤ W X)
    (hΦ : BM (fun X => W X * ∫ Z, (u X - u (Function.update X i (Z 0))) ^ 2 ∂κ X))
    (hC : ∀ (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
      [IsProbabilityMeasure (condRef (G.q i) (holePot G i xA))]
      (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (condRef (G.q i) (holePot G i xA)) (fun X => (f X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
            ∂condRef (G.q i) (holePot G i xA) +
          k * ∫ Y, W ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
              (xA, (eB i).symm Y)) *
            (f Y - ∫ Y', f Y' ∂condRef (G.q i) (holePot G i xA)) ^ 2
            ∂condRef (G.q i) (holePot G i xA))) :
    ∫⁻ xA, condEnt (X := fun _ : Fin N => Torus d) P (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal ({i}ᶜ) xA
        ∂(splitMeasure (X := fun _ : Fin N => Torus d) P ({i}ᶜ)).fst ≤
      ENNReal.ofReal (C * ∫ X, blk (labeledGradient u hu X) i ∂P +
        k * ∫ X, W X * ∫ Z, (u X - u (Function.update X i (Z 0))) ^ 2 ∂κ X ∂P) := by
  subst hP
  set A : Finset (Fin N) := {i}ᶜ with hA
  set e := splitEquiv (X := fun _ : Fin N => Torus d) A with he
  set g : Config d N → ℝ := fun X => blk (labeledGradient u hu X) i with hg
  set Φ : Config d N → ℝ := fun X => W X * ∫ Z, (u X - u (Function.update X i (Z 0))) ^ 2 ∂κ X
    with hΦdef
  have hgB := bm_blk_labeledGradient hu i
  have hg0 : ∀ X, 0 ≤ g X := fun X => blk_nonneg _ _
  have hΦ0 : ∀ X, 0 ≤ Φ X := fun X => mul_nonneg (hW0 X) (integral_nonneg fun _ => sq_nonneg _)
  have hgi : Integrable (g ∘ e.symm) (splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A) := by
    obtain ⟨Cg, hCg⟩ := hgB.2
    exact Integrable.of_bound (hgB.1.comp e.symm.measurable).aestronglyMeasurable Cg
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hCg _)
  have hΦi : Integrable (Φ ∘ e.symm) (splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A) := by
    obtain ⟨CΦ, hCΦ⟩ := hΦ.2
    exact Integrable.of_bound (hΦ.1.comp e.symm.measurable).aestronglyMeasurable CΦ
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hCΦ _)
  have hpt : ∀ᵐ xA ∂(splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A).fst,
      condEnt (X := fun _ : Fin N => Torus d) (Qm G) (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal A xA ≤
      ENNReal.ofReal (C * ∫ y, (g ∘ e.symm) (xA, y)
        ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA +
        k * ∫ y, (Φ ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA) := by
    filter_upwards [condLaw_ae hG hS i] with xA hx
    have hB := GB_ok hG A xA
    have := Qm_isProb hB
    have hmap : (Qm (GB G A xA)).map (eB i) = condRef (G.q i) (holePot G i xA) :=
      map_Qm_GB hG i xA
    have : IsProbabilityMeasure ((Qm (GB G A xA)).map (eB i)) :=
      inferInstance
    have hνP : IsProbabilityMeasure (condRef (G.q i) (holePot G i xA)) := by
      rw [← hmap]; infer_instance
    set X₀ : Config d N := e.symm (xA, fun _ => 0) with hX₀
    have hsl : ∀ Y : Config d 1, e.symm (xA, (eB i).symm Y) = Function.update X₀ i (Y 0) :=
      fun Y => symm_eB_eq_update i xA Y
    have hfs := isSmoothTest_slice hu X₀ i
    have hH := hC xA (slice u X₀ i) hfs
    -- entropy side
    have hE : condEnt (X := fun _ : Fin N => Torus d) (Qm G) (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal A xA =
        entropyExt (condRef (G.q i) (holePot G i xA)) (fun X => (slice u X₀ i X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hfs).pow_const 2).real_toNNReal.aemeasurable := by
      unfold condEnt
      refine (entropyExt_congr_measure hx _ _
        (((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.comp
          (e.symm.measurable.comp measurable_prodMk_left)).aemeasurable).trans ?_
      have hF : (fun y => (fun X => (u X ^ 2).toNNReal) (e.symm (xA, y))) =
          (fun Y => (slice u X₀ i Y ^ 2).toNNReal) ∘ (eB i) := by
        funext y
        simp only [Function.comp_apply, slice]
        rw [← hsl, MeasurableEquiv.symm_apply_apply]
      refine (entropyExt_congr_fun _ hF _
        (((measurable_of_isSmoothTest hfs).pow_const 2).real_toNNReal.comp
          (eB i).measurable).aemeasurable).trans ?_
      rw [← entropyExt_map_equiv (eB i) (Qm (GB G A xA)) _
        ((measurable_of_isSmoothTest hfs).pow_const 2).real_toNNReal.aemeasurable]
      exact entropyExt_congr_measure (by rw [hmap]) _ _ _
    -- energy side
    have hG2 : ∫ Y, ‖labeledGradient (slice u X₀ i) hfs Y‖ ^ 2 ∂condRef (G.q i) (holePot G i xA) =
        ∫ y, (g ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA := by
      rw [hx, ← hmap, integral_map_equiv]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply, hg]
      rw [norm_sq_labeledGradient_slice hu X₀ i, ← hsl, MeasurableEquiv.symm_apply_apply]
    -- the remainder
    have hmeasY : Measurable fun Y : Config d 1 => e.symm (xA, (eB i).symm Y) :=
      e.symm.measurable.comp (measurable_prodMk_left.comp (eB i).symm.measurable)
    have hΦY : ∀ Y : Config d 1, Φ (e.symm (xA, (eB i).symm Y)) =
        W (e.symm (xA, (eB i).symm Y)) *
          ∫ Z, (slice u X₀ i Y - slice u X₀ i Z) ^ 2 ∂condRef (G.q i) (holePot G i xA) := by
      intro Y
      simp only [hΦdef]
      rw [hκ xA, hsl Y]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      simp only [slice, Function.update_idem]
    have bsl : BM (slice u X₀ i) :=
      ⟨measurable_of_isSmoothTest hfs, exists_bound_of_isSmoothTest hfs⟩
    have i1 : Integrable (fun Y => W (e.symm (xA, (eB i).symm Y)) *
        (slice u X₀ i Y - ∫ Y', slice u X₀ i Y' ∂condRef (G.q i) (holePot G i xA)) ^ 2) (condRef (G.q i) (holePot G i xA)) :=
      ((hW.comp hmeasY).mul ((bsl.sub (BM.const _)).pow 2)).integrable
    have i2 : Integrable (fun Y => Φ (e.symm (xA, (eB i).symm Y))) (condRef (G.q i) (holePot G i xA)) :=
      (hΦ.comp hmeasY).integrable
    have hR : ∫ Y, W (e.symm (xA, (eB i).symm Y)) *
        (slice u X₀ i Y - ∫ Y', slice u X₀ i Y' ∂condRef (G.q i) (holePot G i xA)) ^ 2 ∂condRef (G.q i) (holePot G i xA) ≤
        ∫ y, (Φ ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA := by
      have h2 : ∫ y, (Φ ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA =
          ∫ Y, Φ (e.symm (xA, (eB i).symm Y)) ∂condRef (G.q i) (holePot G i xA) := by
        rw [hx, ← hmap, integral_map_equiv]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      rw [h2]
      refine integral_mono i1 i2 fun Y => ?_
      simp only
      rw [hΦY Y]
      exact mul_le_mul_of_nonneg_left
        (sq_sub_integral_le (memLp_two_of_isSmoothTest hfs (condRef (G.q i) (holePot G i xA))) _) (hW0 _)
    rw [hE]
    refine hH.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hG2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hk0)
  -- integrate
  have hφi := hgi.integral_condKernel
  have hψi := hΦi.integral_condKernel
  have hφ0 : ∀ xA, 0 ≤ C * ∫ y, (g ∘ e.symm) (xA, y)
      ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA +
        k * ∫ y, (Φ ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA :=
    fun xA => add_nonneg (mul_nonneg hC0 (integral_nonneg fun y => hg0 _))
      (mul_nonneg hk0 (integral_nonneg fun y => hΦ0 _))
  calc _ ≤ ∫⁻ xA, ENNReal.ofReal (C * ∫ y, (g ∘ e.symm) (xA, y)
        ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA +
        k * ∫ y, (Φ ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA)
        ∂(splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A).fst := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (∫ xA, (C * ∫ y, (g ∘ e.symm) (xA, y)
        ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA +
        k * ∫ y, (Φ ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA)
        ∂(splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A).fst) :=
      (ofReal_integral_eq_lintegral_ofReal ((hφi.const_mul C).add (hψi.const_mul k))
        (Eventually.of_forall hφ0)).symm
    _ = _ := by
      rw [integral_add (hφi.const_mul C) (hψi.const_mul k), integral_const_mul,
        integral_const_mul]
      congr 3
      · rw [Measure.integral_condKernel hgi, integral_map_equiv]
        simp only [Function.comp_apply, he, MeasurableEquiv.symm_apply_apply]
      · rw [Measure.integral_condKernel hΦi, integral_map_equiv]
        simp only [Function.comp_apply, he, MeasurableEquiv.symm_apply_apply]

end

end UniformLSI.Lib.Replace

end
