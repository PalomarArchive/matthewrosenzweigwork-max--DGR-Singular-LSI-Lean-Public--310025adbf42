module

public import Mathlib
public import UniformLSI.Lib.Sparse.Dyadic
public import UniformLSI.Lib.Sparse.Sums

/-!
# One dyadic annulus term of `prop:sparse-jumps`

The annulus form applied to the test `v = ℓ χ ψ (f(X) - f(X^{i→z}))` bounds
`λ ℓ^{-s} ∫ 1_ann ψ² J_i dP` by the integral of `1{supp} · cost`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap UniformLSI.Lib.Replace

noncomputable section

variable {d N : ℕ} {G : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}

theorem measurable_updY (i : Fin N) :
    Measurable fun p : Config d N × Config d 1 => Function.update p.1 i (p.2 0) := by
  have h2 : Measurable fun p : Config d N × Config d 1 => (p.1, p.2 0) :=
    measurable_fst.prodMk (measurable_snd.eval (a := (0 : Fin 1)))
  exact (measurable_update_pair i).comp h2

theorem bm_gsq {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) :
    BM (Function.uncurry fun (X : Config d N) (Y : Config d 1) =>
      (f X - f (Function.update X i (Y 0))) ^ 2) := by
  have h := SmoothTransfer.bm_of_isSmoothTest hf
  exact ((h.comp measurable_fst).sub (h.comp (measurable_updY i))).pow 2

theorem bm_blkU {f : Config d N → ℝ} (hf : IsSmoothTest f) (i j : Fin N) :
    BM fun p : Config d N × Config d 1 =>
      blk (labeledGradient f hf (Function.update p.1 i (p.2 0))) j :=
  (bm_blk_labeledGradient hf j).comp (measurable_updY i)

theorem bm_blkX {f : Config d N → ℝ} (hf : IsSmoothTest f) (j : Fin N) :
    BM fun p : Config d N × Config d 1 => blk (labeledGradient f hf p.1) j :=
  (bm_blk_labeledGradient hf j).comp measurable_fst

theorem bm_suppX (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    BM fun p : Config d N × Config d 1 => suppI p.1 i j b ℓ :=
  ⟨(measurable_suppI i j b ℓ).comp measurable_fst, 1, fun p => by
    rw [abs_of_nonneg (suppI_nonneg _ _ _ _ _)]; exact suppI_le_one _ _ _ _ _⟩

theorem bm_suppCost {f : Config d N → ℝ} (hf : IsSmoothTest f) (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    BM (Function.uncurry fun (X : Config d N) (Y : Config d 1) =>
      suppI X i j b ℓ * costL f hf i j ℓ X (Y 0)) := by
  have h := (bm_suppX i j b ℓ).mul ((bm_gsq hf i).add
    ((((bm_blkX hf i).add (bm_blkX hf j)).add (bm_blkU hf i j)).const_mul (ℓ ^ 2)))
  exact h

theorem bm_testV {f : Config d N → ℝ} (hf : IsSmoothTest f) (i j : Fin N) (b : ℕ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : BM (Function.uncurry (testV f i j b ℓ)) := by
  obtain ⟨M, hM⟩ := bdd_testV hℓ hf i j b
  exact ⟨measurable_testV hf i j b ℓ, M, fun p => hM p.1 p.2⟩

theorem bm_pgTest {f : Config d N → ℝ} (hf : IsSmoothTest f) {i j : Fin N} (hij : i ≠ j)
    (b : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (β : ℝ) :
    BM (Function.uncurry fun (X : Config d N) (Y : Config d 1) =>
      pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y +
        β * testV f i j b ℓ X Y ^ 2) := by
  obtain ⟨M, hM⟩ := bdd_pairGradSq_testV (b := b) hℓ hℓ2 hf hij
  have h1 : BM (Function.uncurry (pairGradSq (testV f i j b ℓ) i j
      (isSmoothTest_testV hℓ hf hij))) :=
    ⟨measurable_pairGradSq (measurable_testV hf i j b ℓ) i j _, M, fun p => by
      have h0 : 0 ≤ pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) p.1 p.2 := by
        rw [pairGradSq]; exact sq_nonneg _
      change |pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) p.1 p.2| ≤ M
      rw [abs_of_nonneg h0]; exact hM p.1 p.2⟩
  have h2 := ((bm_testV hf i j b hℓ).pow 2).const_mul β
  exact h1.add h2

theorem measurableSet_pairAnnulus (i j : Fin N) (ℓ : ℝ) :
    MeasurableSet (pairAnnulus (d := d) i j ℓ) := by
  have hc : Measurable fun X : Config d N => torusDist (X i - X j) :=
    (continuous_torusDist.comp ((continuous_apply i).sub (continuous_apply j))).measurable
  exact (measurableSet_le measurable_const hc).inter (measurableSet_lt hc measurable_const)

theorem rpow_ann {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (-(d : ℝ)) * ℓ ^ 2 = (ℓ ^ 2) ^ (-(((d : ℝ) - 2) / 2)) := by
  rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ, ← Real.rpow_mul hℓ.le]
  congr 1
  push_cast
  ring

/-- The annulus form applied to the test function. -/
theorem triple_le (hs : Std G β q qp) {Bp : ℝ} (hβB : β ≤ Bp) {f : Config d N → ℝ}
    (hf : IsSmoothTest f) {i j : Fin N} (hij : i ≠ j) (b : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓ2 : ℓ ≤ 1 / 2) {CA : ℝ} (hCA : 0 ≤ CA)
    (hPA : β / N * ℓ ^ (-(d : ℝ)) *
        ∫ X, (pairAnnulus i j ℓ).indicator
          (fun X => ∫ Y, testV f i j b ℓ X Y ^ 2 ∂siteCond G β q X i) X ∂repLaw G β q ≤
      CA * ∫ X, ∫ Y, (pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y +
        β * testV f i j b ℓ X Y ^ 2) ∂siteCond G β q X i ∂repLaw G β q) :
    β / N * (ℓ ^ 2) ^ (-(((d : ℝ) - 2) / 2)) *
        ∫ X, annI i j ℓ X * psiF X i j b ℓ (X i) ^ 2 * jumpInner G β q f i X ∂repLaw G β q ≤
      CA * (Kt d + Bp) * SI G β q i (fun X Y => suppI X i j b ℓ * costL f hf i j ℓ X (Y 0)) := by
  classical
  have hβ := hs.β0
  have hpt : ∀ X, (pairAnnulus i j ℓ).indicator
      (fun X => ∫ Y, testV f i j b ℓ X Y ^ 2 ∂siteCond G β q X i) X =
      ℓ ^ 2 * (annI i j ℓ X * psiF X i j b ℓ (X i) ^ 2 * jumpInner G β q f i X) := by
    intro X
    unfold annI
    by_cases hX : X ∈ pairAnnulus i j ℓ
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX]
      simp_rw [testV_sq_ann hℓ (by linarith) hX]
      rw [integral_const_mul, integral_const_mul, jumpInner]
      ring
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX]
      ring
  have hL : ∫ X, (pairAnnulus i j ℓ).indicator
      (fun X => ∫ Y, testV f i j b ℓ X Y ^ 2 ∂siteCond G β q X i) X ∂repLaw G β q =
      ℓ ^ 2 * ∫ X, annI i j ℓ X * psiF X i j b ℓ (X i) ^ 2 * jumpInner G β q f i X
        ∂repLaw G β q := by
    simp_rw [hpt]; rw [integral_const_mul]
  rw [hL] at hPA
  rw [← rpow_ann hℓ]
  have hR : SI G β q i (fun X Y =>
      pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y +
        β * testV f i j b ℓ X Y ^ 2) ≤
      SI G β q i (fun X Y => (Kt d + Bp) * (suppI X i j b ℓ * costL f hf i j ℓ X (Y 0))) := by
    refine SI_mono hs i (bm_pgTest hf hij b hℓ hℓ2 β) ((bm_suppCost hf i j b ℓ).const_mul _)
      fun X Y => ?_
    have h1 := pairGradSq_testV_le (b := b) hℓ hℓ2 hf hij X Y
    have h2 := testV_sq_le (f := f) (i := i) (j := j) (b := b) hℓ hℓ2 X Y
    have hs0 := suppI_nonneg X i j b ℓ
    have hc0 := costL_nonneg f hf i j ℓ X (Y 0)
    have hg : ℓ ^ 2 * (f X - f (Function.update X i (Y 0))) ^ 2 ≤ costL f hf i j ℓ X (Y 0) := by
      unfold costL
      have := blk_nonneg (labeledGradient f hf X) i
      have := blk_nonneg (labeledGradient f hf X) j
      have := blk_nonneg (labeledGradient f hf (Function.update X i (Y 0))) j
      have hl1 : ℓ ^ 2 ≤ 1 := by nlinarith
      have := sq_nonneg (f X - f (Function.update X i (Y 0)))
      nlinarith [mul_le_mul_of_nonneg_right hl1 this]
    have h3 : β * testV f i j b ℓ X Y ^ 2 ≤ Bp * (suppI X i j b ℓ * costL f hf i j ℓ X (Y 0)) :=
      calc β * testV f i j b ℓ X Y ^ 2
          ≤ β * (suppI X i j b ℓ * (ℓ ^ 2 * (f X - f (Function.update X i (Y 0))) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hβ
        _ ≤ β * (suppI X i j b ℓ * costL f hf i j ℓ X (Y 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hs0) hβ
        _ ≤ Bp * (suppI X i j b ℓ * costL f hf i j ℓ X (Y 0)) :=
            mul_le_mul_of_nonneg_right hβB (mul_nonneg hs0 hc0)
    nlinarith
  rw [SI_const_mul] at hR
  have hCA' : CA * SI G β q i (fun X Y =>
      pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y +
        β * testV f i j b ℓ X Y ^ 2) ≤
      CA * ((Kt d + Bp) * SI G β q i (fun X Y => suppI X i j b ℓ * costL f hf i j ℓ X (Y 0))) :=
    mul_le_mul_of_nonneg_left hR hCA
  calc β / N * (ℓ ^ (-(d : ℝ)) * ℓ ^ 2) *
        ∫ X, annI i j ℓ X * psiF X i j b ℓ (X i) ^ 2 * jumpInner G β q f i X ∂repLaw G β q
      = β / N * ℓ ^ (-(d : ℝ)) * (ℓ ^ 2 *
        ∫ X, annI i j ℓ X * psiF X i j b ℓ (X i) ^ 2 * jumpInner G β q f i X
          ∂repLaw G β q) := by ring
    _ ≤ _ := hPA
    _ ≤ _ := hCA'
    _ = _ := by ring

end

end UniformLSI.Lib.Sparse
