module

public import Mathlib
public import UniformLSI.Lib.Sparse.Terms

/-!
# The annulus terms summed over labels and scales
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap UniformLSI.Lib.Replace

noncomputable section

variable {d N : ℕ} {G : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}

theorem bm_uncurry {F : Config d N → Config d 1 → ℝ}
    (h : BM fun p : Config d N × Config d 1 => F p.1 p.2) : BM (Function.uncurry F) := by
  rw [Function.uncurry_def]; exact h

/-- `∑_{j ≠ i} ∑_k 1{supp} ℓ_k² |∇_j f|²` at `X`. -/
def T3f (f : Config d N → ℝ) (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ)
    (K : Finset ℕ) (X : Config d N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
    suppI X i j b (dyad L k) * dyad L k ^ 2 * blk (labeledGradient f hf X) j

theorem bm_T3f {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ)
    (K : Finset ℕ) : BM (T3f f hf i b L K) := by
  have h : BM fun X : Config d N => ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
      suppI X i j b (dyad L k) * dyad L k ^ 2 * blk (labeledGradient f hf X) j := by
    refine BM.sum _ fun j _ => BM.sum _ fun k _ => ?_
    have h1 : BM fun X : Config d N => suppI X i j b (dyad L k) :=
      ⟨measurable_suppI i j b _, 1, fun X => by
        rw [abs_of_nonneg (suppI_nonneg _ _ _ _ _)]; exact suppI_le_one _ _ _ _ _⟩
    exact (h1.mul (BM.const _)).mul (bm_blk_labeledGradient hf j)
  exact h

/-- The cost summed over `j, k` at label `i`. -/
def costSum (f : Config d N → ℝ) (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ)
    (K : Finset ℕ) (X : Config d N) (Y : Config d 1) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
    suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X (Y 0)

theorem bm_costSum {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ)
    (K : Finset ℕ) : BM (Function.uncurry (costSum f hf i b L K)) := by
  refine bm_uncurry ?_
  have h : BM fun p : Config d N × Config d 1 => ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
      suppI p.1 i j b (dyad L k) * costL f hf i j (dyad L k) p.1 (p.2 0) :=
    BM.sum _ fun j _ => BM.sum _ fun k _ => bm_suppCost hf i j b (dyad L k)
  exact h

theorem cost_split' {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) {L : ℝ}
    (hL : 0 < L) (K : Finset ℕ) (X : Config d N) (Y : Config d 1) :
    costSum f hf i b L K X Y ≤
      3 * b * (f X - f (Function.update X i (Y 0))) ^ 2 +
        3 * b * L ^ 2 * blk (labeledGradient f hf X) i + T3f f hf i b L K X +
        phiT f hf i b L K X (Function.update X i (Y 0)) :=
  cost_split hf X i b hL K (Y 0)

theorem SI_cost_le (hs : Std G β q qp) {i : Fin N} {c0 : ℝ}
    (hZ : ∀ X, Real.exp (-c0) ≤ siteZ G β q X i) {f : Config d N → ℝ} (hf : IsSmoothTest f)
    (b : ℕ) {L : ℝ} (hL : 0 < L) (K : Finset ℕ) :
    SI G β q i (costSum f hf i b L K) ≤
      3 * b * ∫ X, jumpInner G β q f i X ∂repLaw G β q +
        3 * b * L ^ 2 * ∫ X, blk (labeledGradient f hf X) i ∂repLaw G β q +
        ∫ X, T3f f hf i b L K X ∂repLaw G β q +
        Real.exp c0 * (qp * 6 ^ d * ∑ k ∈ K, dyad L k ^ (d + 2)) *
          ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q := by
  set A : Config d N → Config d 1 → ℝ := fun X Y =>
    3 * b * (f X - f (Function.update X i (Y 0))) ^ 2 with hA
  set B : Config d N → Config d 1 → ℝ := fun X _ =>
    3 * b * L ^ 2 * blk (labeledGradient f hf X) i with hB
  set C : Config d N → Config d 1 → ℝ := fun X _ => T3f f hf i b L K X with hC
  set D : Config d N → Config d 1 → ℝ := fun X Y =>
    phiT f hf i b L K X (Function.update X i (Y 0)) with hD
  have hfb := SmoothTransfer.bm_of_isSmoothTest hf
  have pA : BM fun p : Config d N × Config d 1 =>
      3 * b * (f p.1 - f (Function.update p.1 i (p.2 0))) ^ 2 :=
    (((hfb.comp measurable_fst).sub (hfb.comp (measurable_updY i))).pow 2).const_mul _
  have pB : BM fun p : Config d N × Config d 1 =>
      3 * b * L ^ 2 * blk (labeledGradient f hf p.1) i :=
    ((bm_blk_labeledGradient hf i).comp measurable_fst).const_mul _
  have pC : BM fun p : Config d N × Config d 1 => T3f f hf i b L K p.1 :=
    (bm_T3f hf i b L K).comp measurable_fst
  have hφ : Measurable fun p : Config d N × Config d 1 =>
      (p.1, Function.update p.1 i (p.2 0)) := measurable_fst.prodMk (measurable_updY i)
  have pD := (bm_phiT hf i b L K).comp hφ
  have bA : BM (Function.uncurry A) := bm_uncurry pA
  have bB : BM (Function.uncurry B) := bm_uncurry pB
  have bC : BM (Function.uncurry C) := bm_uncurry pC
  have bD : BM (Function.uncurry D) := bm_uncurry pD
  have bAB : BM (Function.uncurry fun X Y => A X Y + B X Y) := bm_uncurry (pA.add pB)
  have bABC : BM (Function.uncurry fun X Y => A X Y + B X Y + C X Y) :=
    bm_uncurry ((pA.add pB).add pC)
  have bAll : BM (Function.uncurry fun X Y => A X Y + B X Y + C X Y + D X Y) :=
    bm_uncurry (((pA.add pB).add pC).add pD)
  have h1 : SI G β q i (costSum f hf i b L K) ≤
      SI G β q i (fun X Y => A X Y + B X Y + C X Y + D X Y) :=
    SI_mono hs i (bm_costSum hf i b L K) bAll fun X Y => cost_split' hf i b hL K X Y
  have e1 := SI_add hs i bABC bD
  have e2 := SI_add hs i bAB bC
  have e3 := SI_add hs i bA bB
  have eA : SI G β q i A = 3 * b * ∫ X, jumpInner G β q f i X ∂repLaw G β q := by
    rw [hA, SI_const_mul]; rfl
  have eB : SI G β q i B = 3 * b * L ^ 2 * ∫ X, blk (labeledGradient f hf X) i ∂repLaw G β q := by
    rw [hB, SI_of_X hs i, integral_const_mul]
  have eC : SI G β q i C = ∫ X, T3f f hf i b L K X ∂repLaw G β q := SI_of_X hs i _
  have hD4 : SI G β q i D ≤ Real.exp c0 * (qp * 6 ^ d * ∑ k ∈ K, dyad L k ^ (d + 2)) *
      ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q := T4_le hs hZ hf b hL K
  rw [e1, e2, e3, eA, eB, eC] at h1
  linarith

theorem bm_annI (i j : Fin N) (ℓ : ℝ) : BM (annI (d := d) i j ℓ) := by
  classical
  refine ⟨?_, 1, fun X => ?_⟩
  · unfold annI
    exact measurable_const.indicator (measurableSet_pairAnnulus i j ℓ)
  · rw [abs_of_nonneg (annI_nonneg _ _ _ _)]; exact annI_le_one _ _ _ _

theorem bm_psiC (i j : Fin N) (b : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    BM fun X : Config d N => psiF X i j b ℓ (X i) :=
  ⟨measurable_psiC i j b ℓ, 1, fun X => by
    rw [abs_of_nonneg (psiF_nonneg hℓ _ _ _ _ _)]; exact psiF_le_one hℓ _ _ _ _ _⟩

/-- The dyadic annulus terms at label `i`. -/
theorem mTerm_int_le (hs : Std G β q qp) {Bp : ℝ} (hβB : β ≤ Bp) {f : Config d N → ℝ}
    (hf : IsSmoothTest f) (b : ℕ) {L : ℝ} (hL : 0 < L) (hL2 : L ≤ 1 / 2) (K : Finset ℕ)
    {Cp CA : ℝ} (hCp : 0 ≤ Cp) (hCA : 0 ≤ CA) (i : Fin N)
    (hPA : ∀ k ∈ K, ∀ j (hij : i ≠ j), β / N * dyad L k ^ (-(d : ℝ)) *
        ∫ X, (pairAnnulus i j (dyad L k)).indicator
          (fun X => ∫ Y, testV f i j b (dyad L k) X Y ^ 2 ∂siteCond G β q X i) X
            ∂repLaw G β q ≤
      CA * ∫ X, ∫ Y, (pairGradSq (testV f i j b (dyad L k)) i j
        (isSmoothTest_testV (dyad_pos hL k) hf hij) X Y +
        β * testV f i j b (dyad L k) X Y ^ 2) ∂siteCond G β q X i ∂repLaw G β q) :
    ∫ X, mTerm (β / N) Cp (((d : ℝ) - 2) / 2) L b K i X * jumpInner G β q f i X
        ∂repLaw G β q ≤
      Cp * (CA * (Kt d + Bp)) * SI G β q i (costSum f hf i b L K) := by
  have := hs.isProb
  set σ : ℝ := ((d : ℝ) - 2) / 2
  have hJ := bm_jumpInner hs (SmoothTransfer.bm_of_isSmoothTest hf) i
  have hterm : ∀ j k, BM fun X : Config d N =>
      Cp * (β / N * (dyad L k ^ 2) ^ (-σ) * (annI i j (dyad L k) X *
        psiF X i j b (dyad L k) (X i) ^ 2 * jumpInner G β q f i X)) := fun j k =>
    ((((bm_annI i j _).mul ((bm_psiC i j b (dyad_pos hL k)).pow 2)).mul hJ).const_mul _).const_mul _
  have e : ∀ X, mTerm (β / N) Cp σ L b K i X * jumpInner G β q f i X =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, Cp * (β / N * (dyad L k ^ 2) ^ (-σ) *
        (annI i j (dyad L k) X * psiF X i j b (dyad L k) (X i) ^ 2 *
          jumpInner G β q f i X)) := by
    intro X
    unfold mTerm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => (BM.sum _ fun k _ => hterm j k).integrable]
  have e2 : ∀ j, ∫ X, ∑ k ∈ K, Cp * (β / N * (dyad L k ^ 2) ^ (-σ) *
        (annI i j (dyad L k) X * psiF X i j b (dyad L k) (X i) ^ 2 *
          jumpInner G β q f i X)) ∂repLaw G β q =
      ∑ k ∈ K, Cp * (β / N * (dyad L k ^ 2) ^ (-σ) * ∫ X, annI i j (dyad L k) X *
        psiF X i j b (dyad L k) (X i) ^ 2 * jumpInner G β q f i X ∂repLaw G β q) := by
    intro j
    rw [integral_finsetSum _ fun k _ => (hterm j k).integrable]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_const_mul]
  simp_rw [e2]
  have hsum : SI G β q i (costSum f hf i b L K) = ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
      SI G β q i (fun X Y => suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X (Y 0)) := by
    have h1 := SI_sum hs i (Finset.univ.erase i) (F := fun j X Y => ∑ k ∈ K,
      suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X (Y 0)) fun j _ =>
        bm_uncurry (BM.sum _ fun k _ => bm_suppCost hf i j b (dyad L k))
    rw [show costSum f hf i b L K = fun X Y => ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
      suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X (Y 0) from rfl, h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact SI_sum hs i K (F := fun k X Y =>
      suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X (Y 0)) fun k _ =>
        bm_suppCost hf i j b (dyad L k)
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hij : i ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
  have ht := triple_le hs hβB hf hij b (dyad_pos hL k) ((dyad_le hL k).trans hL2) hCA
    (hPA k hk j hij)
  calc Cp * (β / N * (dyad L k ^ 2) ^ (-σ) * ∫ X, annI i j (dyad L k) X *
        psiF X i j b (dyad L k) (X i) ^ 2 * jumpInner G β q f i X ∂repLaw G β q)
      ≤ Cp * (CA * (Kt d + Bp) * SI G β q i
          (fun X Y => suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X (Y 0))) :=
        mul_le_mul_of_nonneg_left ht hCp
    _ = _ := by ring

end

end UniformLSI.Lib.Sparse
