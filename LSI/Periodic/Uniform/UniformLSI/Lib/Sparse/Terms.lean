module

public import Mathlib
public import UniformLSI.Lib.Sparse.Triple

/-!
# The four cost terms of `prop:sparse-jumps`

Pointwise splitting of `∑_{j,k} 1{supp} · cost`, and the exchange bound for the term evaluated
at the resampled configuration `X^{i→z}`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap UniformLSI.Lib.Replace

noncomputable section

variable {d N : ℕ} {G : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}

theorem cost_split {f : Config d N → ℝ} (hf : IsSmoothTest f) (X : Config d N) (i : Fin N)
    (b : ℕ) {L : ℝ} (hL : 0 < L) (K : Finset ℕ) (z : Torus d) :
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X z ≤
      3 * b * (f X - f (Function.update X i z)) ^ 2 +
        3 * b * L ^ 2 * blk (labeledGradient f hf X) i +
        ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
          suppI X i j b (dyad L k) * dyad L k ^ 2 * blk (labeledGradient f hf X) j +
        ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) * dyad L k ^ 2 *
          blk (labeledGradient f hf (Function.update X i z)) j := by
  set g2 := (f X - f (Function.update X i z)) ^ 2
  set bi := blk (labeledGradient f hf X) i
  have hS := sum_suppI_jk_le X i b hL K
  have e : ∀ j k, suppI X i j b (dyad L k) * costL f hf i j (dyad L k) X z =
      suppI X i j b (dyad L k) * g2 + suppI X i j b (dyad L k) * dyad L k ^ 2 * bi +
      suppI X i j b (dyad L k) * dyad L k ^ 2 * blk (labeledGradient f hf X) j +
      suppI X i j b (dyad L k) * dyad L k ^ 2 *
        blk (labeledGradient f hf (Function.update X i z)) j := by
    intro j k; unfold costL; ring
  simp_rw [e, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) * g2 ≤ 3 * b * g2 := by
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hS (sq_nonneg _)
  have h2 : ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) * dyad L k ^ 2 * bi ≤
      3 * b * L ^ 2 * bi := by
    have hb := blk_nonneg (labeledGradient f hf X) i
    calc ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) * dyad L k ^ 2 * bi
        ≤ ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) * (L ^ 2 * bi) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hb)
              (suppI_nonneg _ _ _ _ _)
            have := dyad_le hL k; have := dyad_pos hL k
            nlinarith
      _ = (∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k)) * (L ^ 2 * bi) := by
          simp_rw [Finset.sum_mul]
      _ ≤ 3 * b * (L ^ 2 * bi) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = 3 * b * L ^ 2 * bi := by ring
  linarith

/-- The integrand of the resampled-gradient term. -/
def phiT (f : Config d N → ℝ) (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ) (K : Finset ℕ)
    (X X' : Config d N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
    suppI X i j b (dyad L k) * dyad L k ^ 2 * blk (labeledGradient f hf X') j

theorem phiT_nonneg {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ)
    (K : Finset ℕ) (X X' : Config d N) : 0 ≤ phiT f hf i b L K X X' :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (suppI_nonneg _ _ _ _ _) (sq_nonneg _)) (blk_nonneg _ _)

theorem bm_phiT {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ)
    (K : Finset ℕ) : BM fun p : Config d N × Config d N => phiT f hf i b L K p.1 p.2 := by
  have h : BM fun p : Config d N × Config d N => ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
      suppI p.1 i j b (dyad L k) * dyad L k ^ 2 * blk (labeledGradient f hf p.2) j := by
    refine BM.sum _ fun j _ => BM.sum _ fun k _ => ?_
    have h1 : BM fun p : Config d N × Config d N => suppI p.1 i j b (dyad L k) :=
      ⟨(measurable_suppI i j b _).comp measurable_fst, 1, fun p => by
        rw [abs_of_nonneg (suppI_nonneg _ _ _ _ _)]; exact suppI_le_one _ _ _ _ _⟩
    exact (h1.mul (BM.const _)).mul ((bm_blk_labeledGradient hf j).comp measurable_snd)
  exact h

theorem bm_gradSq {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    BM fun X : Config d N => ‖labeledGradient f hf X‖ ^ 2 := by
  have e : (fun X => ‖labeledGradient f hf X‖ ^ 2) =
      fun X => ∑ j, blk (labeledGradient f hf X) j :=
    funext fun X => norm_sq_eq_sum_blk _
  rw [e]; exact BM.sum _ fun j _ => bm_blk_labeledGradient hf j

theorem integral_ind_le (y : Torus d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ z, (if torusDist (y - z) ≤ 3 * ℓ then (1 : ℝ) else 0) ∂torusHaar d ≤ 6 ^ d * ℓ ^ d := by
  have := integral_ball_le y (ρ := 3 * ℓ) (by positivity)
  calc _ ≤ (2 * (3 * ℓ)) ^ d := this
    _ = 6 ^ d * ℓ ^ d := by rw [← mul_assoc, mul_pow]; norm_num

theorem bm_ind (y : Torus d) (ρ : ℝ) :
    BM fun z : Torus d => (if torusDist (y - z) ≤ ρ then (1 : ℝ) else 0) :=
  ⟨Measurable.ite (measurableSet_le (continuous_torusDist.measurable.comp
      (measurable_const.sub measurable_id)) measurable_const) measurable_const measurable_const,
    1, fun z => by
      change |(if torusDist (y - z) ≤ ρ then (1 : ℝ) else 0)| ≤ 1
      split_ifs <;> norm_num⟩

theorem bm_sWphi (hs : Std G β q qp) {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N)
    (b : ℕ) (L : ℝ) (K : Finset ℕ) :
    BM fun p : Config d N × Torus d =>
      siteWeight G β q p.1 i p.2 * phiT f hf i b L K (Function.update p.1 i p.2) p.1 := by
  have h1 := bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i
  have hφ : Measurable fun p : Config d N × Torus d => (Function.update p.1 i p.2, p.1) :=
    (measurable_update_pair i).prodMk measurable_fst
  have h2 := (bm_phiT hf i b L K).comp hφ
  exact h1.mul h2

theorem bm_phiT' {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) (b : ℕ) (L : ℝ)
    (K : Finset ℕ) : BM (Function.uncurry (phiT f hf i b L K)) := by
  rw [Function.uncurry_def]; exact bm_phiT hf i b L K

/-- Pointwise form of the exchange bound. -/
theorem T4_pt (hs : Std G β q qp) {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N)
    (b : ℕ) {L : ℝ} (hL : 0 < L) (K : Finset ℕ) (X : Config d N) :
    ∫ z, siteWeight G β q X i z * phiT f hf i b L K (Function.update X i z) X ∂torusHaar d ≤
      qp * 6 ^ d * (∑ k ∈ K, dyad L k ^ (d + 2)) * ‖labeledGradient f hf X‖ ^ 2 := by
  have hq0 : 0 ≤ qp := (hs.q0 i (X i)).trans (hs.qle i (X i))
  set a : Fin N → ℕ → ℝ := fun j k => qp * (dyad L k ^ 2 * blk (labeledGradient f hf X) j)
    with ha
  have ha0 : ∀ j k, 0 ≤ a j k := fun j k =>
    mul_nonneg hq0 (mul_nonneg (sq_nonneg _) (blk_nonneg _ _))
  have hpt : ∀ z, siteWeight G β q X i z * phiT f hf i b L K (Function.update X i z) X ≤
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
        a j k * (if torusDist (X j - z) ≤ 3 * dyad L k then (1 : ℝ) else 0) := by
    intro z
    have hw0 := siteWeight_nonneg (g := G) (β := β) hs.q0 X i z
    have hwq : siteWeight G β q X i z ≤ qp :=
      (siteWeight_le hs.g0 hs.β0 hs.q0 X i z).trans (hs.qle i z)
    unfold phiT
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hij : i ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
    have hsu := suppI_update_le X hij b (dyad L k) z
    have hA : 0 ≤ dyad L k ^ 2 * blk (labeledGradient f hf X) j :=
      mul_nonneg (sq_nonneg _) (blk_nonneg _ _)
    have hs0 := suppI_nonneg (Function.update X i z) i j b (dyad L k)
    calc siteWeight G β q X i z * (suppI (Function.update X i z) i j b (dyad L k) *
          dyad L k ^ 2 * blk (labeledGradient f hf X) j)
        = siteWeight G β q X i z * suppI (Function.update X i z) i j b (dyad L k) *
          (dyad L k ^ 2 * blk (labeledGradient f hf X) j) := by ring
      _ ≤ qp * (if torusDist (X j - z) ≤ 3 * dyad L k then (1 : ℝ) else 0) *
            (dyad L k ^ 2 * blk (labeledGradient f hf X) j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hwq hsu hs0 (hw0.trans hwq)) hA
      _ = _ := by simp only [ha]; ring
  have hint : ∀ j k, Integrable (fun z => a j k *
      (if torusDist (X j - z) ≤ 3 * dyad L k then (1 : ℝ) else 0)) (torusHaar d) :=
    fun j k => ((bm_ind (X j) (3 * dyad L k)).const_mul (a j k)).integrable
  have hzint : Integrable (fun z => siteWeight G β q X i z *
      phiT f hf i b L K (Function.update X i z) X) (torusHaar d) := by
    exact ((bm_sWphi hs hf i b L K).comp (measurable_prodMk_left (x := X))).integrable
  calc ∫ z, siteWeight G β q X i z * phiT f hf i b L K (Function.update X i z) X ∂torusHaar d
      ≤ ∫ z, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
          a j k * (if torusDist (X j - z) ≤ 3 * dyad L k then (1 : ℝ) else 0) ∂torusHaar d :=
        integral_mono hzint (integrable_finsetSum _ fun j _ => integrable_finsetSum _
          fun k _ => hint j k) hpt
    _ = ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, a j k *
          ∫ z, (if torusDist (X j - z) ≤ 3 * dyad L k then (1 : ℝ) else 0) ∂torusHaar d := by
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun k _ => hint j k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, a j k * (6 ^ d * dyad L k ^ d) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (integral_ind_le (X j) (dyad_pos hL k)) (ha0 j k)
    _ = ∑ j ∈ Finset.univ.erase i, (qp * 6 ^ d * ∑ k ∈ K, dyad L k ^ (d + 2)) *
          blk (labeledGradient f hf X) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [ha]; ring
    _ ≤ ∑ j, (qp * 6 ^ d * ∑ k ∈ K, dyad L k ^ (d + 2)) * blk (labeledGradient f hf X) j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg hq0 (by positivity)) (Finset.sum_nonneg fun k _ =>
            pow_nonneg (dyad_pos hL k).le _)) (blk_nonneg _ _)
    _ = _ := by rw [← Finset.mul_sum, norm_sq_eq_sum_blk]

/-- The resampled-gradient term, after exchanging `x_i` and `z`. -/
theorem T4_le (hs : Std G β q qp) {i : Fin N} {c0 : ℝ}
    (hZ : ∀ X, Real.exp (-c0) ≤ siteZ G β q X i)
    {f : Config d N → ℝ} (hf : IsSmoothTest f) (b : ℕ) {L : ℝ} (hL : 0 < L) (K : Finset ℕ) :
    SI G β q i (fun X Y => phiT f hf i b L K X (Function.update X i (Y 0))) ≤
      Real.exp c0 * (qp * 6 ^ d * ∑ k ∈ K, dyad L k ^ (d + 2)) *
        ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q := by
  have := hs.isProb
  refine (SI_swap_le hs i hZ (bm_phiT' hf i b L K) (phiT_nonneg hf i b L K)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← integral_const_mul]
  have hin := (bm_sWphi hs hf i b L K).integral_right (ν := torusHaar d)
  exact integral_mono hin.integrable ((bm_gradSq hf).const_mul _).integrable
    fun X => T4_pt hs hf i b hL K X

end

end UniformLSI.Lib.Sparse
