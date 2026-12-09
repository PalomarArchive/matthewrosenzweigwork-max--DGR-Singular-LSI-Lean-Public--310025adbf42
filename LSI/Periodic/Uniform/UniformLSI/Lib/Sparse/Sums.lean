module

public import Mathlib
public import UniformLSI.Lib.Sparse.Annulus

/-!
# Integrals against `μ_i = P(dX) ν_i^X(dY)`

Linearity, monotonicity and the exchange of `x_i` and `z` for the iterated integral
`SI i F = ∫∫ F(X, Y) ν_i^X(dY) P(dX)` of bounded measurable integrands.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ} {g : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}

/-- `∫∫ F(X, Y) ν_i^X(dY) P(dX)`. -/
def SI (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i : Fin N)
    (F : Config d N → Config d 1 → ℝ) : ℝ :=
  ∫ X, ∫ Y, F X Y ∂siteCond g β q X i ∂repLaw g β q

theorem siteCond_isProb (hs : Std g β q qp) (X : Config d N) (i : Fin N) :
    IsProbabilityMeasure (siteCond g β q X i) := by
  have h := integral_siteCond' hs X i (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [integral_const, smul_eq_mul, mul_one] at h
  have hZ := hs.siteZ_pos X i
  rw [show (∫ z, siteWeight g β q X i z ∂torusHaar d) = siteZ g β q X i from rfl,
    div_self hZ.ne'] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h⟩

theorem bm_slice {F : Config d N → Config d 1 → ℝ} (hF : BM (Function.uncurry F))
    (X : Config d N) : BM (F X) := by
  have h := hF.comp (measurable_prodMk_left (x := X))
  exact h

theorem bm_inner (hs : Std g β q qp) (i : Fin N) {F : Config d N → Config d 1 → ℝ}
    (hF : BM (Function.uncurry F)) : BM fun X => ∫ Y, F X Y ∂siteCond g β q X i := by
  have hconst : Measurable fun p : Config d N × Torus d => (p.1, (fun _ => p.2 : Config d 1)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)
  have hFz : BM fun p : Config d N × Torus d => F p.1 (fun _ => p.2) := hF.comp hconst
  have hin : BM fun p : Config d N × Torus d =>
      siteWeight g β q p.1 i p.2 * F p.1 (fun _ => p.2) :=
    (bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i).mul hFz
  obtain ⟨M, -, hM⟩ := hF.exists_bound
  have e : (fun X => ∫ Y, F X Y ∂siteCond g β q X i) = fun X =>
      (∫ z, siteWeight g β q X i z * F X (fun _ => z) ∂torusHaar d) / siteZ g β q X i :=
    funext fun X => integral_siteCond' hs X i (F X)
  refine ⟨?_, M, fun X => ?_⟩
  · rw [e]; exact hin.integral_right.1.div (hs.bm_siteZ i).1
  · have := siteCond_isProb hs X i
    have hb := (bm_slice hF X)
    calc |∫ Y, F X Y ∂siteCond g β q X i| ≤ ∫ Y, |F X Y| ∂siteCond g β q X i := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans (le_of_eq (by simp [Real.norm_eq_abs]))
      _ ≤ ∫ _Y, M ∂siteCond g β q X i :=
          integral_mono hb.integrable.abs (integrable_const M) fun Y => hM (X, Y)
      _ = M := by simp

theorem SI_add (hs : Std g β q qp) (i : Fin N) {F G : Config d N → Config d 1 → ℝ}
    (hF : BM (Function.uncurry F)) (hG : BM (Function.uncurry G)) :
    SI g β q i (fun X Y => F X Y + G X Y) = SI g β q i F + SI g β q i G := by
  have := hs.isProb
  unfold SI
  rw [← integral_add (bm_inner hs i hF).integrable (bm_inner hs i hG).integrable]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have := siteCond_isProb hs X i
  exact integral_add (bm_slice hF X).integrable (bm_slice hG X).integrable

theorem SI_const_mul (i : Fin N) (c : ℝ) (F : Config d N → Config d 1 → ℝ) :
    SI g β q i (fun X Y => c * F X Y) = c * SI g β q i F := by
  unfold SI
  simp_rw [integral_const_mul]

theorem SI_sum (hs : Std g β q qp) (i : Fin N) {ι : Type*} (s : Finset ι)
    {F : ι → Config d N → Config d 1 → ℝ} (hF : ∀ k ∈ s, BM (Function.uncurry (F k))) :
    SI g β q i (fun X Y => ∑ k ∈ s, F k X Y) = ∑ k ∈ s, SI g β q i (F k) := by
  have := hs.isProb
  unfold SI
  rw [← integral_finsetSum s fun k hk => (bm_inner hs i (hF k hk)).integrable]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have := siteCond_isProb hs X i
  exact integral_finsetSum s fun k hk => (bm_slice (hF k hk) X).integrable

theorem SI_mono (hs : Std g β q qp) (i : Fin N) {F G : Config d N → Config d 1 → ℝ}
    (hF : BM (Function.uncurry F)) (hG : BM (Function.uncurry G)) (h : ∀ X Y, F X Y ≤ G X Y) :
    SI g β q i F ≤ SI g β q i G := by
  have := hs.isProb
  unfold SI
  refine integral_mono (bm_inner hs i hF).integrable (bm_inner hs i hG).integrable fun X => ?_
  have := siteCond_isProb hs X i
  exact integral_mono (bm_slice hF X).integrable (bm_slice hG X).integrable (h X)

theorem SI_nonneg (i : Fin N) {F : Config d N → Config d 1 → ℝ} (h : ∀ X Y, 0 ≤ F X Y) :
    0 ≤ SI g β q i F :=
  integral_nonneg fun X => integral_nonneg fun Y => h X Y

theorem SI_of_X (hs : Std g β q qp) (i : Fin N) (h : Config d N → ℝ) :
    SI g β q i (fun X _ => h X) = ∫ X, h X ∂repLaw g β q := by
  unfold SI
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have := siteCond_isProb hs X i
  simp

/-- Exchange of `x_i` and `z` (detailed balance), with the loss `e^{c₀}` from `siteZ ≥ e^{-c₀}`. -/
theorem SI_swap_le (hs : Std g β q qp) (i : Fin N) {c0 : ℝ}
    (hZ : ∀ X, Real.exp (-c0) ≤ siteZ g β q X i) {Φ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) (hΦ0 : ∀ X X', 0 ≤ Φ X X') :
    SI g β q i (fun X Y => Φ X (Function.update X i (Y 0))) ≤
      Real.exp c0 * ∫ X, ∫ z, siteWeight g β q X i z * Φ (Function.update X i z) X
        ∂torusHaar d ∂repLaw g β q := by
  have := hs.isProb
  have hΦ' : BM (Function.uncurry fun X X' : Config d N => Φ X' X) := hΦ.comp measurable_swap
  have hsw := siteInt_swap hs i hΦ
  unfold siteInt at hsw
  beta_reduce at hsw
  rw [← hsw]
  unfold SI
  rw [← integral_const_mul]
  have hI := bm_siteInner hs i hΦ
  refine integral_mono (bm_inner hs i (F := fun X Y => Φ X (Function.update X i (Y 0)))
    (hΦ.comp (measurable_fst.prodMk (measurable_update' (a := i) |>.comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))))).integrable
    (hI.const_mul _).integrable fun X => ?_
  simp only
  rw [integral_siteCond' hs X i (fun Y => Φ X (Function.update X i (Y 0)))]
  have hZp := hs.siteZ_pos X i
  have hn : 0 ≤ ∫ z, siteWeight g β q X i z * Φ X (Function.update X i z) ∂torusHaar d :=
    integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z) (hΦ0 _ _)
  calc (∫ z, siteWeight g β q X i z * Φ X (Function.update X i z) ∂torusHaar d) /
        siteZ g β q X i
      ≤ (∫ z, siteWeight g β q X i z * Φ X (Function.update X i z) ∂torusHaar d) /
          Real.exp (-c0) := div_le_div_of_nonneg_left hn (Real.exp_pos _) (hZ X)
    _ = _ := by rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

end

end UniformLSI.Lib.Sparse
