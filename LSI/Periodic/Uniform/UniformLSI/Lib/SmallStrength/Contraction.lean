module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Density

/-!
# The weighted contraction of the heat-bath average
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem ww_pd_diff {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (z₀ : Torus d) {i j : ι}
    (hij : i ≠ j) (hi : i ∈ G.S) (hj : j ∈ G.S) (Z : ι → Torus d) (z' : Torus d) :
    ∫ u, ww G.v D z₀ u * |pd G i Z u - pd G i (Function.update Z j z') u| ∂torusHaar d ≤
      C0 M D * aH G.v * (ww G.v D z₀ (Z j) + ww G.v D z₀ z') := by
  have hG := hC.good
  have hv := hG.toOk.vok
  have hD := hC.hD
  have hM0 : 0 ≤ M := (hG.q0 i 0).trans (hG.qM i 0)
  set W := ww G.v D z₀ with hW
  set Z' := Function.update Z j z' with hZ'
  have hWm : Measurable W := measurable_ww hv D z₀
  have hW0 : ∀ u, 0 ≤ W u := ww_nonneg hv D z₀
  have hW2 : ∀ u, W u ≤ 2 := ww_le_two hv hD z₀
  have hWi : Integrable W (torusHaar d) := integrable_ww hv hD z₀
  have hpdm : ∀ Y, Measurable (pd G i Y) := fun Y => measurable_pd hG.toOk i Y
  have hh : ∀ c, Measurable fun u => hFun G.v (u - c) := fun c =>
    (measurable_hFun hv).comp (measurable_id.sub measurable_const)
  have hWh : ∀ c, Integrable (fun u => W u * hFun G.v (u - c)) (torusHaar d) := fun c =>
    integrable_of_bdd (hWm.mul (hh c)) 2 fun u => by
      rw [abs_mul, abs_of_nonneg (hW0 u), abs_of_nonneg (hFun_nonneg hv _)]
      calc W u * hFun G.v (u - c) ≤ 2 * 1 :=
            mul_le_mul (hW2 u) (hFun_le_one _ _) (hFun_nonneg hv _) (by norm_num)
        _ = 2 := by norm_num
  have hWpd : Integrable (fun u => W u * pd G i Z' u) (torusHaar d) :=
    integrable_of_bdd (hWm.mul (hpdm Z')) (2 * (2 * M)) fun u => by
      rw [abs_mul, abs_of_nonneg (hW0 u), abs_of_nonneg (pd_nonneg hG hi Z' u)]
      exact mul_le_mul (hW2 u) (pd_le hG hi Z' u) (pd_nonneg hG hi Z' u) (by norm_num)
  have hRHS : Integrable (fun u => 2 * M * (W u * hFun G.v (u - Z j)) +
      2 * M * (W u * hFun G.v (u - z')) + 4 * M * aH G.v * (W u * pd G i Z' u)) (torusHaar d) :=
    (((hWh _).const_mul _).add ((hWh _).const_mul _)).add (hWpd.const_mul _)
  have hLHS : Integrable (fun u => W u * |pd G i Z u - pd G i Z' u|) (torusHaar d) :=
    integrable_of_bdd (hWm.mul ((hpdm Z).sub (hpdm Z')).abs) (2 * (2 * M + 2 * M)) fun u => by
      rw [abs_mul, abs_of_nonneg (hW0 u), abs_abs]
      have h1 := pd_nonneg hG hi Z u
      have h2 := pd_nonneg hG hi Z' u
      have h3 := pd_le hG hi Z u
      have h4 := pd_le hG hi Z' u
      refine mul_le_mul (hW2 u) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
  have step1 : ∫ u, W u * |pd G i Z u - pd G i Z' u| ∂torusHaar d ≤
      ∫ u, (2 * M * (W u * hFun G.v (u - Z j)) + 2 * M * (W u * hFun G.v (u - z')) +
        4 * M * aH G.v * (W u * pd G i Z' u)) ∂torusHaar d := by
    refine integral_mono hLHS hRHS fun u => ?_
    have := mul_le_mul_of_nonneg_left (pd_diff hG hij hj hi Z z' u) (hW0 u)
    simp only [← hZ'] at this
    linarith
  have I1 : ∀ c, ∫ u, W u * hFun G.v (u - c) ∂torusHaar d ≤ (D + 1) * aH G.v * W c := fun c => by
    rw [hW, integral_ww_mul_hFun hv hD hC.conv z₀ c]
    have e1 := convH_le_ww hv hD z₀ c
    have e2 := mul_le_mul_of_nonneg_left (aH_le_ww hv D z₀ c) (aH_nonneg hv)
    nlinarith
  have I3 : ∫ u, W u * pd G i Z' u ∂torusHaar d ≤ 4 * M * aH G.v := by
    calc ∫ u, W u * pd G i Z' u ∂torusHaar d ≤ ∫ u, W u * (2 * M) ∂torusHaar d :=
          integral_mono hWpd (hWi.mul_const _) fun u =>
            mul_le_mul_of_nonneg_left (pd_le hG hi Z' u) (hW0 u)
      _ = 4 * M * aH G.v := by
          rw [integral_mul_const, hW, integral_ww hv hD hC.conv z₀]; ring
  have hint : ∫ u, (2 * M * (W u * hFun G.v (u - Z j)) + 2 * M * (W u * hFun G.v (u - z')) +
        4 * M * aH G.v * (W u * pd G i Z' u)) ∂torusHaar d =
      2 * M * ∫ u, W u * hFun G.v (u - Z j) ∂torusHaar d +
        2 * M * ∫ u, W u * hFun G.v (u - z') ∂torusHaar d +
        4 * M * aH G.v * ∫ u, W u * pd G i Z' u ∂torusHaar d := by
    have h1 : Integrable (fun u => 2 * M * (W u * hFun G.v (u - Z j))) (torusHaar d) :=
      (hWh _).const_mul _
    have h2 : Integrable (fun u => 2 * M * (W u * hFun G.v (u - z'))) (torusHaar d) :=
      (hWh _).const_mul _
    have h3 : Integrable (fun u => 4 * M * aH G.v * (W u * pd G i Z' u)) (torusHaar d) :=
      hWpd.const_mul _
    have h12 : Integrable (fun u => 2 * M * (W u * hFun G.v (u - Z j)) +
        2 * M * (W u * hFun G.v (u - z'))) (torusHaar d) := h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  refine step1.trans ?_
  rw [hint]
  have ha0 := aH_nonneg hv
  have hw1 := aH_le_ww hv D z₀ (Z j)
  have hw2 := aH_le_ww hv D z₀ z'
  have c1 := mul_le_mul_of_nonneg_left (I1 (Z j)) (by linarith : 0 ≤ 2 * M)
  have c2 := mul_le_mul_of_nonneg_left (I1 z') (by linarith : 0 ≤ 2 * M)
  have c3 := mul_le_mul_of_nonneg_left I3 (by positivity : 0 ≤ 4 * M * aH G.v)
  unfold C0
  have hsum : 0 ≤ 8 * M ^ 2 * aH G.v := by positivity
  nlinarith [mul_nonneg hsum (sub_nonneg.mpr hw1), mul_nonneg hsum (sub_nonneg.mpr hw2),
    mul_nonneg (mul_nonneg hM0 hM0) ha0]

end

end UniformLSI.Lib.SmallStrength
