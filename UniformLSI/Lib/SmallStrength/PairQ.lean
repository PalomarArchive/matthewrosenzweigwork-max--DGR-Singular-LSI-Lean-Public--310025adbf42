module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.PairLaw

/-!
# Estimates for the reduced measure `Q₂ = Qm (G₂)`

Lower bound `Q₂(F_u) ≥ 1/2` (Weierstrass product inequality and the `2M` density bound), and the
relative covariance estimate `|Q₂(F_u F_{u'}) / (Q₂ F_u Q₂ F_{u'}) - 1| ≤ t h_*(u-u') + ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem one_sub_sum_le_prod {κ : Type*} [DecidableEq κ] (s : Finset κ) (x : κ → ℝ)
    (h0 : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1) : 1 - ∑ a ∈ s, x a ≤ ∏ a ∈ s, (1 - x a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ a ∈ s, x a := Finset.sum_nonneg fun a _ => h0 a
    have h2 : 0 ≤ 1 - x a := by linarith [h1 a]
    nlinarith [mul_le_mul_of_nonneg_left ih h2, mul_nonneg (h0 a) hs]

omit [Fintype ι] [DecidableEq ι] in
theorem Fs_eq_prod (H : Data d ι) (x : Torus d) (Z : ι → Torus d) :
    Fs H x Z = ∏ a ∈ H.S, (1 - hFun H.v (x - Z a)) := by
  unfold Fs hFun
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  simp

omit [Fintype ι] in
theorem one_sub_sum_le_Fs (H : Data d ι) (hv : VOk H.v) (x : Torus d) (Z : ι → Torus d) :
    1 - ∑ a ∈ H.S, hFun H.v (x - Z a) ≤ Fs H x Z := by
  rw [Fs_eq_prod]
  exact one_sub_sum_le_prod _ _ (fun a => hFun_nonneg hv _) fun a => hFun_le_one _ _

theorem measurable_ee {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) : Measurable (ee G i j) := by
  have hG2 : (G2 G i j).Ok M := hG.G2 i j
  have := Qm_isProb hG2
  exact (measurable_Fs_uncurry hG2).stronglyMeasurable.integral_prod_right'.measurable

theorem ee_nonneg (G : Data d ι) (i j : ι) (u : Torus d) : 0 ≤ ee G i j u :=
  integral_nonneg fun _ => Fs_nonneg _ _ _

theorem ee_le_one {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) (u : Torus d) :
    ee G i j u ≤ 1 := by
  have hG2 : (G2 G i j).Ok M := hG.G2 i j
  have := Qm_isProb hG2
  calc ee G i j u ≤ ∫ _ : ι → Torus d, (1 : ℝ) ∂(Qm (G2 G i j)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Fs_nonneg _ _ _)
          (integrable_const _) (Filter.Eventually.of_forall fun Z => Fs_le_one hG2 _ _)
    _ = 1 := by simp

omit [Fintype ι] in
theorem Cx.G2 {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (i j : ι) : Cx (G2 G i j) M b D where
  good := hC.good.G2 i j
  hD := hC.hD
  conv := hC.conv

theorem integral_hFun_sub_left {v : Torus d → ℝ} (hv : VOk v) (u : Torus d) :
    ∫ w, hFun v (u - w) ∂torusHaar d = aH v := by
  have : ∀ w, hFun v (u - w) = hFun v (w - u) := fun w => by
    rw [← hFun_even hv (w - u), neg_sub]
  simp only [this]
  exact integral_hFun_sub u

theorem ee_ge {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hM0 : 0 ≤ M) (hMb : M * b ≤ 1 / 4)
    {i j : ι} (u : Torus d) : 1 / 2 ≤ ee G i j u := by
  have hCH := hC.G2 i j
  have hok := hCH.good.toOk
  have := Qm_isProb hok
  have hv := hok.vok
  have hgm : ∀ a, Measurable fun Z : ι → Torus d => hFun (G2 G i j).v (u - Z a) := fun a =>
    (measurable_hFun hv).comp (measurable_const.sub (measurable_pi_apply a))
  have hgi : ∀ a, Integrable (fun Z : ι → Torus d => hFun (G2 G i j).v (u - Z a))
      (Qm (G2 G i j)) := fun a =>
    integrable_of_bdd (hgm a) 1 fun Z => by
      rw [abs_of_nonneg (hFun_nonneg hv _)]; exact hFun_le_one _ _
  have hFi : Integrable (Fs (G2 G i j) u) (Qm (G2 G i j)) :=
    integrable_of_bdd (measurable_Fs hok u) 1 fun Z => by
      rw [abs_of_nonneg (Fs_nonneg _ _ _)]; exact Fs_le_one hok u Z
  have h1 : 1 - ∑ a ∈ (G2 G i j).S, ∫ Z, hFun (G2 G i j).v (u - Z a) ∂(Qm (G2 G i j)) ≤
      ee G i j u := by
    calc 1 - ∑ a ∈ (G2 G i j).S, ∫ Z, hFun (G2 G i j).v (u - Z a) ∂(Qm (G2 G i j))
        = ∫ Z, (1 - ∑ a ∈ (G2 G i j).S, hFun (G2 G i j).v (u - Z a)) ∂(Qm (G2 G i j)) := by
          rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun a _ => hgi a),
            integral_finsetSum _ fun a _ => hgi a]
          simp
      _ ≤ ee G i j u := integral_mono ((integrable_const _).sub
            (integrable_finsetSum _ fun a _ => hgi a)) hFi fun Z => one_sub_sum_le_Fs _ hv u Z
  have h2 : ∀ a ∈ (G2 G i j).S, ∫ Z, hFun (G2 G i j).v (u - Z a) ∂(Qm (G2 G i j)) ≤
      2 * M * aH G.v := fun a ha => by
    have := integral_site_le hCH.good ha (g := fun w => hFun (G2 G i j).v (u - w))
      ((measurable_hFun hv).comp (measurable_const.sub measurable_id))
      (fun w => hFun_nonneg hv _) (B := 1) (fun w => hFun_le_one _ _)
    rwa [integral_hFun_sub_left hv] at this
  have h3 : ∑ a ∈ (G2 G i j).S, ∫ Z, hFun (G2 G i j).v (u - Z a) ∂(Qm (G2 G i j)) ≤
      ((G2 G i j).S.card : ℝ) * (2 * M * aH G.v) := by
    have := Finset.sum_le_card_nsmul _ _ _ h2
    simpa using this
  have h4 : ((G2 G i j).S.card : ℝ) * aH G.v ≤ b := card_mul_aH_le hCH
  have ha0 : 0 ≤ aH G.v := aH_nonneg hv
  have h5 : ((G2 G i j).S.card : ℝ) * (2 * M * aH G.v) = 2 * M * (((G2 G i j).S.card : ℝ) * aH G.v) := by
    ring
  have h6 : 2 * M * (((G2 G i j).S.card : ℝ) * aH G.v) ≤ 2 * M * b :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith

theorem r_bound {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hM0 : 0 ≤ M) (hMb : M * b ≤ 1 / 4)
    (hb : 2 * C0 M D * b ≤ 1) (hb0 : 0 ≤ b) {i j : ι} (p : Torus d × Torus d) :
    |ff G i j p / (ee G i j p.1 * ee G i j p.2) - 1| ≤
      16 * M * D * b * hs G.v D (p.1 - p.2) + 16 * M * (1 + 4 * M) * b * aH G.v := by
  have hCH := hC.G2 i j
  have hv := hC.good.toOk.vok
  have hcov : |ff G i j p - ee G i j p.1 * ee G i j p.2| ≤
      2 * ((G2 G i j).S.card : ℝ) * CB M (aH G.v) (convH G.v (p.1 - p.2)) :=
    cov_core hCH hb p.1 p.2
  have he1 := ee_ge hC hM0 hMb (i := i) (j := j) p.1
  have he2 := ee_ge hC hM0 hMb (i := i) (j := j) p.2
  have hE : 1 / 4 ≤ ee G i j p.1 * ee G i j p.2 := by nlinarith
  have hEpos : 0 < ee G i j p.1 * ee G i j p.2 := by linarith
  have hD := hC.hD
  have hn0 : (0 : ℝ) ≤ ((G2 G i j).S.card : ℝ) := Nat.cast_nonneg _
  have hncard : ((G2 G i j).S.card : ℝ) * aH G.v ≤ b := card_mul_aH_le hCH
  have ha0 : 0 ≤ aH G.v := aH_nonneg hv
  have hs0 : 0 ≤ hs G.v D (p.1 - p.2) := hs_nonneg hv D _
  have hc := convH_le_hs hv hD (p.1 - p.2)
  -- numerator bound
  have hnum : |ff G i j p - ee G i j p.1 * ee G i j p.2| ≤
      4 * M * D * b * hs G.v D (p.1 - p.2) + 4 * M * (1 + 4 * M) * b * aH G.v := by
    refine hcov.trans ?_
    unfold CB
    set n' : ℝ := ((G2 G i j).S.card : ℝ) with hn'
    set c : ℝ := convH G.v (p.1 - p.2) with hcdef
    have e1 : n' * c ≤ n' * (D * aH G.v * hs G.v D (p.1 - p.2)) :=
      mul_le_mul_of_nonneg_left hc hn0
    have e2 : n' * (D * aH G.v * hs G.v D (p.1 - p.2)) ≤ D * hs G.v D (p.1 - p.2) * b := by
      calc n' * (D * aH G.v * hs G.v D (p.1 - p.2)) =
            D * hs G.v D (p.1 - p.2) * (n' * aH G.v) := by ring
        _ ≤ D * hs G.v D (p.1 - p.2) * b :=
            mul_le_mul_of_nonneg_left hncard (mul_nonneg (by linarith) hs0)
    have e3 : n' * aH G.v ^ 2 ≤ b * aH G.v := by
      calc n' * aH G.v ^ 2 = (n' * aH G.v) * aH G.v := by ring
        _ ≤ b * aH G.v := mul_le_mul_of_nonneg_right hncard ha0
    have e4 : 2 * n' * (2 * M * (c + (1 + 2 * (2 * M)) * aH G.v ^ 2)) =
        4 * M * (n' * c) + 4 * M * (1 + 4 * M) * (n' * aH G.v ^ 2) := by ring
    rw [e4]
    have hM4 : 0 ≤ 4 * M := by linarith
    have hM5 : 0 ≤ 4 * M * (1 + 4 * M) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (e1.trans e2) hM4, mul_le_mul_of_nonneg_left e3 hM5]
  have hrel : ff G i j p / (ee G i j p.1 * ee G i j p.2) - 1 =
      (ff G i j p - ee G i j p.1 * ee G i j p.2) / (ee G i j p.1 * ee G i j p.2) := by
    field_simp
  rw [hrel, abs_div, abs_of_pos hEpos, div_le_iff₀ hEpos]
  have : (16 * M * D * b * hs G.v D (p.1 - p.2) + 16 * M * (1 + 4 * M) * b * aH G.v) *
      (ee G i j p.1 * ee G i j p.2) ≥
      (16 * M * D * b * hs G.v D (p.1 - p.2) + 16 * M * (1 + 4 * M) * b * aH G.v) * (1 / 4) := by
    refine mul_le_mul_of_nonneg_left hE ?_
    have h1 : 0 ≤ 16 * M * D * b * hs G.v D (p.1 - p.2) := by positivity
    have h2 : 0 ≤ 16 * M * (1 + 4 * M) * b * aH G.v := by positivity
    linarith
  linarith

end

end UniformLSI.Lib.SmallStrength
