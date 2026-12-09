module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Bridge

/-!
# The covariance helper `covariance_bound`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

theorem covariance_bound (M D : ℝ) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∃ C : ℝ, ∀ (d N n J : ℕ) (v : Torus d → ℝ), Measurable v →
      (∀ x, 0 ≤ v x) → (∀ x, v (-x) = v x) → Integrable v (torusHaar d) →
      (∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) →
      ∀ (q : Fin n → Torus d → ℝ), (∀ i, Measurable (q i)) → (∀ i x, 0 ≤ q i x) →
      (∀ i x, q i x ≤ M) → (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (pin : Fin J → Torus d) (γ : Fin J → ℝ), (∀ l, 0 ≤ γ l) →
      (n : ℝ) + ∑ l, γ l ≤ N → (N : ℝ) * a₁ v ≤ b₁ →
      ∀ x z : Torus d,
        |cov[siteFun v x, siteFun v z; pinnedLaw v γ pin q]| ≤
          C * n * (convH v (x - z) + aH v ^ 2) := by
  set M' : ℝ := max M 1 with hM'
  set D' : ℝ := max D 1 with hD'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hM'0 : 0 < M' := by linarith
  have hD'1 : 1 ≤ D' := le_max_right _ _
  have hC0 : 0 ≤ C0 M' D' := by
    unfold C0; nlinarith [sq_nonneg (2 * M')]
  refine ⟨1 / (2 * M' + 2 * C0 M' D' + 1), by positivity, 4 * M' * (1 + 4 * M'), ?_⟩
  intro d N n J v hvm hv0 hve hvi hconv q hqm hq0 hqM hq1 pin γ hγ hcharge hNa x z
  set b₁ : ℝ := 1 / (2 * M' + 2 * C0 M' D' + 1) with hb₁
  have hden : 0 < 2 * M' + 2 * C0 M' D' + 1 := by positivity
  have hv : VOk v := ⟨hvm, hv0, hve, hvi⟩
  have hqM' : ∀ i x, q i x ≤ M' := fun i x => (hqM i x).trans (le_max_left _ _)
  have hok := pinData_ok hv (M := M') γ hγ pin q hqm hq0 hqM' hq1
  set G := pinData v γ pin q with hGdef
  set b : ℝ := (n + ∑ l, γ l) * a₁ v with hb
  have ha₁0 : 0 ≤ a₁ v := integral_nonneg hv0
  have hbN : b ≤ b₁ := by
    rw [hb]
    calc ((n : ℝ) + ∑ l, γ l) * a₁ v ≤ N * a₁ v := mul_le_mul_of_nonneg_right hcharge ha₁0
      _ ≤ b₁ := hNa
  have hbud : Bud G b := by
    unfold Bud
    rw [integral_pinData_φ hv]
    show (∑ l, γ l) * a₁ v + ((Finset.univ : Finset (Fin n)).card : ℝ) * a₁ v ≤ b
    rw [Finset.card_univ, Fintype.card_fin, hb]; linarith
  have hMb : M' * b ≤ 1 / 2 := by
    have h1 : M' * b₁ ≤ 1 / 2 := by
      rw [hb₁, mul_one_div, div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    have hb0 : 0 ≤ b := by
      rw [hb]; exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ => hγ l)) ha₁0
    nlinarith
  have hb2 : 2 * C0 M' D' * b ≤ 1 := by
    have : 2 * C0 M' D' * b₁ ≤ 1 := by
      rw [hb₁, mul_one_div, div_le_one hden]; nlinarith
    have hb0 : 0 ≤ b := by
      rw [hb]; exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ => hγ l)) ha₁0
    nlinarith
  have hCx : Cx G M' b D' :=
    { good := { toOk := hok, bud := hbud, Mb := hMb }
      hD := hD'1
      conv := hconv.mono fun y hy => by
        have h1 : D * aH v * hFun v y ≤ D' * aH v * hFun v y := by
          have := aH_nonneg hv
          have := hFun_nonneg hv y
          have : D ≤ D' := le_max_left _ _
          nlinarith [mul_nonneg ‹0 ≤ aH v› ‹0 ≤ hFun v y›]
        exact hy.trans h1 }
  rw [pinnedLaw_eq_Qm hve]
  have := Qm_isProb hok
  have hmem : ∀ y : Torus d, MemLp (siteFun (n := n) v y) 2 (Qm G) := fun y =>
    MemLp.of_bound (measurable_Fs hok y).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun Z => by
      change ‖Fs G y Z‖ ≤ 1
      rw [Real.norm_of_nonneg (Fs_nonneg G y Z)]; exact Fs_le_one hok y Z)
  rw [covariance_eq_sub (hmem x) (hmem z)]
  have key := cov_core hCx hb2 x z
  have hFs : ∀ y, siteFun (n := n) v y = Fs G y := fun y => rfl
  simp only [Pi.mul_apply, hFs] at *
  have hGv : G.v = v := rfl
  rw [hGv] at key
  refine key.trans ?_
  have hcard : (G.S.card : ℝ) = n := by
    show ((Finset.univ : Finset (Fin n)).card : ℝ) = n
    simp
  rw [hcard]
  unfold CB
  have hc := convH_nonneg hv (x - z)
  have ha := sq_nonneg (aH v)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have : 2 * (n : ℝ) * (2 * M' * (convH v (x - z) + (1 + 2 * (2 * M')) * aH v ^ 2)) =
      4 * M' * n * (convH v (x - z) + (1 + 4 * M') * aH v ^ 2) := by ring
  rw [this]
  have h4 : 0 ≤ 4 * M' * (n : ℝ) := by positivity
  calc 4 * M' * n * (convH v (x - z) + (1 + 4 * M') * aH v ^ 2)
      ≤ 4 * M' * n * ((1 + 4 * M') * (convH v (x - z) + aH v ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ h4
        nlinarith [mul_nonneg hM'0.le hc]
    _ = _ := by ring

end

end UniformLSI.Lib.SmallStrength
