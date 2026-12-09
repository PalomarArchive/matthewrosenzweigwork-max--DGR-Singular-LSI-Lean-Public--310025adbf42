module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Branch
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# The mark profile `ψ = 1 - e^{-W/A₀}`

For `W = ∑_{j ∈ M} λ G(· - x_j)` with `ΔG ≤ K`:
`∫ ψ² ≤ λ |M| ∫G / A₀` (`integral_psi_sq_le`) and `∫ |∇ψ|² ≤ λ |M| K / (2 A₀)`
(`integral_grad_psi_le`, from `∫ Δ(1 - e^{-2W/A₀}) = 0`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds UniformLSI.Lib.UpperLap
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.CondPI

noncomputable section

section Psi

variable {d N : ℕ} {G : Torus d → ℝ} (hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
  (hG0 : ∀ x, 0 ≤ G x)

/-- The insertion potential of a set of labels, on the slice. -/
def wPot (G : Torus d → ℝ) (lam : ℝ) (Mk : Finset (Fin N)) (X : Config d N) (Y : Config d 1) : ℝ :=
  ∑ j ∈ Mk, lam * G (Y 0 - X j)

/-- The profile `ψ = 1 - e^{-W/A₀}`. -/
def psiF (G : Torus d → ℝ) (lam : ℝ) (Mk : Finset (Fin N)) (X : Config d N) (A₀ : ℝ)
    (Y : Config d 1) : ℝ :=
  1 - Real.exp (-(wPot G lam Mk X Y / A₀))

include hG1 in
theorem isSmoothTest_wPot (lam : ℝ) (Mk : Finset (Fin N)) (X : Config d N) :
    IsSmoothTest (wPot G lam Mk X) := by
  show ContDiff ℝ ∞ (fun y => ∑ j ∈ Mk,
    lam * ((fun Y : Config d 1 => G (Y 0 - X j)) ∘ coverProj) y)
  exact ContDiff.sum fun j _ => contDiff_const.mul (isSmoothTest_translate hG1 (X j))

include hG1 in
theorem isSmoothTest_psiF (lam : ℝ) (Mk : Finset (Fin N)) (X : Config d N) (A₀ : ℝ) :
    IsSmoothTest (psiF G lam Mk X A₀) :=
  isSmoothTest_oneSubExp (isSmoothTest_wPot hG1 lam Mk X) A₀

theorem wPot_nonneg (hG0 : ∀ x, 0 ≤ G x) {lam : ℝ} (hlam : 0 ≤ lam) (Mk : Finset (Fin N))
    (X : Config d N) (Y : Config d 1) : 0 ≤ wPot G lam Mk X Y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg hlam (hG0 _)

theorem psiF_nonneg (hG0 : ∀ x, 0 ≤ G x) {lam : ℝ} (hlam : 0 ≤ lam) (Mk : Finset (Fin N))
    (X : Config d N) {A₀ : ℝ} (hA₀ : 0 < A₀) (Y : Config d 1) : 0 ≤ psiF G lam Mk X A₀ Y := by
  unfold psiF
  have : Real.exp (-(wPot G lam Mk X Y / A₀)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (wPot_nonneg hG0 hlam Mk X Y) hA₀.le))
  linarith

include hG1 hG0 in
theorem integral_psi_sq_le (hGi : Integrable G (torusHaar d)) {lam : ℝ}
    (hlam : 0 ≤ lam) (Mk : Finset (Fin N)) (X : Config d N) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∫ Y, psiF G lam Mk X A₀ Y ^ 2 ∂configHaar d 1 ≤
      lam * Mk.card * (∫ x, G x ∂torusHaar d) / A₀ := by
  have : (torusHaar d).IsAddRightInvariant := by unfold torusHaar; infer_instance
  have hWi : ∀ j, Integrable (fun z => lam * G (z - X j)) (torusHaar d) := fun j =>
    (hGi.comp_sub_right (X j)).const_mul lam
  have hWint : Integrable (fun Y : Config d 1 => wPot G lam Mk X Y / A₀) (configHaar d 1) := by
    refine (Integrable.div_const ?_ _)
    exact integrable_finsetSum _ fun j _ => integrable_comp_zero (hWi j)
  have hpt : ∀ Y, psiF G lam Mk X A₀ Y ^ 2 ≤ wPot G lam Mk X Y / A₀ := fun Y => by
    have h0 := psiF_nonneg hG0 hlam Mk X hA₀ Y
    have h1 : psiF G lam Mk X A₀ Y ≤ 1 := by
      unfold psiF; linarith [Real.exp_pos (-(wPot G lam Mk X Y / A₀))]
    have h2 : psiF G lam Mk X A₀ Y ≤ wPot G lam Mk X Y / A₀ := by
      unfold psiF; linarith [Real.add_one_le_exp (-(wPot G lam Mk X Y / A₀))]
    nlinarith
  refine (integral_mono ((liftCont_of_isSmoothTest (isSmoothTest_psiF hG1 lam Mk X A₀)).pow
    2).integrable hWint hpt).trans (le_of_eq ?_)
  rw [integral_div]
  unfold wPot
  rw [integral_finsetSum _ fun j _ => integrable_comp_zero (hWi j)]
  have e : ∀ j ∈ Mk, ∫ Y : Config d 1, lam * G (Y 0 - X j) ∂configHaar d 1 =
      lam * ∫ x, G x ∂torusHaar d := fun j _ => by
    rw [integral_config_one (fun z => lam * G (z - X j)), integral_const_mul,
      integral_sub_right_eq_self (fun z => G z) (X j)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  ring

include hG1 hG0 in
theorem integral_grad_psi_le {lam K : ℝ} (hlam : 0 ≤ lam) (hK0 : 0 ≤ K)
    (hK : ∀ (c : Torus d) (Y : Config d 1), covLap (fun Y : Config d 1 => G (Y 0 - c)) Y ≤ K)
    (Mk : Finset (Fin N)) (X : Config d N) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∫ Y, ‖covGrad (psiF G lam Mk X A₀) Y‖ ^ 2 ∂configHaar d 1 ≤
      lam * Mk.card * K / (2 * A₀) := by
  set W := wPot G lam Mk X with hWdef
  have hW := isSmoothTest_wPot hG1 lam Mk X
  set δ : ℝ := A₀ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set E : Config d 1 → ℝ := fun Y => Real.exp (-(W Y / δ)) with hE
  have hLW : ∀ Y, covLap W Y ≤ Mk.card * (lam * K) := fun Y => by
    rw [hWdef]
    unfold wPot
    rw [covLap_finset_sum Mk fun j _ => (show IsSmoothTest (fun Y : Config d 1 => lam * G (Y 0 - X j))
      from contDiff_const.mul (isSmoothTest_translate hG1 (X j)))]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [covLap_const_mul (isSmoothTest_translate hG1 (X j))]
    exact mul_le_mul_of_nonneg_left (hK (X j) Y) hlam
  -- the vanishing integral of a Laplacian
  have hz := integral_covLap_eq_zero (isSmoothTest_oneSubExp hW δ)
  simp_rw [covLap_oneSubExp hW δ] at hz
  have hEs : IsSmoothTest E := by
    show ContDiff ℝ ∞ (fun y => Real.exp (-((W ∘ coverProj) y / δ)))
    exact (hW.div_const δ).neg.exp
  have hEl : LiftCont E := liftCont_of_isSmoothTest hEs
  have hgl : LiftCont (fun Y => ‖covGrad W Y‖ ^ 2) := (liftCont_norm_covGrad hW).pow 2
  have hll : LiftCont (covLap W) := liftCont_covLap hW
  have hi1 : Integrable (fun Y => -(E Y * (1 / δ) ^ 2) * ‖covGrad W Y‖ ^ 2) (configHaar d 1) :=
    ((hEl.mul (LiftCont.const ((1 / δ) ^ 2))).comp (Φ := fun t => -t) (by fun_prop) |>.mul
      hgl).integrable
  have hi2 : Integrable (fun Y => E Y * (1 / δ) * covLap W Y) (configHaar d 1) :=
    ((hEl.mul (LiftCont.const (1 / δ))).mul hll).integrable
  rw [integral_add hi1 hi2] at hz
  -- the gradient of `ψ`
  have hgrad : ∀ Y, ‖covGrad (psiF G lam Mk X A₀) Y‖ ^ 2 =
      1 / 4 * (E Y * (1 / δ) ^ 2 * ‖covGrad W Y‖ ^ 2) := fun Y => by
    have h := norm_sq_covGrad_oneSubExp hW A₀ Y
    have e : psiF G lam Mk X A₀ = fun Y => 1 - Real.exp (-(W Y / A₀)) := rfl
    rw [e, h, mul_pow, hE]
    simp only
    have hx : Real.exp (-(W Y / A₀)) ^ 2 = Real.exp (-(W Y / δ)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      rw [hδ]
      field_simp
      ring
    rw [hx, hδ]
    field_simp
    ring
  simp_rw [hgrad]
  rw [integral_const_mul]
  have hi3 : Integrable (fun Y => E Y * (1 / δ) ^ 2 * ‖covGrad W Y‖ ^ 2) (configHaar d 1) :=
    ((hEl.mul (LiftCont.const ((1 / δ) ^ 2))).mul hgl).integrable
  have hneg : ∫ Y, -(E Y * (1 / δ) ^ 2) * ‖covGrad W Y‖ ^ 2 ∂configHaar d 1 =
      -∫ Y, E Y * (1 / δ) ^ 2 * ‖covGrad W Y‖ ^ 2 ∂configHaar d 1 := by
    rw [← integral_neg]
    congr 1
    funext Y
    ring
  rw [hneg] at hz
  have hle : ∫ Y, E Y * (1 / δ) * covLap W Y ∂configHaar d 1 ≤
      (1 / δ) * (Mk.card * (lam * K)) := by
    have hc : ∫ _ : Config d 1, (1 / δ) * (Mk.card * (lam * K)) ∂configHaar d 1 =
        (1 / δ) * (Mk.card * (lam * K)) := by simp
    rw [← hc]
    refine integral_mono hi2 (integrable_const _) fun Y => ?_
    have hE0 : 0 < E Y := Real.exp_pos _
    have hE1 : E Y ≤ 1 := by
      rw [hE]; simp only
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (wPot_nonneg hG0 hlam Mk X Y) hδ0.le))
    have hcK : 0 ≤ (Mk.card : ℝ) * (lam * K) := by positivity
    have h1 : E Y * covLap W Y ≤ E Y * (Mk.card * (lam * K)) :=
      mul_le_mul_of_nonneg_left (hLW Y) hE0.le
    have h2 : E Y * (Mk.card * (lam * K)) ≤ Mk.card * (lam * K) := mul_le_of_le_one_left hcK hE1
    have hδi : 0 < 1 / δ := by positivity
    calc E Y * (1 / δ) * covLap W Y = (1 / δ) * (E Y * covLap W Y) := by ring
      _ ≤ (1 / δ) * (Mk.card * (lam * K)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hδi.le
  have hfin : ∫ Y, E Y * (1 / δ) ^ 2 * ‖covGrad W Y‖ ^ 2 ∂configHaar d 1 ≤
      (1 / δ) * (Mk.card * (lam * K)) := by linarith
  calc 1 / 4 * ∫ Y, E Y * (1 / δ) ^ 2 * ‖covGrad W Y‖ ^ 2 ∂configHaar d 1
      ≤ 1 / 4 * ((1 / δ) * (Mk.card * (lam * K))) := by linarith
    _ = lam * Mk.card * K / (2 * A₀) := by rw [hδ]; field_simp; ring

end Psi

end

end UniformLSI.Lib.SelSeeds

end
