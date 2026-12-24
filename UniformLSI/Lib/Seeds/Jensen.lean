module

public import Mathlib
public import UniformLSI.Lib.CondPI.Defs
public import UniformLSI.Lib.CondPI.Approx

/-!
# The one-site law of a replacement step (Jensen)

`replacement_conditional_density`: for a sum `U = λ Σ_j G(· - y_j)` of integrable kernels with
`λ n ≤ B`, the normalizer of `q e^{-U}` is at least `e^{-B q₊ M}`, the one-site law has density
at most `q₊ e^{B q₊ M}` with respect to the Haar measure, and `∫ U` against it is at most
`q₊ e^{B q₊ M} B M`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.CondPI

noncomputable section

section Jensen

variable {d : ℕ}

private theorem ae_config_one {P : Torus d → Prop} (h : ∀ᵐ z ∂torusHaar d, P z) :
    ∀ᵐ X ∂configHaar d 1, P (X 0) := by
  have hmp := measurePreserving_funUnique (torusHaar d) (Fin 1)
  exact hmp.quasiMeasurePreserving.ae h

private theorem integrable_config_one {f : Torus d → ℝ} (hf : Integrable f (torusHaar d)) :
    Integrable (fun X : Config d 1 => f (X 0)) (configHaar d 1) := by
  have hmp := measurePreserving_funUnique (torusHaar d) (Fin 1)
  exact (hmp.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) (Torus d)).measurableEmbedding).2 hf

theorem replacement_conditional_density {d : ℕ} {G : Torus d → ℝ} (hGm : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) {M : ℝ} (hM : ∫ x, G x ∂torusHaar d ≤ M) {n : ℕ}
    (y : Fin n → Torus d) {lam B : ℝ}
    (hlam : 0 ≤ lam) (hlamB : lam * n ≤ B) {q : Torus d → ℝ} (hqm : Measurable q) {qp : ℝ}
    (hq : ∀ᵐ x ∂torusHaar d, 0 ≤ q x ∧ q x ≤ qp) (hq1 : ∫ x, q x ∂torusHaar d = 1) :
    Real.exp (-(B * qp * M)) ≤ condZ q (fun x => lam * ∑ j, G (x - y j)) ∧
    condRef q (fun x => lam * ∑ j, G (x - y j)) ≤
      ENNReal.ofReal (qp * Real.exp (B * qp * M)) • configHaar d 1 ∧
    ∫ X, lam * ∑ j, G (X 0 - y j) ∂condRef q (fun x => lam * ∑ j, G (x - y j)) ≤
      qp * Real.exp (B * qp * M) * B * M := by
  classical
  set U : Torus d → ℝ := fun x => lam * ∑ j, G (x - y j) with hU
  have hGi' : ∀ j, Integrable (fun x => G (x - y j)) (torusHaar d) :=
    fun j => hGi.comp_sub_right (y j)
  have hUi : Integrable U (torusHaar d) :=
    (integrable_finsetSum _ fun j _ => hGi' j).const_mul lam
  have hU0 : ∀ x, 0 ≤ U x := fun x => mul_nonneg hlam (Finset.sum_nonneg fun j _ => hG0 _)
  have hUm : Measurable U :=
    (Finset.measurable_sum _ fun j _ => hGm.comp (measurable_id.sub_const (y j))).const_mul lam
  have hG00 : 0 ≤ ∫ x, G x ∂torusHaar d := integral_nonneg hG0
  have hM0 : 0 ≤ M := hG00.trans hM
  have hlamn : 0 ≤ lam * n := mul_nonneg hlam (Nat.cast_nonneg n)
  have hB0 : 0 ≤ B := hlamn.trans hlamB
  have hUint : ∫ x, U x ∂torusHaar d = lam * (n * ∫ x, G x ∂torusHaar d) := by
    rw [hU]
    simp only
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hGi' j]
    simp only [integral_sub_right_eq_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hUB : ∫ x, U x ∂torusHaar d ≤ B * M := by
    rw [hUint, ← mul_assoc]
    exact mul_le_mul hlamB hM hG00 hB0
  obtain ⟨x0, hx0, hx0'⟩ := hq.exists
  have hqp0 : 0 ≤ qp := hx0.trans hx0'
  set m : ℝ := B * qp * M with hm
  have hqi : Integrable q (torusHaar d) :=
    Integrable.of_bound hqm.aestronglyMeasurable qp
      (hq.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hqUi : Integrable (fun z => q z * U z) (torusHaar d) := by
    refine (hUi.const_mul qp).mono' (hqm.aestronglyMeasurable.mul hUi.aestronglyMeasurable) ?_
    exact hq.mono fun z hz => by
      rw [Real.norm_of_nonneg (mul_nonneg hz.1 (hU0 z))]
      exact mul_le_mul_of_nonneg_right hz.2 (hU0 z)
  have hqU : ∫ z, q z * U z ∂torusHaar d ≤ m := by
    have h1 : ∫ z, q z * U z ∂torusHaar d ≤ ∫ z, qp * U z ∂torusHaar d :=
      integral_mono_ae hqUi (hUi.const_mul qp)
        (hq.mono fun z hz => mul_le_mul_of_nonneg_right hz.2 (hU0 z))
    rw [integral_const_mul] at h1
    refine h1.trans ?_
    rw [hm, mul_comm B qp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hUB hqp0
  have hwm : Measurable (fun z => q z * Real.exp (-U z)) :=
    hqm.mul (Real.measurable_exp.comp hUm.neg)
  have hexp1 : ∀ z, Real.exp (-U z) ≤ 1 := fun z =>
    Real.exp_le_one_iff.mpr (by linarith [hU0 z])
  have hwi : Integrable (fun z => q z * Real.exp (-U z)) (torusHaar d) :=
    Integrable.of_bound hwm.aestronglyMeasurable qp
      (hq.mono fun z hz => by
        rw [Real.norm_of_nonneg (mul_nonneg hz.1 (Real.exp_pos _).le)]
        exact (mul_le_of_le_one_right hz.1 (hexp1 z)).trans hz.2)
  have hpt : ∀ᵐ z ∂torusHaar d,
      Real.exp (-m) * ((1 + m) * q z - q z * U z) ≤ q z * Real.exp (-U z) := by
    filter_upwards [hq] with z hz
    have h1 : 1 + (m - U z) ≤ Real.exp (m - U z) := by linarith [Real.add_one_le_exp (m - U z)]
    have h2 : Real.exp (-U z) = Real.exp (-m) * Real.exp (m - U z) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hz.1 (Real.exp_pos (-m)).le)
    nlinarith [this]
  have hlow : Real.exp (-m) ≤ ∫ z, q z * Real.exp (-U z) ∂torusHaar d := by
    have hgi : Integrable (fun z => Real.exp (-m) * ((1 + m) * q z - q z * U z))
        (torusHaar d) := (((hqi.const_mul (1 + m)).sub hqUi)).const_mul _
    have h1 := integral_mono_ae hgi hwi hpt
    refine le_trans ?_ h1
    rw [integral_const_mul, integral_sub (hqi.const_mul (1 + m)) hqUi, integral_const_mul, hq1]
    have : Real.exp (-m) * 1 ≤
        Real.exp (-m) * ((1 + m) * 1 - ∫ z, q z * U z ∂torusHaar d) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    simpa using this
  have hZ : condZ q U = ∫ z, q z * Real.exp (-U z) ∂torusHaar d :=
    integral_config_one (fun z => q z * Real.exp (-U z))
  have hZlow : Real.exp (-m) ≤ condZ q U := hZ ▸ hlow
  have hZpos : 0 < condZ q U := lt_of_lt_of_le (Real.exp_pos _) hZlow
  have hdens : condRef q U ≤ ENNReal.ofReal (qp * Real.exp m) • configHaar d 1 := by
    unfold condRef
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_config_one hq] with X hX
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hZpos]
    have h1 : q (X 0) * Real.exp (-U (X 0)) ≤ qp :=
      (mul_le_of_le_one_right hX.1 (hexp1 _)).trans hX.2
    have h2 : qp = qp * Real.exp m * Real.exp (-m) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have h3 : qp * Real.exp m * Real.exp (-m) ≤ qp * Real.exp m * condZ q U :=
      mul_le_mul_of_nonneg_left hZlow (mul_nonneg hqp0 (Real.exp_pos _).le)
    linarith
  refine ⟨hZlow, hdens, ?_⟩
  have hUc : Integrable (fun X : Config d 1 => U (X 0))
      (ENNReal.ofReal (qp * Real.exp m) • configHaar d 1) :=
    (integrable_config_one hUi).smul_measure ENNReal.ofReal_ne_top
  have h1 : ∫ X, U (X 0) ∂condRef q U ≤
      ∫ X, U (X 0) ∂(ENNReal.ofReal (qp * Real.exp m) • configHaar d 1) :=
    integral_mono_measure hdens (Filter.Eventually.of_forall fun X => hU0 (X 0)) hUc
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hqp0 (Real.exp_pos _).le),
    integral_config_one U] at h1
  have h2 : (qp * Real.exp m) • ∫ z, U z ∂torusHaar d ≤ (qp * Real.exp m) • (B * M) :=
    smul_le_smul_of_nonneg_left hUB (mul_nonneg hqp0 (Real.exp_pos _).le)
  have : qp * Real.exp m * B * M = (qp * Real.exp m) • (B * M) := by
    rw [smul_eq_mul]; ring
  show ∫ X, U (X 0) ∂condRef q U ≤ qp * Real.exp m * B * M
  rw [this]
  exact h1.trans h2

end Jensen

end

end UniformLSI.Lib.Seeds

end
