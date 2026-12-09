module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Spectral
public import UniformLSI.Lib.ReplGap.Heat

/-!
# Replacement dynamics: the proposition, uniform under heat convolution

For `G ≥ 0` even, integrable, with `Ĝ ≥ 0`, and every heat time `ε`, with `G_ε = e^{εΔ} G`:

* (2.13) `(e^{-Bq₊c} - 2q₊(Bc/N + Bη(B/N))) 𝓔_J(f) ≤ ‖L_J f‖²` for `0 ≤ β ≤ B`;
* (2.14) `Var_P(f) ≤ 2 e^{Bq₊c} 𝓔_J(f)` for `N ≥ N_B` (and an explicit `N_B` when `G ∈ L²`);
* (2.15) `Var_P(f) ≤ 4N e^{Bq₊c(3N-1)/2} 𝓔_J(f)` for every `N` (no Fourier positivity).

Here `c = ∫ G = ∫ G_ε` and `η = η_G`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

section Helpers

variable {G : Torus d → ℝ}

theorem Std.heat (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGe : ∀ x, G (-x) = G x)
    (hGi : Integrable G (torusHaar d)) (ε : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) :
    Std (heatSmooth G ε) β q qp :=
  Std.of (measurable_heatSmooth hGm ε) (heatSmooth_nonneg hG0 ε) (heatSmooth_even' hGe ε)
    (integrable_heatSmooth hGm hG0 hGi ε) hβ hqm hq hq1

theorem etaFun_heatSmooth_le (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) (ε : ℝ≥0) (t : ℝ) :
    etaFun (heatSmooth G ε) t ≤ etaFun G t := by
  unfold etaFun
  split_ifs with h
  · exact div_le_div_of_nonneg_right (rfun_heatSmooth_le' hGm hG0 hGi ε h.le) h.le
  · exact le_rfl

theorem coercivity_heat (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G)
    (B qp : ℝ) (ε : ℝ≥0) {β : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hf : BM f) :
    (Real.exp (-(B * qp * ∫ x, G x ∂torusHaar d)) -
        2 * qp * (B * (∫ x, G x ∂torusHaar d) / N + B * etaFun G (B / N))) *
        jumpEnergy (heatSmooth G ε) β q f ≤
      ∫ X, jumpGen (heatSmooth G ε) β q f X ^ 2 ∂repLaw (heatSmooth G ε) β q := by
  have hs := Std.heat hGm hG0 hGe hGi ε hβ0 hqm hq hq1
  have hE0 := hs.jumpEnergy_nonneg hf
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hE : jumpEnergy (heatSmooth G ε) β q f = 0 := by unfold jumpEnergy jumpGen; simp
    rw [hE, mul_zero]
    exact integral_nonneg fun X => sq_nonneg _
  have hqp : 0 ≤ qp := (hs.q0 ⟨0, hN⟩ 0).trans (hs.qle ⟨0, hN⟩ 0)
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have key := hs.coercivity (fourierNonneg_heatSmooth' hGm hG0 hGi hGF ε) hβB hf
  rw [integral_heatSmooth hGm hG0 hGi ε] at key
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hE0) key
  have hη := etaFun_heatSmooth_le hGm hG0 hGi ε (B / N)
  have := mul_le_mul_of_nonneg_left hη (mul_nonneg (mul_nonneg zero_le_two hqp) hB0)
  nlinarith

/-- A uniform positive lower bound on the coercivity constant gives the gap. -/
theorem gap_of_coef (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G)
    (B qp : ℝ) (ε : ℝ≥0) {β : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    (hsmall : 2 * qp * (B * (∫ x, G x ∂torusHaar d) / N + B * etaFun G (B / N)) ≤
      Real.exp (-(B * qp * ∫ x, G x ∂torusHaar d)) / 2)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    varP (repLaw (heatSmooth G ε) β q) f ≤
      2 * Real.exp (B * qp * ∫ x, G x ∂torusHaar d) * jumpEnergy (heatSmooth G ε) β q f := by
  have hs := Std.heat hGm hG0 hGe hGi ε hβ0 hqm hq hq1
  set x := B * qp * ∫ x, G x ∂torusHaar d with hx
  have he0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hcoer : ∀ g : Config d N → ℝ, Measurable g → (∃ C, ∀ X, |g X| ≤ C) →
      Real.exp (-x) / 2 * jumpEnergy (heatSmooth G ε) β q g ≤
        ∫ X, jumpGen (heatSmooth G ε) β q g X ^ 2 ∂repLaw (heatSmooth G ε) β q := by
    intro g hgm hgb
    have hE0 := hs.jumpEnergy_nonneg ⟨hgm, hgb⟩
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hE0)
      (coercivity_heat hGm hG0 hGe hGi hGF B qp ε hβ0 hβB hqm hq hq1 ⟨hgm, hgb⟩)
    linarith
  have h := hs.varP_le_of_coercive (by positivity) hcoer ⟨hfm, hfb⟩
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * Real.exp x)
  calc varP (repLaw (heatSmooth G ε) β q) f
      = 2 * Real.exp x * (Real.exp (-x) / 2 * varP (repLaw (heatSmooth G ε) β q) f) := by
        linear_combination (-(varP (repLaw (heatSmooth G ε) β q) f)) * h1
    _ ≤ _ := h2

end Helpers

/-! ### The proposition -/

section Public

/-- (2.13), uniform in `0 ≤ β ≤ B`, `N`, the references and the heat time. -/
theorem replacement_coercivity {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G)
    (B qp : ℝ) (ε : ℝ≥0) (N : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    (Real.exp (-(B * qp * ∫ x, G x ∂torusHaar d)) -
        2 * qp * (B * (∫ x, G x ∂torusHaar d) / N + B * etaFun G (B / N))) *
        jumpEnergy (heatSmooth G ε) β q f ≤
      ∫ X, jumpGen (heatSmooth G ε) β q f X ^ 2 ∂repLaw (heatSmooth G ε) β q :=
  coercivity_heat hGm hG0 hGe hGi hGF B qp ε hβ0 hβB hqm hq hq1 ⟨hfm, hfb⟩

/-- (2.14): a finite `N_B` depending only on `B, q₊, G`. -/
theorem replacement_gap {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G)
    (B qp : ℝ) :
    ∃ NB : ℕ, ∀ (ε : ℝ≥0) (N : ℕ), NB ≤ N → ∀ (β : ℝ), 0 ≤ β → β ≤ B →
      ∀ (q : Fin N → Torus d → ℝ), (∀ i, Measurable (q i)) →
        (∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) → (∀ i, ∫ z, q i z ∂torusHaar d = 1) →
      ∀ (f : Config d N → ℝ), Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
        varP (repLaw (heatSmooth G ε) β q) f ≤
          2 * Real.exp (B * qp * ∫ x, G x ∂torusHaar d) * jumpEnergy (heatSmooth G ε) β q f := by
  set c := ∫ x, G x ∂torusHaar d with hc
  -- `η(B/n) → 0`
  have hη : Tendsto (fun n : ℕ => etaFun G (B / n)) atTop (𝓝 0) := by
    rcases le_or_gt B 0 with hB | hB
    · have : (fun n : ℕ => etaFun G (B / n)) = fun _ => 0 := funext fun n => by
        have hn : ¬ 0 < B / n := not_lt.2 (div_nonpos_of_nonpos_of_nonneg hB (Nat.cast_nonneg n))
        unfold etaFun
        simp only [hn, ↓reduceIte]
      rw [this]; exact tendsto_const_nhds
    · have h1 : Tendsto (fun n : ℕ => B / n) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat B, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_pos hB (by exact_mod_cast hn)
      exact (tendsto_etaFun' hGm hG0 hGi).comp h1
  have hF : Tendsto (fun n : ℕ => 2 * qp * (B * c / n + B * etaFun G (B / n))) atTop
      (𝓝 (2 * qp * (0 + B * 0))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (B * c)).add (hη.const_mul B)).const_mul _
  rw [mul_zero, add_zero, mul_zero] at hF
  have hpos : 0 < Real.exp (-(B * qp * c)) / 2 := by positivity
  obtain ⟨NB, hNB⟩ := eventually_atTop.1 ((tendsto_order.1 hF).2 _ hpos)
  refine ⟨NB, fun ε N hN β hβ0 hβB q hqm hq hq1 f hfm hfb => ?_⟩
  exact gap_of_coef hGm hG0 hGe hGi hGF B qp ε hβ0 hβB hqm hq hq1 (hNB N hN).le hfm hfb

/-- (2.14) with the explicit threshold for `G ∈ L²`. -/
theorem replacement_gap_explicit {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (hGF : FourierNonneg G)
    (hG2 : MemLp G 2 (torusHaar d)) (B qp : ℝ) (NB : ℕ) (hNB2 : 2 ≤ NB)
    (hNB : 2 * qp * Real.exp (B * qp * ∫ x, G x ∂torusHaar d) *
      (2 * B * (∫ x, G x ∂torusHaar d) + B ^ 2 * ∫ x, G x ^ 2 ∂torusHaar d) ≤ NB) :
    ∀ (ε : ℝ≥0) (N : ℕ), NB ≤ N → ∀ (β : ℝ), 0 ≤ β → β ≤ B →
      ∀ (q : Fin N → Torus d → ℝ), (∀ i, Measurable (q i)) →
        (∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) → (∀ i, ∫ z, q i z ∂torusHaar d = 1) →
      ∀ (f : Config d N → ℝ), Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
        varP (repLaw (heatSmooth G ε) β q) f ≤
          2 * Real.exp (B * qp * ∫ x, G x ∂torusHaar d) * jumpEnergy (heatSmooth G ε) β q f := by
  intro ε N hN β hβ0 hβB q hqm hq hq1 f hfm hfb
  refine gap_of_coef hGm hG0 hGe hGi hGF B qp ε hβ0 hβB hqm hq hq1 ?_ hfm hfb
  set c := ∫ x, G x ∂torusHaar d with hc
  set S := ∫ x, G x ^ 2 ∂torusHaar d with hS
  have hN1 : 0 < N := lt_of_lt_of_le (by norm_num) (hNB2.trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  have hqp : 0 ≤ qp := ((hq ⟨0, hN1⟩ 0).1).trans (hq ⟨0, hN1⟩ 0).2
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have hc0 : 0 ≤ c := integral_nonneg hG0
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  -- `η(B/N) ≤ (B/N) S / 2`
  have hη : etaFun G (B / N) ≤ B / N * S / 2 := by
    unfold etaFun
    split_ifs with h
    · rw [div_le_iff₀ h]
      have := rfun_le_sq' hGm hG0 hG2 h.le
      nlinarith
    · exact div_nonneg (mul_nonneg (div_nonneg hB0 hNpos.le) hS0) zero_le_two
  have hF : 2 * qp * (B * c / N + B * etaFun G (B / N)) ≤
      qp * (2 * B * c + B ^ 2 * S) / N := by
    have h1 := mul_le_mul_of_nonneg_left hη hB0
    have h2 : 2 * qp * (B * c / N + B * (B / N * S / 2)) = qp * (2 * B * c + B ^ 2 * S) / N := by
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine hF.trans ?_
  rw [div_le_div_iff₀ hNpos two_pos]
  set x := B * qp * c with hx
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hK : 0 ≤ qp * (2 * B * c + B ^ 2 * S) := by positivity
  have hNB' : 2 * qp * Real.exp x * (2 * B * c + B ^ 2 * S) ≤ N :=
    hNB.trans (by exact_mod_cast hN)
  have h3 := mul_le_mul_of_nonneg_right hNB' (Real.exp_pos (-x)).le
  have e : 2 * qp * Real.exp x * (2 * B * c + B ^ 2 * S) * Real.exp (-x) =
      qp * (2 * B * c + B ^ 2 * S) * 2 := by
    linear_combination (2 * qp * (2 * B * c + B ^ 2 * S)) * h1
  rw [e] at h3
  linarith

/-- (2.15): every `N`, no Fourier positivity, uniform under heat convolution. -/
theorem replacement_finite_gap {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGi : Integrable G (torusHaar d)) (B qp : ℝ) :
    ∀ (ε : ℝ≥0) (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B →
      ∀ (q : Fin N → Torus d → ℝ), (∀ i, Measurable (q i)) →
        (∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) → (∀ i, ∫ z, q i z ∂torusHaar d = 1) →
      ∀ (f : Config d N → ℝ), Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
        varP (repLaw (heatSmooth G ε) β q) f ≤
          4 * N * Real.exp (B * qp * (∫ x, G x ∂torusHaar d) * (3 * N - 1) / 2) *
            jumpEnergy (heatSmooth G ε) β q f := by
  intro ε N β hβ0 hβB q hqm hq hq1 f hfm hfb
  have h := (Std.heat hGm hG0 hGe hGi ε hβ0 hqm hq hq1).finite_gap hβB ⟨hfm, hfb⟩
  rwa [integral_heatSmooth hGm hG0 hGi ε] at h

end Public

end UniformLSI.Lib.ReplGap
