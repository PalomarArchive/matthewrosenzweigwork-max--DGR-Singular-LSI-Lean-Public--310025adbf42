module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.PairCond
public import UniformLSI.Lib.SmallStrength.CovMain
public import UniformLSI.Lib.Reveal.Revelation

/-!
# The small integrated strength theorem

`pairUpper_iff_rnDeriv`, `pinned_pairBound`, `small_strength`
(`thm:common-small-strength`).  Namespace `UniformLSI.Lib.SmallStrength`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI UniformLSI.Lib.Reveal

noncomputable section

/-- the pair-density bound `μ ≤ c • ν` is the same as `μ ≪ ν` with `dμ/dν ≤ c` a.e. -/
theorem pairUpper_iff_rnDeriv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [SigmaFinite μ] [SigmaFinite ν] (c : ℝ≥0∞) :
    μ ≤ c • ν ↔ μ ≪ ν ∧ ∀ᵐ z ∂ν, μ.rnDeriv ν z ≤ c := by
  constructor
  · intro h
    have hac : μ ≪ ν := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
      have := h s
      rw [Measure.smul_apply, smul_eq_mul, hs0, mul_zero] at this
      exact le_antisymm this bot_le
    refine ⟨hac, ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν)
      fun s hs _ => ?_⟩
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    have := h s
    rwa [Measure.smul_apply, smul_eq_mul] at this
  · rintro ⟨hac, hle⟩
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul, ← Measure.setLIntegral_rnDeriv hac s, ← setLIntegral_const]
    exact setLIntegral_mono_ae' hs (hle.mono fun z hz _ => hz)

/-- the denominator of the smallness constant `b₀` -/
def Sig (M D : ℝ) : ℝ :=
  4 * M + 2 * C0 M D + 16 * M * D + 64 * (16 * M * (1 + 4 * M) + 8 * M) + 1

/-- the smallness constant `b₀` -/
def b0 (M D : ℝ) : ℝ := 1 / Sig M D

theorem b0_facts {M D : ℝ} (hM : 1 ≤ M) (hD : 1 ≤ D) :
    0 < b0 M D ∧ Sm M D (b0 M D) ∧ Aconst M (b0 M D) * b0 M D ≤ 1 / 4 := by
  have hM0 : 0 ≤ M := by linarith
  have hC0 : 0 ≤ C0 M D := by unfold C0; nlinarith [sq_nonneg (2 * M)]
  have ht0 : 0 ≤ 16 * M * (1 + 4 * M) + 8 * M := by positivity
  have hSig : 1 ≤ Sig M D := by
    unfold Sig
    have : 0 ≤ 16 * M * D := by positivity
    nlinarith
  have hSpos : 0 < Sig M D := by linarith
  set b := b0 M D with hb
  have hbS : b * Sig M D = 1 := by rw [hb, b0]; field_simp
  have hb0 : 0 < b := by rw [hb, b0]; positivity
  have hb1 : b ≤ 1 := by
    rw [hb, b0, div_le_one hSpos]; exact hSig
  -- every term of `Sig` is dominated
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ Sig M D → x * b ≤ 1 := fun x hx hxS => by
    calc x * b ≤ Sig M D * b := mul_le_mul_of_nonneg_right hxS hb0.le
      _ = 1 := by rw [mul_comm]; exact hbS
  have h4M : 4 * M ≤ Sig M D := by unfold Sig; nlinarith [mul_nonneg hM0 (by linarith : (0:ℝ) ≤ D)]
  have hC : 2 * C0 M D ≤ Sig M D := by unfold Sig; nlinarith [mul_nonneg hM0 (by linarith : (0:ℝ) ≤ D)]
  have hMD : 16 * M * D ≤ Sig M D := by unfold Sig; nlinarith [mul_nonneg hM0 (by linarith : (0:ℝ) ≤ D)]
  have ht : 64 * (16 * M * (1 + 4 * M) + 8 * M) ≤ Sig M D := by
    unfold Sig; nlinarith [mul_nonneg hM0 (by linarith : (0:ℝ) ≤ D)]
  have h64 := key _ (by positivity) ht
  have hE : (16 * M * (1 + 4 * M) * b + 8 * M) ≤ 16 * M * (1 + 4 * M) + 8 * M := by
    have : 0 ≤ 16 * M * (1 + 4 * M) := by positivity
    nlinarith
  have hEb : (16 * M * (1 + 4 * M) * b + 8 * M) * b ≤ 1 / 64 := by
    calc (16 * M * (1 + 4 * M) * b + 8 * M) * b
        ≤ (16 * M * (1 + 4 * M) + 8 * M) * b := mul_le_mul_of_nonneg_right hE hb0.le
      _ ≤ 1 / 64 := by linarith
  refine ⟨hb0, ⟨hM0, hb0.le, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := key _ (by positivity) h4M; nlinarith
  · have := key _ (by positivity) hC; nlinarith
  · have := key _ (by positivity) hMD; nlinarith
  · linarith
  · unfold Aconst; nlinarith

/-- the working constants (with `M' = max M 1`, `D' = max D 1`) -/
def bb (M D : ℝ) : ℝ := b0 (max M 1) (max D 1)

/-- the working constant `A` -/
def AA (M D : ℝ) : ℝ := Aconst (max M 1) (bb M D)

theorem bb_facts (M D : ℝ) :
    0 < bb M D ∧ Sm (max M 1) (max D 1) (bb M D) ∧ AA M D * bb M D ≤ 1 / 4 :=
  b0_facts (le_max_right _ _) (le_max_right _ _)

theorem AA_nonneg (M D : ℝ) : 0 ≤ AA M D := by
  have h1 : 1 ≤ max M 1 := le_max_right _ _
  have hb := (bb_facts M D).1
  unfold AA Aconst
  have : 0 ≤ 16 * max M 1 * (1 + 4 * max M 1) * bb M D := by positivity
  nlinarith

theorem pinned_aux (M D : ℝ) (d N k J : ℕ) (v : Torus d → ℝ) (hvm : Measurable v)
    (hv0 : ∀ x, 0 ≤ v x) (hve : ∀ x, v (-x) = v x) (hvi : Integrable v (torusHaar d))
    (hconv : ∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x)
    (q : Fin k → Torus d → ℝ) (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hqM : ∀ i x, q i x ≤ M) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    (pin : Fin J → Torus d) (γ : Fin J → ℝ) (hγ : ∀ l, 0 ≤ γ l)
    (hcharge : ∑ l, γ l ≤ (N : ℝ) - k) (hNa : (N : ℝ) * a₁ v ≤ bb M D)
    (P : Measure (Config d k)) [IsProbabilityMeasure P] (hP : P = pinnedLaw v γ pin q) :
    PairUpper (AA M D * a₁ v) P ∧
      PairBound (X := fun _ : Fin k => Torus d) (AA M D * a₁ v) P := by
  obtain ⟨hbpos, hSm, -⟩ := bb_facts M D
  have hD' : 1 ≤ max D 1 := le_max_right _ _
  have hv : VOk v := ⟨hvm, hv0, hve, hvi⟩
  have hqM' : ∀ i x, q i x ≤ max M 1 := fun i x => (hqM i x).trans (le_max_left _ _)
  have hok := pinData_ok hv (M := max M 1) γ hγ pin q hqm hq0 hqM' hq1
  set G := pinData v γ pin q with hG
  have ha₁0 : 0 ≤ a₁ v := integral_nonneg hv0
  have hbud0 : (∫ u, G.φ u ∂torusHaar d) + k * a₁ v ≤ bb M D := by
    rw [integral_pinData_φ hv]
    have : (∑ l, γ l) + k ≤ N := by linarith
    calc (∑ l, γ l) * a₁ v + k * a₁ v = ((∑ l, γ l) + k) * a₁ v := by ring
      _ ≤ N * a₁ v := mul_le_mul_of_nonneg_right this ha₁0
      _ ≤ bb M D := hNa
  have hbud : Bud G (bb M D) := by
    unfold Bud
    have hc : (G.S.card : ℝ) = k := by
      show ((Finset.univ : Finset (Fin k)).card : ℝ) = k
      simp
    rw [hc]; exact hbud0
  have hconv' : ∀ᵐ x ∂torusHaar d, convH G.v x ≤ max D 1 * aH G.v * hFun G.v x :=
    hconv.mono fun y hy => by
      have h1 : D * aH v * hFun v y ≤ max D 1 * aH v * hFun v y := by
        have := aH_nonneg hv
        have := hFun_nonneg hv y
        have : D ≤ max D 1 := le_max_left _ _
        nlinarith [mul_nonneg ‹0 ≤ aH v› ‹0 ≤ hFun v y›]
      exact hy.trans h1
  have hCx : Cx G (max M 1) (bb M D) (max D 1) :=
    { good := { toOk := hok, bud := hbud
                Mb := by have := hSm.hMb; have := hSm.hb0; nlinarith }
      hD := hD'
      conv := hconv' }
  have hQ : P = Qm G := hP.trans (pinnedLaw_eq_Qm hve γ pin q)
  subst hQ
  refine ⟨fun i j hij => ?_, ?_⟩
  · exact pair_upper_core hCx hSm (Finset.mem_univ i) (Finset.mem_univ j) hij
  · exact pairBound_gibbs hok rfl hD' hSm hconv' hbud0

/-- the pair-density bound for the pinned law (constants depend only on `M, D`) -/
theorem pinned_pairBound (M D : ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (d N k J : ℕ), k ≤ N → ∀ (v : Torus d → ℝ),
      Measurable v → (∀ x, 0 ≤ v x) → (∀ x, v (-x) = v x) → Integrable v (torusHaar d) →
      (∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) →
      ∀ (q : Fin k → Torus d → ℝ), (∀ i, Measurable (q i)) → (∀ i x, 0 ≤ q i x) →
      (∀ i x, q i x ≤ M) → (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (pin : Fin J → Torus d) (γ : Fin J → ℝ), (∀ l, 0 ≤ γ l) →
      ∑ l, γ l ≤ (N : ℝ) - k → (N : ℝ) * a₁ v ≤ b₀ →
      ∀ (P : Measure (Config d k)) [IsProbabilityMeasure P], P = pinnedLaw v γ pin q →
        PairUpper (A * a₁ v) P ∧ PairBound (X := fun _ : Fin k => Torus d) (A * a₁ v) P :=
  ⟨bb M D, (bb_facts M D).1, AA M D, AA_nonneg M D,
    fun d N k J _ v hvm hv0 hve hvi hconv q hqm hq0 hqM hq1 pin γ hγ hc hNa P _ hP =>
      pinned_aux M D d N k J v hvm hv0 hve hvi hconv q hqm hq0 hqM hq1 pin γ hγ hc hNa P hP⟩

/-- **Small integrated strength** (`thm:common-small-strength`). -/
theorem small_strength (M D : ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (d N k J : ℕ), k ≤ N → ∀ (v : Torus d → ℝ),
      Measurable v → (∀ x, 0 ≤ v x) → (∀ x, v (-x) = v x) → Integrable v (torusHaar d) →
      (∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) →
      ∀ (q : Fin k → Torus d → ℝ), (∀ i, Measurable (q i)) → (∀ i x, 0 ≤ q i x) →
      (∀ i x, q i x ≤ M) → (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (pin : Fin J → Torus d) (γ : Fin J → ℝ), (∀ l, 0 ≤ γ l) →
      ∑ l, γ l ≤ (N : ℝ) - k → (N : ℝ) * a₁ v ≤ b₀ →
      ∀ (P : Measure (Config d k)) [IsProbabilityMeasure P], P = pinnedLaw v γ pin q →
        PairUpper (A * a₁ v) P ∧
          ∀ (F : Config d k → ℝ≥0) (hFm : Measurable F),
            Integrable (fun x => (F x : ℝ)) P →
              entropyExt P F hFm.aemeasurable ≤
                ENNReal.ofReal (Real.exp (4 * A * k * a₁ v)) *
                  ∑ i : Fin k, ∫⁻ xA, condEnt (X := fun _ : Fin k => Torus d) P F hFm {i}ᶜ xA
                    ∂(splitMeasure (X := fun _ : Fin k => Torus d) P {i}ᶜ).fst := by
  refine ⟨bb M D, (bb_facts M D).1, AA M D, AA_nonneg M D, ?_⟩
  intro d N k J hk v hvm hv0 hve hvi hconv q hqm hq0 hqM hq1 pin γ hγ hc hNa P _ hP
  obtain ⟨hU, hB⟩ := pinned_aux M D d N k J v hvm hv0 hve hvi hconv q hqm hq0 hqM hq1 pin γ
    hγ hc hNa P hP
  refine ⟨hU, fun F hFm hFi => ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · subst hk0
    have hB0 : PairBound (X := fun _ : Fin 0 => Torus d) 0 P :=
      fun A => Filter.Eventually.of_forall fun xA i => i.elim0
    refine (revelation (X := fun _ : Fin 0 => Torus d) le_rfl (by norm_num) P hB0 F hFm hFi).trans ?_
    refine mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal ?_
    simp
  · have ha₁0 : 0 ≤ a₁ v := integral_nonneg hv0
    have hAa : AA M D * a₁ v ≤ 1 / 4 := by
      have h1 : a₁ v ≤ bb M D := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hk1.trans_le hk
        calc a₁ v = 1 * a₁ v := by ring
          _ ≤ N * a₁ v := mul_le_mul_of_nonneg_right this ha₁0
          _ ≤ bb M D := hNa
      calc AA M D * a₁ v ≤ AA M D * bb M D := mul_le_mul_of_nonneg_left h1 (AA_nonneg M D)
        _ ≤ 1 / 4 := (bb_facts M D).2.2
    have hδ0 : 0 ≤ AA M D * a₁ v := mul_nonneg (AA_nonneg M D) ha₁0
    refine (revelation hδ0 (by linarith) P hB F hFm hFi).trans ?_
    refine mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal ?_
    have := revelation_coeff_le_exp hδ0 hAa hk1
    have e : 4 * (k : ℝ) * (AA M D * a₁ v) = 4 * AA M D * k * a₁ v := by ring
    rwa [e] at this

end

end UniformLSI.Lib.SmallStrength
