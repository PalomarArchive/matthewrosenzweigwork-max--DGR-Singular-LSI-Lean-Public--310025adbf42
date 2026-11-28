import RieszPoincare.Providers.WholeTail.Kraichnan.FiniteBound
import RieszPoincare.Providers.WholeTail.ChoiceOfA

/-!
# `eq:weighted-force` and the unconditional core of `prop:whole-tail`

`weightedForce : WeightedForce` (source L2160–L2171), with `t = (s+d)/2`, `ξ = 2+s−t` and
`c, c₁, C` from `eq:whole-softmax-pair` (`softmaxPair_trunc`).  For `β > 0` the bound is the
`M → ∞` limit of `finiteCutoff_bound` (`tendsto_integral_errM`); for `β = 0` the left side is `0`.
`wholeTailCore : WholeTailCore` follows from `wholeTailCore_of_weightedForce`.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP RieszPoincare.WholeTail.Kraichnan
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail

lemma final_arith {m cI Λ B b C β a E I0 IA : ℝ} (hm : 0 ≤ m) (hcI : 0 ≤ cI) (hΛ : 0 ≤ Λ)
    (hB : 0 ≤ B) (hb : 0 < b) (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hE : 0 ≤ E) (hI0 : 0 ≤ I0) (hIA : 0 ≤ IA) :
    m * cI * (2 * E + a ^ 2 / 2 * I0) + cI * Λ * (m * I0 + a / 2 * IA) + 2 * β * b * C * I0 ≤
      (2 * m * cI + m * cI + 2 * b * C + cI) * (E + (1 + Λ + B) * I0 + a * Λ * IA) := by
  set K := 2 * m * cI + m * cI + 2 * b * C + cI with hK
  have hmc : 0 ≤ m * cI := mul_nonneg hm hcI
  have hbC : 0 ≤ b * C := mul_nonneg hb.le hC
  have k1 : 2 * m * cI ≤ K := by rw [hK]; linarith
  have k2 : m * cI * (a ^ 2 / 2) ≤ K := by
    have : a ^ 2 ≤ 1 := by nlinarith
    have : m * cI * (a ^ 2 / 2) ≤ m * cI := by nlinarith
    rw [hK]; linarith
  have k3 : cI * m ≤ K := by rw [hK]; nlinarith
  have k4 : cI / 2 ≤ K := by rw [hK]; linarith
  have k5 : 2 * β * b * C ≤ K * B := by
    have h1 : 2 * β * b * C ≤ 2 * B * (b * C) := by nlinarith
    have h2 : 2 * b * C ≤ K := by rw [hK]; linarith
    nlinarith
  have f1 : 2 * m * cI * E ≤ K * E := mul_le_mul_of_nonneg_right k1 hE
  have f2 : m * cI * (a ^ 2 / 2) * I0 ≤ K * I0 := mul_le_mul_of_nonneg_right k2 hI0
  have f3 : cI * m * (Λ * I0) ≤ K * (Λ * I0) :=
    mul_le_mul_of_nonneg_right k3 (mul_nonneg hΛ hI0)
  have f4 : cI / 2 * (a * Λ * IA) ≤ K * (a * Λ * IA) :=
    mul_le_mul_of_nonneg_right k4 (mul_nonneg (mul_nonneg ha0 hΛ) hIA)
  have f5 : 2 * β * b * C * I0 ≤ K * B * I0 := mul_le_mul_of_nonneg_right k5 hI0
  have e1 : m * cI * (2 * E + a ^ 2 / 2 * I0) + cI * Λ * (m * I0 + a / 2 * IA) +
      2 * β * b * C * I0 = 2 * m * cI * E + m * cI * (a ^ 2 / 2) * I0 + cI * m * (Λ * I0) +
        cI / 2 * (a * Λ * IA) + 2 * β * b * C * I0 := by ring
  have e2 : K * (E + (1 + Λ + B) * I0 + a * Λ * IA) =
      K * E + K * I0 + K * (Λ * I0) + K * (a * Λ * IA) + K * B * I0 := by ring
  rw [e1, e2]
  linarith

/-- **`eq:weighted-force`.** -/
theorem weightedForce : WeightedForce := by
  intro d s b B lam C₀ Λ hP
  obtain ⟨hd2, hs, hsd, hb, hB, hlam⟩ := hP
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  set t : ℝ := (s + ((n + 1 : ℕ) : ℝ)) / 2 with ht
  have hst : s < t := by rw [ht]; linarith
  have htd : t < ((n + 1 : ℕ) : ℝ) := by rw [ht]; linarith
  set ξ : ℝ := 2 + s - t with hξ
  have hξ0 : 0 < ξ := by rw [hξ]; push_cast at hs htd ⊢; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  obtain ⟨c, c₁, C, hc, hc₁, -, hC, hpair⟩ := softmaxPair_trunc hn hs hst htd hξ
  have hcI : 0 ≤ cInf n ξ := (cM_nonneg (n := n) ξ 1).trans (cM_le_cInf hξ0 1)
  set K := 2 * (n + 1) * cInf n ξ + (n + 1) * cInf n ξ + 2 * b * C + cInf n ξ with hK
  refine ⟨t, c₁, (b * c)⁻¹ * K, hst, htd, hc₁, ?_⟩
  intro a ha0 ha1 N hN2 β hβ0 hβB V hV f hf hfc P
  have hN : 0 < N := by omega
  have hΛ : 0 ≤ Λ := by
    have := hV.2.2.1 0
    have h1 := one_le_bracket (0 : OneParticle (n + 1))
    nlinarith [norm_nonneg (gradient V 0)]
  set I0 := ∫ X, f X ^ 2 ∂P
  set IA := ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P
  set En := PhysicalEnergy P f
  have hI0 : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ En := integral_nonneg fun X => sq_nonneg _
  have hAn : ∀ X : ParticleConfig (n + 1) N, 1 ≤ softmaxMean a (radii X) := by
    intro X
    calc (1 : ℝ) = ∑ i, softmaxWeight a (radii X) i * 1 := by
          simp [sum_softmaxWeight hN]
      _ ≤ softmaxMean a (radii X) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (one_le_bracket _) (softmaxWeight_pos hN a _ i).le
  have hIA : 0 ≤ IA := integral_nonneg fun X =>
    mul_nonneg (sq_nonneg _) (by linarith [hAn X])
  rcases hβ0.eq_or_lt with hβ | hβ
  · -- `β = 0`: the left side vanishes
    subst hβ
    simp
  -- `β > 0`
  set Bnd := (n + 1) * cInf n ξ * (2 * En + a ^ 2 / 2 * I0) +
    cInf n ξ * Λ * ((n + 1) * I0 + a / 2 * IA) + 2 * β * b * C * I0
  have key : ∀ k : ℕ, ∫⁻ X, ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X)) ∂P
      ≤ ENNReal.ofReal (Bnd + β * b / N * (s * (n + s + 2)) *
          ∫ X, errM n N ξ s ((k : ℝ) + 1) a f X ∂P) := fun k =>
    finiteCutoff_bound hn hN hs0 hξ hξ0 hξ2 htd hb hβ ha0.le ha1 hC hc.le hpair
      (M := (k : ℝ) + 1) (by have := k.cast_nonneg (α := ℝ); linarith) hV hf hfc
  have hT : Tendsto (fun k : ℕ => ENNReal.ofReal (Bnd + β * b / N * (s * (n + s + 2)) *
      ∫ X, errM n N ξ s ((k : ℝ) + 1) a f X ∂P)) atTop (𝓝 (ENNReal.ofReal Bnd)) := by
    have h := (tendsto_integral_errM hN hn hξ hξ0 hξ2 hs0 (by positivity : 0 ≤ β * b * s) htd
      (hV.1.of_le (by norm_cast)) hf.continuous hfc a).const_mul (β * b / N * (s * (n + s + 2)))
    have h2 := (tendsto_const_nhds (x := Bnd)).add h
    rw [mul_zero, add_zero] at h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  have hlim := ge_of_tendsto' hT key
  -- rescale by `(bc)⁻¹`
  have hbc : 0 < b * c := mul_pos hb hc
  have hscale : ∀ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) =
      ENNReal.ofReal (b * c)⁻¹ *
        ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X)) := by
    intro X
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hbc.le)]
    congr 1; field_simp
  simp_rw [hscale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (b := ENNReal.ofReal (b * c)⁻¹ * ENNReal.ofReal Bnd) (by gcongr) ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hbc.le), mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hbc.le))
  -- `Bnd ≤ K (E + (1+Λ+B) E[f²] + aΛ E[f²A_N])`
  simp only [Bnd, hK]
  exact final_arith (by positivity) hcI hΛ hB hb hC hβ.le hβB ha0.le ha1 hEn hI0 hIA

/-- **`prop:whole-tail` on `C_c^∞` tests, unconditionally.** -/
theorem wholeTailCore : WholeTailCore := wholeTailCore_of_weightedForce weightedForce

end RieszPoincare.WholeTail
