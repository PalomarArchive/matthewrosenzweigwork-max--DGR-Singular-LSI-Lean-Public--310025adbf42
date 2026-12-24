module

public import Mathlib
public import UniformLSI.Lib.Reveal.PairReal

/-!
# Common pair lemma (`lem:common-pair-entropy`)

`pair_entropy_sharp`, `pair_entropy_le`.  Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

section Aux

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma integral_comp_fst (π : Measure (α × β)) {F : α → ℝ} (hF : AEStronglyMeasurable F π.fst) :
    ∫ p, F p.1 ∂π = ∫ x, F x ∂π.fst :=
  (integral_map measurable_fst.aemeasurable hF).symm

lemma integral_comp_snd (π : Measure (α × β)) {F : β → ℝ} (hF : AEStronglyMeasurable F π.snd) :
    ∫ p, F p.2 ∂π = ∫ y, F y ∂π.snd :=
  (integral_map measurable_snd.aemeasurable hF).symm

lemma integrable_comp_fst (π : Measure (α × β)) {F : α → ℝ} (hF : Integrable F π.fst) :
    Integrable (fun p => F p.1) π :=
  (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).mp hF

lemma integrable_comp_snd (π : Measure (α × β)) {F : β → ℝ} (hF : Integrable F π.snd) :
    Integrable (fun p => F p.2) π :=
  (integrable_map_measure hF.aestronglyMeasurable measurable_snd.aemeasurable).mp hF

/-- Donsker-Varadhan lower bound for `H(S | π)` via tilting and Gibbs' inequality. -/
lemma dv_bound {γ : Type*} [MeasurableSpace γ] (π S : Measure γ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure S] (hSπ : S ≪ π) (hint : Integrable (llr S π) S) (w : γ → ℝ)
    (hwS : Integrable w S) (hwπ : Integrable (fun x => Real.exp (w x)) π) :
    ∫ x, w x ∂S - Real.log (∫ x, Real.exp (w x) ∂π) ≤ ∫ x, llr S π x ∂S := by
  have hT : IsProbabilityMeasure (π.tilted w) := isProbabilityMeasure_tilted hwπ
  have hST : S ≪ π.tilted w := hSπ.trans (absolutelyContinuous_tilted hwπ)
  have hint' := integrable_llr_tilted_right hSπ hwS hint hwπ
  have h0 := integral_llr_add_sub_measure_univ_nonneg hST hint'
  rw [integral_llr_tilted_right hSπ hwS hwπ hint] at h0
  simp only [probReal_univ] at h0
  linarith

end Aux

section Pair

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Key estimate `Z = π(fg) ≤ 1 + δ (H₁ + H₂)` (source: integrating `eq:common-entropy-product`). -/
lemma pair_Z_le {δ : ℝ} (hδ0 : 0 ≤ δ) (π : Measure (α × β)) [IsProbabilityMeasure π]
    (hπ : π ≤ ENNReal.ofReal (1 + δ) • π.fst.prod π.snd)
    (f : α → ℝ) (g : β → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hf1 : Integrable f π.fst) (hg1 : Integrable g π.snd)
    (hfI : ∫ x, f x ∂π.fst = 1) (hgI : ∫ y, g y ∂π.snd = 1)
    (hfk : Integrable (fun x => klFun (f x)) π.fst)
    (hgk : Integrable (fun y => klFun (g y)) π.snd) :
    Integrable (fun p : α × β => f p.1 * g p.2) π ∧
    ∫ p, f p.1 * g p.2 ∂π ≤
      1 + δ * (∫ x, klFun (f x) ∂π.fst + ∫ y, klFun (g y) ∂π.snd) := by
  set μ := π.fst with hμ
  set ν := π.snd with hν
  have hc : ENNReal.ofReal (1 + δ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmono : ∀ h : α × β → ℝ, Integrable h (μ.prod ν) → Integrable h π := fun h hh =>
    (hh.smul_measure hc).mono_measure hπ
  have hprod : Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := hf1.mul_prod hg1
  have hprodπ := hmono _ hprod
  -- the nonnegative integrand
  set φ : α × β → ℝ := fun p => (f p.1 - 1) * (g p.2 - 1) + klFun (f p.1) + klFun (g p.2) with hφ
  have hφ0 : ∀ p, 0 ≤ φ p := fun p => klFun_pair_ineq (hf0 _) (hg0 _)
  have hI1 : Integrable (fun p : α × β => (f p.1 - 1) * (g p.2 - 1)) (μ.prod ν) :=
    Integrable.mul_prod (f := fun x => f x - 1) (g := fun y => g y - 1)
      (hf1.sub (integrable_const _)) (hg1.sub (integrable_const _))
  have hI2 : Integrable (fun p : α × β => klFun (f p.1)) (μ.prod ν) := by
    simpa using Integrable.mul_prod (f := fun x => klFun (f x)) (g := fun _ : β => (1 : ℝ))
      hfk (integrable_const _)
  have hI3 : Integrable (fun p : α × β => klFun (g p.2)) (μ.prod ν) := by
    simpa using Integrable.mul_prod (f := fun _ : α => (1 : ℝ)) (g := fun y => klFun (g y))
      (integrable_const _) hgk
  have hφi : Integrable φ (μ.prod ν) := (hI1.add hI2).add hI3
  -- integral over the product measure
  have hint_prod : ∫ p, φ p ∂(μ.prod ν) =
      ∫ x, klFun (f x) ∂μ + ∫ y, klFun (g y) ∂ν := by
    simp only [hφ]
    have hI12 : Integrable (fun p : α × β => (f p.1 - 1) * (g p.2 - 1) + klFun (f p.1))
      (μ.prod ν) := hI1.add hI2
    rw [integral_add hI12 hI3, integral_add hI1 hI2]
    have e1 : ∫ p : α × β, (f p.1 - 1) * (g p.2 - 1) ∂(μ.prod ν) = 0 := by
      rw [integral_prod_mul (fun x => f x - 1) (fun y => g y - 1)]
      rw [integral_sub hf1 (integrable_const _), hfI]
      simp
    have e2 := integral_fun_fst (μ := μ) (ν := ν) (fun x => klFun (f x))
    have e3 := integral_fun_snd (μ := μ) (ν := ν) (fun y => klFun (g y))
    simp only [probReal_univ, one_smul] at e2 e3
    rw [e1, e2, e3]; ring
  -- integral over `π`
  have hfπ : Integrable (fun p : α × β => f p.1) π := integrable_comp_fst π hf1
  have hgπ : Integrable (fun p : α × β => g p.2) π := integrable_comp_snd π hg1
  have hint_pi : ∫ p, φ p ∂π =
      ∫ p, f p.1 * g p.2 ∂π - 1 + (∫ x, klFun (f x) ∂μ + ∫ y, klFun (g y) ∂ν) := by
    have hk1 : Integrable (fun p : α × β => klFun (f p.1)) π := integrable_comp_fst π hfk
    have hk2 : Integrable (fun p : α × β => klFun (g p.2)) π := integrable_comp_snd π hgk
    have hs : ∀ p : α × β, φ p = (f p.1 * g p.2 - f p.1 - g p.2 + 1) +
        klFun (f p.1) + klFun (g p.2) := fun p => by simp only [hφ]; ring
    simp only [hs]
    have hB1 : Integrable (fun p : α × β => f p.1 * g p.2 - f p.1) π := hprodπ.sub hfπ
    have hB2 : Integrable (fun p : α × β => f p.1 * g p.2 - f p.1 - g p.2) π := hB1.sub hgπ
    have hA : Integrable (fun p : α × β => f p.1 * g p.2 - f p.1 - g p.2 + 1) π :=
      hB2.add (integrable_const _)
    have hA1 : Integrable (fun p : α × β => f p.1 * g p.2 - f p.1 - g p.2 + 1 + klFun (f p.1)) π :=
      hA.add hk1
    rw [integral_add hA1 hk2, integral_add hA hk1,
      integral_add hB2 (integrable_const _),
      integral_sub hB1 hgπ, integral_sub hprodπ hfπ,
      integral_comp_fst π hf1.aestronglyMeasurable, integral_comp_snd π hg1.aestronglyMeasurable,
      integral_comp_fst π hfk.aestronglyMeasurable, integral_comp_snd π hgk.aestronglyMeasurable,
      hfI, hgI]
    simp
    ring
  have hle : ∫ p, φ p ∂π ≤ (1 + δ) * ∫ p, φ p ∂(μ.prod ν) := by
    have h1 : ∫ p, φ p ∂π ≤ ∫ p, φ p ∂(ENNReal.ofReal (1 + δ) • μ.prod ν) :=
      integral_mono_measure hπ (Filter.Eventually.of_forall hφ0) (hφi.smul_measure hc)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith)] at h1
    simpa using h1
  refine ⟨hprodπ, ?_⟩
  rw [hint_pi, hint_prod] at hle
  nlinarith


theorem pair_entropy_sharp {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (π S : Measure (α × β)) [IsProbabilityMeasure π] [IsProbabilityMeasure S]
    (hπ : π ≤ ENNReal.ofReal (1 + δ) • π.fst.prod π.snd)
    (hU : klDiv S.fst π.fst + klDiv S.snd π.snd ≠ ⊤) :
    ENNReal.ofReal ((klDiv S.fst π.fst + klDiv S.snd π.snd).toReal -
      Real.log (1 + δ * (klDiv S.fst π.fst + klDiv S.snd π.snd).toReal)) ≤ klDiv S π := by
  have _ := hδ1
  by_cases hH : klDiv S π = ⊤
  · simp [hH]
  obtain ⟨hSπ, hint⟩ := klDiv_ne_top_iff.mp hH
  have hU1 : klDiv S.fst π.fst ≠ ⊤ := fun h => hU (by simp [h])
  have hU2 : klDiv S.snd π.snd ≠ ⊤ := fun h => hU (by simp [h])
  obtain ⟨h1ac, h1int⟩ := klDiv_ne_top_iff.mp hU1
  obtain ⟨h2ac, h2int⟩ := klDiv_ne_top_iff.mp hU2
  rw [ENNReal.toReal_add hU1 hU2]
  set μ := π.fst with hμ
  set ν := π.snd with hν
  set f : α → ℝ := fun x => (S.fst.rnDeriv μ x).toReal with hf
  set g : β → ℝ := fun y => (S.snd.rnDeriv ν y).toReal with hg
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hgm : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ => ENNReal.toReal_nonneg
  have hg0 : ∀ y, 0 ≤ g y := fun _ => ENNReal.toReal_nonneg
  have hf1 : Integrable f μ := Measure.integrable_toReal_rnDeriv
  have hg1 : Integrable g ν := Measure.integrable_toReal_rnDeriv
  have hfI : ∫ x, f x ∂μ = 1 := by
    simp only [hf]; rw [Measure.integral_toReal_rnDeriv h1ac]; simp
  have hgI : ∫ y, g y ∂ν = 1 := by
    simp only [hg]; rw [Measure.integral_toReal_rnDeriv h2ac]; simp
  have hfk : Integrable (fun x => klFun (f x)) μ := (integrable_klFun_rnDeriv_iff h1ac).mpr h1int
  have hgk : Integrable (fun y => klFun (g y)) ν := (integrable_klFun_rnDeriv_iff h2ac).mpr h2int
  obtain ⟨hZi, hZ⟩ := pair_Z_le hδ0 π hπ f g hf0 hg0 hf1 hg1 hfI hgI hfk hgk
  have hA : (klDiv S.fst μ).toReal = ∫ x, klFun (f x) ∂μ :=
    toReal_klDiv_eq_integral_klFun h1ac
  have hB : (klDiv S.snd ν).toReal = ∫ y, klFun (g y) ∂ν :=
    toReal_klDiv_eq_integral_klFun h2ac
  have hA0 : 0 ≤ ∫ x, klFun (f x) ∂μ := integral_nonneg fun x => klFun_nonneg (hf0 x)
  have hB0 : 0 ≤ ∫ y, klFun (g y) ∂ν := integral_nonneg fun x => klFun_nonneg (hg0 x)
  rw [hA, hB]
  set u := ∫ x, klFun (f x) ∂μ + ∫ y, klFun (g y) ∂ν with hu
  have hu0 : 0 ≤ u := add_nonneg hA0 hB0
  -- S-a.e. positivity of the densities
  have hfpos : ∀ᵐ p ∂S, 0 < f p.1 := by
    have : ∀ᵐ x ∂S.fst, 0 < f x := by
      filter_upwards [Measure.rnDeriv_pos h1ac, h1ac.ae_le (Measure.rnDeriv_lt_top S.fst μ)]
        with x hx hx'
      exact ENNReal.toReal_pos hx.ne' hx'.ne
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hgpos : ∀ᵐ p ∂S, 0 < g p.2 := by
    have : ∀ᵐ y ∂S.snd, 0 < g y := by
      filter_upwards [Measure.rnDeriv_pos h2ac, h2ac.ae_le (Measure.rnDeriv_lt_top S.snd ν)]
        with x hx hx'
      exact ENNReal.toReal_pos hx.ne' hx'.ne
    exact ae_of_ae_map measurable_snd.aemeasurable this
  -- log-integrability under `S`
  have hlf : Integrable (fun p : α × β => Real.log (f p.1)) S :=
    integrable_comp_fst S (F := fun x => Real.log (f x)) h1int
  have hlg : Integrable (fun p : α × β => Real.log (g p.2)) S :=
    integrable_comp_snd S (F := fun y => Real.log (g y)) h2int
  have hlfI : ∫ p, Real.log (f p.1) ∂S = ∫ x, klFun (f x) ∂μ := by
    rw [integral_comp_fst S (F := fun x => Real.log (f x)) h1int.aestronglyMeasurable, ← hA,
      toReal_klDiv_of_measure_eq h1ac (by simp)]
    rfl
  have hlgI : ∫ p, Real.log (g p.2) ∂S = ∫ y, klFun (g y) ∂ν := by
    rw [integral_comp_snd S (F := fun y => Real.log (g y)) h2int.aestronglyMeasurable, ← hB,
      toReal_klDiv_of_measure_eq h2ac (by simp)]
    rfl
  have hHreal : (klDiv S π).toReal = ∫ x, llr S π x ∂S :=
    toReal_klDiv_of_measure_eq hSπ (by simp)
  -- the family of lower bounds
  have hbound : ∀ ε : ℝ, 0 < ε → u - Real.log (1 + δ * u + ε) ≤ (klDiv S π).toReal := by
    intro ε hε
    set w : α × β → ℝ := fun p =>
      if 0 < f p.1 ∧ 0 < g p.2 then Real.log (f p.1) + Real.log (g p.2) else Real.log ε with hw
    have hwm : Measurable w := by
      refine Measurable.ite ?_ ?_ ?_
      · exact (measurableSet_lt measurable_const (hfm.comp measurable_fst)).inter
          (measurableSet_lt measurable_const (hgm.comp measurable_snd))
      · exact (Real.measurable_log.comp (hfm.comp measurable_fst)).add
          (Real.measurable_log.comp (hgm.comp measurable_snd))
      · exact measurable_const
    have hwae : ∀ᵐ p ∂S, w p = Real.log (f p.1) + Real.log (g p.2) := by
      filter_upwards [hfpos, hgpos] with p h1 h2
      simp [hw, h1, h2]
    have hwS : Integrable w S := (hlf.add hlg).congr (hwae.mono fun p hp => hp.symm)
    have hwI : ∫ p, w p ∂S = u := by
      rw [integral_congr_ae hwae, integral_add hlf hlg, hlfI, hlgI]
    have hexp : ∀ p, Real.exp (w p) ≤ f p.1 * g p.2 + ε := by
      intro p
      by_cases hp : 0 < f p.1 ∧ 0 < g p.2
      · have e : w p = Real.log (f p.1) + Real.log (g p.2) := by simp [hw, hp.1, hp.2]
        rw [e, Real.exp_add, Real.exp_log hp.1, Real.exp_log hp.2]
        linarith
      · have e : w p = Real.log ε := by simp [hw, hp]
        rw [e, Real.exp_log hε]
        have := mul_nonneg (hf0 p.1) (hg0 p.2)
        linarith
    have hwπ : Integrable (fun p => Real.exp (w p)) π := by
      refine Integrable.mono' (hZi.add (integrable_const ε)) ?_ ?_
      · exact (Real.continuous_exp.measurable.comp hwm).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hexp p
    have hZe : ∫ p, Real.exp (w p) ∂π ≤ 1 + δ * u + ε := by
      have h1 : ∫ p, Real.exp (w p) ∂π ≤ ∫ p, (f p.1 * g p.2 + ε) ∂π :=
        integral_mono hwπ (hZi.add (integrable_const ε)) hexp
      rw [integral_add hZi (integrable_const ε)] at h1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      linarith
    have hpos : 0 < ∫ p, Real.exp (w p) ∂π := integral_exp_pos hwπ
    have hdv := dv_bound π S hSπ hint w hwS hwπ
    rw [hwI] at hdv
    have hlog : Real.log (∫ p, Real.exp (w p) ∂π) ≤ Real.log (1 + δ * u + ε) :=
      Real.log_le_log hpos hZe
    rw [hHreal]
    linarith
  -- let `ε → 0`
  have hlim : Filter.Tendsto (fun ε : ℝ => u - Real.log (1 + δ * u + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (u - Real.log (1 + δ * u + 0))) := by
    have hne : (1 + δ * u + 0) ≠ 0 := by
      have : 0 ≤ δ * u := mul_nonneg hδ0 hu0
      linarith
    have hc : ContinuousAt (fun ε : ℝ => u - Real.log (1 + δ * u + ε)) 0 :=
      continuousAt_const.sub (ContinuousAt.log (continuousAt_const.add continuousAt_id) hne)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfin : u - Real.log (1 + δ * u + 0) ≤ (klDiv S π).toReal :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  rw [add_zero] at hfin
  rw [← ENNReal.ofReal_toReal hH]
  exact ENNReal.ofReal_le_ofReal hfin

theorem pair_entropy_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (π S : Measure (α × β)) [IsProbabilityMeasure π] [IsProbabilityMeasure S]
    (hπ : π ≤ ENNReal.ofReal (1 + δ) • π.fst.prod π.snd) :
    klDiv S.fst π.fst + klDiv S.snd π.snd ≤ ENNReal.ofReal (1 / (1 - δ)) * klDiv S π := by
  have hpos : 0 < 1 / (1 - δ) := by
    have : 0 < 1 - δ := by linarith
    positivity
  by_cases hH : klDiv S π = ⊤
  · rw [hH, ENNReal.mul_top (by simpa using hpos)]; exact le_top
  have h1 : klDiv S.fst π.fst ≤ klDiv S π := klDiv_map_le S π measurable_fst
  have h2 : klDiv S.snd π.snd ≤ klDiv S π := klDiv_map_le S π measurable_snd
  have hU : klDiv S.fst π.fst + klDiv S.snd π.snd ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hH h1, ne_top_of_le_ne_top hH h2⟩
  have hs := pair_entropy_sharp hδ0 hδ1 π S hπ hU
  set U := klDiv S.fst π.fst + klDiv S.snd π.snd with hUdef
  have hs' := (ENNReal.ofReal_le_iff_le_toReal hH).mp hs
  have hlog : Real.log (1 + δ * U.toReal) ≤ δ * U.toReal := by
    have := Real.log_le_sub_one_of_pos (x := 1 + δ * U.toReal)
      (by have := mul_nonneg hδ0 ENNReal.toReal_nonneg (b := U.toReal); linarith)
    linarith
  have hlin : U.toReal ≤ 1 / (1 - δ) * (klDiv S π).toReal := by
    have h1δ : 0 < 1 - δ := by linarith
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1δ]
    nlinarith
  rw [← ENNReal.ofReal_toReal hU, ← ENNReal.ofReal_toReal hH, ← ENNReal.ofReal_mul hpos.le]
  exact ENNReal.ofReal_le_ofReal hlin

end Pair

end UniformLSI.Lib.Reveal
