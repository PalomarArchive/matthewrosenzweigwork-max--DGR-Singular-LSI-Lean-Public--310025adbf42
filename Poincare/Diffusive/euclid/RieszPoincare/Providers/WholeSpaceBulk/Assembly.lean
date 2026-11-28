import RieszPoincare.Providers.WholeSpaceBulk.Interfaces
import RieszPoincare.Providers.WholeSpaceBulk.CapProbability
import RieszPoincare.Providers.EuclidBulkCore.Basic
import RieszPoincare.Providers.BoundedProfile.FailingTest

/-!
# Assembly of `FixedNGapStmt` and `WholeSpaceBulkStmt` from the lane's internal Props

* `fixedNGap_of_parts`: `c_n Var_P f ≤ ∑_i E_P[Var(f|X_{-i})] ≤ C_n ℰ_P(f)` (L3745–L3753).

* `wholeSpaceBulk_of_parts`: first conjunct from `wsCapProbability` (proved); centered conjunct
  from `WSCenteredLargeNStmt` for `N ≥ N₀` and from `FixedNGapStmt` for the finitely many
  `2 ≤ N < N₀` (constant `C_large + ∑_{n<N₀} C_n`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WholeSpaceBulk

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeMain (wholeU)

/-- **`thm:boundedprofile#fixed-n-gap`** from the two fixed-`n` steps. -/
theorem fixedNGap_of_parts (hT : FixedNTensorizationStmt) (hV : FixedNCondVarStmt) :
    FixedNGapStmt := by
  intro d s bds hP B L C₁ κ α n hn
  obtain ⟨c, hc, hTc⟩ := hT d s bds hP B L C₁ κ α n hn
  obtain ⟨C, hC, hVC⟩ := hV d s bds hP B L C₁ κ α n hn
  refine ⟨C / c, div_nonneg hC hc.le, fun β hβ hβB b hb f hf hfc => ?_⟩
  have h := (hTc β hβ hβB b hb f hf hfc).trans (hVC β hβ hβB b hb f hf hfc)
  have hE : 0 ≤ C * PhysicalEnergy (bpLaw d n s bds β b) f :=
    mul_nonneg hC (physicalEnergy_nonneg _ _)
  rw [ENNReal.ofReal_le_ofReal_iff hE] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- `∫_S |f − E[f|S]|² dμ ≤ Var_μ f` for a probability measure and `f ∈ L²`. -/
lemma setIntegral_centered_le_lawVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set Ω) {f : Ω → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    ∫ x in S, (f x - (∫ y in S, f y ∂μ) / μ.real S) ^ 2 ∂μ ≤ LawVariance μ f := by
  refine (EuclidBulkCore.setIntegral_centered_le_const μ S hf (∫ y, f y ∂μ)).trans ?_
  rw [LawVariance, variance_eq_integral hf.aemeasurable]
  refine setIntegral_le_integral ?_ (Eventually.of_forall fun x => sq_nonneg _)
  exact (hf2.sub (memLp_const _)).integrable_sq

/-- **`thm:boundedprofile#whole-space-bulk`** from the fixed-`n` gap and the large-`N` centered
inequality (the cap-probability conjunct is `wsCapProbability`, proved). -/
theorem wholeSpaceBulk_of_parts (hFN : FixedNGapStmt) (hLN : WSCenteredLargeNStmt) :
    WholeSpaceBulkStmt := by
  intro d s bds hP B L C₁ κ α
  obtain ⟨K₁, M₁, hcap⟩ := wsCapProbability d s bds hP B L C₁ κ α
  obtain ⟨K₂, M₂, hlarge⟩ := hLN d s bds hP B L C₁ κ α
  refine ⟨max K₁ K₂, max M₁ M₂, fun K hK M hM =>
    ⟨hcap K (le_trans (le_max_left _ _) hK) M (le_trans (le_max_left _ _) hM), ?_⟩⟩
  obtain ⟨Cl, N₀, hCl, hl⟩ :=
    hlarge K (le_trans (le_max_right _ _) hK) M (le_trans (le_max_right _ _) hM)
  have hfix := fun (n : ℕ) (hn : 2 ≤ n) => hFN d s bds hP B L C₁ κ α n hn
  choose Cn hCn0 hCn using hfix
  set Cs : ℕ → ℝ := fun n => if h : 2 ≤ n then Cn n h else 0 with hCs
  have hCs0 : ∀ n, 0 ≤ Cs n := fun n => by
    simp only [hCs]; split_ifs with h
    · exact hCn0 n h
    · exact le_rfl
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range N₀, Cs n := Finset.sum_nonneg fun n _ => hCs0 n
  refine ⟨Cl + ∑ n ∈ Finset.range N₀, Cs n, add_nonneg hCl hsum0,
    fun N hN β hβ hβB b hb f hf hfc => ?_⟩
  have hE := physicalEnergy_nonneg (bpLaw d N s bds β b) f
  by_cases hNl : N₀ ≤ N
  · exact (hl N hNl hN β hβ hβB b hb f hf hfc).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum0) hE)
  · push Not at hNl
    obtain ⟨hd, hs2, -, hbds⟩ := hP
    have hs : 0 < s := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have := bpLaw_isProbability (N := N) (by omega) hs
      (mul_nonneg (mul_nonneg hs.le hbds.le) hβ) hb.2.1.2.2.1
    obtain ⟨Cb, hCb⟩ := hf.continuous.bounded_above_of_compact_support hfc
    have hf2 : MemLp f 2 (bpLaw d N s bds β b) :=
      MemLp.of_bound hf.continuous.aestronglyMeasurable Cb (Eventually.of_forall hCb)
    refine (setIntegral_centered_le_lawVariance _ _ hf.continuous.measurable hf2).trans
      ((hCn N hN β hβ hβB b hb f hf hfc).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hE
    have h1 : Cn N hN = Cs N := by simp only [hCs, dif_pos hN]
    have h2 : Cs N ≤ ∑ n ∈ Finset.range N₀, Cs n :=
      Finset.single_le_sum (fun n _ => hCs0 n) (Finset.mem_range.mpr hNl)
    linarith

/-- The lane's two targets from the three open internal Props. -/
theorem fixedNGap_and_wholeSpaceBulk_of_parts (hT : FixedNTensorizationStmt)
    (hV : FixedNCondVarStmt) (hLN : WSCenteredLargeNStmt) :
    FixedNGapStmt ∧ WholeSpaceBulkStmt :=
  ⟨fixedNGap_of_parts hT hV, wholeSpaceBulk_of_parts (fixedNGap_of_parts hT hV) hLN⟩

end RieszPoincare.Providers.WholeSpaceBulk
