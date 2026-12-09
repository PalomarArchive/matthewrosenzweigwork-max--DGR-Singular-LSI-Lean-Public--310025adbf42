module

public import Mathlib
public import UniformLSI.Lib.Completion.LargeHeat
public import UniformLSI.Lib.Completion.Identity
public import UniformLSI.Lib.Completion.Tight
public import UniformLSI.Lib.GlobalPI.Main
public import UniformLSI.Lib.ZeroHeat.Main

/-!
# `prop:common-completion`, LSI half

For `0 < ε ≤ R²` the law is `repLaw (S_{R,ε} + K_{R,ε})` (`kernel_eq_split`), and smooth transfer
applied to the core premise gives a defective LSI with constants bounded through the norms of
`K_R`; for `ε ≥ R²` use `large_heat`.  The defective LSI is tightened by Rothaus and the
Poincaré inequality (`tight_of_defective`), and `ε = 0` follows by the zero-heat closure.
Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ComplexOrder

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.Kernel
  UniformLSI.Lib.GroundState UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI

/-- Core range `0 < ε ≤ R²`: defective LSI for the Gibbs laws from the core premise. -/
theorem core_range (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (hqlo : 0 < qlo) (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R)
    {Acore Dcore : ℝ} (hcore : CoreDefectiveLSI d s a p B qlo qhi R Acore Dcore) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
      0 < (ε : ℝ) → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
        ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
        ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
        let P := gibbsLaw s a hd hs hsd ha ε β hβ q
          hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
        ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
          (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (A * ‖v‖ ^ 2 + D * ‖f‖ ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  set Ac := max Acore 0 with hAc
  set Dc := max Dcore 0 with hDc
  have hAc0 : 0 ≤ Ac := le_max_right _ _
  have hDc0 : 0 ≤ Dc := le_max_right _ _
  set B' := max B 0 with hB'
  set Dst := fourierDefect (longKernel d s a p R) with hDst
  set Lst := fourierLip (longKernel d s a p R) with hLst
  have hKFR : ∀ k : Fin d → ℤ, k ≠ 0 →
      0 ≤ UnitAddTorus.mFourierCoeff (fun x => (longKernel d s a p R x : ℂ)) k :=
    fun k hk => longKernel_fourierNonneg ha hsd p k hk
  have hKsR := summable_longKernel ha hsd p hR hd1
  have hDst0 : 0 ≤ Dst := tsum_nonneg fun k => by
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨2 * Ac, Dc + Dst * Real.sqrt (Ac * B' + Ac ^ 2 * B' ^ 2 * Lst ^ 2), by positivity,
    by positivity, fun N hN β hβ hβB ε hε hεR q hqm hqb hq1 => ?_⟩
  intro P
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x := fun i =>
    (hqb i).mono fun _ hx => hqlo.le.trans hx.1
  set S := shortKernel d s a p R ε with hS
  set K := heatSmooth (longKernel d s a p R) ε with hK
  obtain ⟨hSm, hS0, -, -, -⟩ := shortKernel_regular d s a hd hs hsd ha p hp hR ε
  have hKc : Continuous K := continuous_heatSmooth (integrable_longKernel a hsd p R) hε
  have hKe : ∀ x, K (-x) = K x := fun x => longHeat_neg p ε x
  have hKF : ∀ k : Fin d → ℤ, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k :=
    fun k hk => longHeat_fourierNonneg ha hsd p hε k hk
  obtain ⟨hKs, hDle, hLle⟩ := fourier_mono hKFR hKsR
    (fun k => (fcoef_longHeat_bounds ha hsd p hε k).1)
    (fun k => (fcoef_longHeat_bounds ha hsd p hε k).2)
  have hε' : 0 < ε := by exact_mod_cast hε
  have hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β q r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (Ac * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          Dc * ∫ X, u X ^ 2 ∂tiltLaw S K β q r) := by
    intro r _ hT u hu
    have : IsProbabilityMeasure (coreLaw d s a p R ε β q r) := hT
    have h := hcore N hN β hβ hβB ε hε' hεR q hqm hqb hq1 r u hu
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ => sq_nonneg _))
  have key := smooth_transfer hSm hS0 hKc hKe hKF hKs hβ hqm hq0 hq1 hAc0 hDc0 hQ
  have hPeq : repLaw (fun z => S z + K z) β q = P := by
    show _ = repLaw (kernel d s a hd hs hsd ha ε) β q
    rw [← GlobalPI.repLaw_add_const (fun z => S z + K z) (-splitConst d s a p R) β q]
    congr 1
    funext z
    exact (kernel_eq_split s a hd hs hsd ha hp hR hε z).symm
  rw [hPeq] at key
  obtain ⟨hP, hb⟩ := key
  refine ⟨hP, fun f v hfv => (hb f v hfv).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hL0 : 0 ≤ fourierLip K := Real.iSup_nonneg fun v => Real.sqrt_nonneg _
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hsq : Real.sqrt (Ac * β + Ac ^ 2 * β ^ 2 * fourierLip K ^ 2) ≤
      Real.sqrt (Ac * B' + Ac ^ 2 * B' ^ 2 * Lst ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : Ac * β ≤ Ac * B' := mul_le_mul_of_nonneg_left hβB' hAc0
    have h2 : β ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ hβ hβB' 2
    have h3 : fourierLip K ^ 2 ≤ Lst ^ 2 := pow_le_pow_left₀ hL0 hLle 2
    have h4 : Ac ^ 2 * β ^ 2 * fourierLip K ^ 2 ≤ Ac ^ 2 * B' ^ 2 * Lst ^ 2 := by
      gcongr
    linarith
  have hfn : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
  have hmain : fourierDefect K * Real.sqrt (Ac * β + Ac ^ 2 * β ^ 2 * fourierLip K ^ 2) ≤
      Dst * Real.sqrt (Ac * B' + Ac ^ 2 * B' ^ 2 * Lst ^ 2) :=
    mul_le_mul hDle hsq (Real.sqrt_nonneg _) hDst0
  nlinarith

/-- Defective LSI at every positive heat time, from the core premise and `large_heat`. -/
theorem defective_pos (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (hqlo : 0 < qlo) (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R)
    {Acore Dcore : ℝ} (hcore : CoreDefectiveLSI d s a p B qlo qhi R Acore Dcore) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
      0 < (ε : ℝ) →
      ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
        ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
        ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
        let P := gibbsLaw s a hd hs hsd ha ε β hβ q
          hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
        ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
          (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (A * ‖v‖ ^ 2 + D * ‖f‖ ^ 2) := by
  obtain ⟨A₁, D₁, hA₁, hD₁, h₁⟩ := core_range d hd s a B qlo qhi hs hsd ha hqlo p hp hR hcore
  obtain ⟨A₂, D₂, hA₂, hD₂, h₂⟩ := large_heat d hd s a B qlo qhi hs hsd ha hqlo hR
  refine ⟨max A₁ A₂, max D₁ D₂, hA₁.trans (le_max_left _ _), hD₁.trans (le_max_left _ _),
    fun N hN β hβ hβB ε hε q hqm hqb hq1 => ?_⟩
  intro P
  have mono : ∀ {A D A' D' : ℝ}, A ≤ A' → D ≤ D' → ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
      ENNReal.ofReal (A * ‖v‖ ^ 2 + D * ‖f‖ ^ 2) ≤ ENNReal.ofReal (A' * ‖v‖ ^ 2 + D' * ‖f‖ ^ 2) :=
    fun hA hD f v => ENNReal.ofReal_le_ofReal (add_le_add
      (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hD (sq_nonneg _)))
  rcases le_total (ε : ℝ) (R ^ 2) with hεR | hεR
  · obtain ⟨hP, h⟩ := h₁ N hN β hβ hβB ε hε hεR q hqm hqb hq1
    exact ⟨hP, fun f v hfv => (h f v hfv).trans (mono (le_max_left _ _) (le_max_left _ _) f v)⟩
  · obtain ⟨hP, h⟩ := h₂ N β hβ hβB ε hεR q hqm hqb hq1
    exact ⟨hP, fun f v hfv => (h f v hfv).trans (mono (le_max_right _ _) (le_max_right _ _) f v)⟩

/-- **`prop:common-completion`, LSI half**, for an arbitrary split radius `R > 0`: a common
defective core LSI over the enlarged family gives the root's LSI conjunct at every heat time
`ε ≥ 0`. -/
theorem completion_lsi (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) {Acore Dcore : ℝ}
    (hcore : CoreDefectiveLSI d s a p B qlo qhi R Acore Dcore) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
      ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
        ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
        ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
        let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q
          hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
        ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
          (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  obtain ⟨CP, hCP⟩ := GlobalPI.gibbsLaw_pi d hd s a B qlo qhi hs hsd ha hqlo
  obtain ⟨A, D, hA, hD, hdef⟩ := defective_pos d hd s a B qlo qhi hs hsd' ha hqlo p hp hR hcore
  set CP' := max CP 0 with hCP'
  refine ⟨A + (D + 2) * CP', fun N hN β hβ hβB ε q hqm hqb hq1 => ?_⟩
  -- positive heat times
  have hpos : ∀ ε : ℝ≥0, 0 < (ε : ℝ) →
      let P := gibbsLaw s a hd hs hsd' ha ε β hβ q
        hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
      ∃ _ : IsProbabilityMeasure P,
      ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
        (f, v) ∈ gradientGraphClosure P →
        entropyExt P (fun X => ‖f X‖₊ ^ 2)
            ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
          ENNReal.ofReal ((A + (D + 2) * CP') * ‖v‖ ^ 2) := by
    intro ε hε P
    obtain ⟨hP, h⟩ := hdef N hN β hβ hβB ε hε q hqm hqb hq1
    obtain ⟨_, hpi⟩ := hCP N hN β hβ hβB ε q hqm hqb hq1
    refine ⟨hP, fun f v hfv => tight_of_defective hA hD (h) (fun f v hfv => ?_) f v hfv⟩
    exact (hpi f v hfv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ ε) with hε | hε
  · subst hε
    have hqb' : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ qhi := fun i =>
      (hqb i).mono fun _ hx => ⟨hqlo.le.trans hx.1, hx.2⟩
    exact ZeroHeat.zero_heat_closure_gibbsLaw d s a hd hs hsd' ha N β hβ q hqm qhi hqb' hq1
      (A + (D + 2) * CP') 1 one_pos fun ε hε _ => hpos ε (by exact_mod_cast hε)
  · exact hpos ε (by exact_mod_cast hε)

end UniformLSI.Lib.Completion

end
