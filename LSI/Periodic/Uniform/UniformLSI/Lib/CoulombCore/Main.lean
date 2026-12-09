module

public import Mathlib
public import UniformLSI.Lib.CoulombCore.Exchange
public import UniformLSI.Lib.CoulombCore.Moments
public import UniformLSI.Lib.HighRow.Main
public import UniformLSI.Lib.Forms.Main
public import UniformLSI.Lib.Ext.EntropyDuality
public import UniformLSI.Lib.Completion.Main

/-!
# The Coulomb branch `d ≥ 5`, `s = d - 2`: core LSI (`sec:unified-entropy-closure`)

* `coulomb_core_lsi`: the premise `CoreDefectiveLSI` of `completion_lsi` for `s = d - 2`,
  `d ≥ 5` (`k = ⌈(d-2)/2⌉` deletions, the unified high-row bound, the exchanged endpoint,
  the large-cluster moment and entropy duality, absorption at `η_T ≤ 1/2`);
* `coulomb_lsi`: the root's LSI conjunct for `d ≥ 5`, `s = d - 2`, by composition with
  `completion_lsi`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.CoulombCore

open UniformLSI UniformLSI.Lib.Completion UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds
  UniformLSI.Lib.PosSplit UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.GroundState
  UniformLSI.Lib.Replace UniformLSI.Lib.CondPI

/-- Absorption: `E ≤ Y + η Z`, `Z ≤ E + L P`, `0 ≤ η ≤ 1/2` give `E ≤ 2Y + L P`. -/
theorem absorb {E Y Z η L P : ℝ} (hY : 0 ≤ Y) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hE : E ≤ Y + η * Z) (hZ : Z ≤ E + L * P) (hL : 0 ≤ L) (hP : 0 ≤ P) :
    E ≤ 2 * Y + L * P := by
  have h1 : η * Z ≤ η * (E + L * P) := mul_le_mul_of_nonneg_left hZ hη0
  have hLP : 0 ≤ L * P := mul_nonneg hL hP
  rcases le_or_gt 0 E with hE0 | hE0
  · nlinarith [mul_le_mul_of_nonneg_right hη hE0, mul_le_mul_of_nonneg_right hη hLP]
  · linarith

/-- **Coulomb core LSI** (`sec:unified-entropy-closure`, `d ≥ 5`, `s = d - 2`). -/
theorem coulomb_core_lsi (d : ℕ) (hd : 5 ≤ d) (a B qlo qhi : ℝ) (ha : 0 < a) (hqlo : 0 < qlo)
    (p : ℕ) (hp : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 16 ∧ ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      CoreDefectiveLSI d ((d : ℝ) - 2) a p B qlo qhi R A D := by
  have hd3 : 3 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hp1 : 1 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e] at hp
    exact_mod_cast hp
  have hsd' : (d : ℝ) - 2 < d := by linarith
  obtain ⟨R, hR, hR16, Cj, hCj, ⟨Ccr, hCcr, hcr⟩, -⟩ :=
    conditional_replacement d hd3 a ha p hp1 B qlo qhi hqlo
  -- tilted reference bounds
  have hKRc : Continuous (longKernel d ((d : ℝ) - 2) a p R) :=
    continuous_longKernel hsd' p hR hd1
  have hKRi : Integrable (longKernel d ((d : ℝ) - 2) a p R) (torusHaar d) :=
    integrable_longKernel a hsd' p R
  obtain ⟨MR, hMR0, hMR⟩ := exists_abs_le_of_continuous hKRc
  have hB'0 : 0 ≤ max B 0 := le_max_right _ _
  set Qlo := qlo * Real.exp (-2 * max B 0 * MR) with hQlo
  set Qhi := max qhi qlo * Real.exp (2 * max B 0 * MR) with hQhi
  have hQlo0 : 0 < Qlo := mul_pos hqlo (Real.exp_pos _)
  have hQloQhi : Qlo ≤ Qhi := by
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hqlo.le.trans (le_max_right _ _))
    nlinarith [mul_nonneg hB'0 hMR0]
  have hQhi0 : 0 ≤ Qhi := hQlo0.le.trans hQloQhi
  -- the number of deletions
  set k := (d - 1) / 2 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hdk : d ≤ 2 * k + 2 := by omega
  -- the inputs, at the tilted bounds
  obtain ⟨Cs, hCs, hsp⟩ := Sparse.sparse_jumps_far d hd3 a ha p hp1 hR hR16 B Qlo Qhi hQlo0 k
  obtain ⟨CJ, hCJ, hJ1⟩ := jumpForm_one_le d hd3 a ha p hp1 hR hR16 B Qlo Qhi hQlo0
  obtain ⟨D₀, D₁, Chr, c, hD₀, hD₁, hChr, hc, hHR⟩ :=
    HighRow.unified_high_row_of_internal d hd3 a ha p hp1 hR hR16 B Qlo Qhi hQlo0 k hk1
      (Forms.mobile_internal_form d hd3 a ha p hp1 B Qlo Qhi hQlo0 hR hR16)
  obtain ⟨T₀, CM, hT₀, hCM, hmom⟩ := exp_moment d hd3 a ha p hp1 hR hR16 B Qhi k hk1 hdk
  obtain ⟨Dd, hDd0, hDd⟩ := hs_doubling d hd3 a ha p hp1 hR hR16
  set Ms := shortMass d ((d : ℝ) - 2) a p R with hMs
  have hMs0 : 0 ≤ Ms := by
    obtain ⟨-, hS0, -, -, hSint⟩ := short_facts d hd3 ha hp1 hR 0
    rw [hMs, ← hSint]
    exact integral_nonneg hS0
  set Kx := 2 * Qhi * Real.exp (max B 0 * Qhi * Ms) * Ms * max B 0 with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  -- the choice of `T`
  have hlim : Tendsto (fun T : ℝ => Cj * Cs * (2 * Chr * Real.exp (-(c * T)) +
      2 * Kx * Real.exp (-(D₁ * T)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-(c * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    have h2 : Tendsto (fun T : ℝ => Real.exp (-(D₁ * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hD₁)
    simpa using ((h1.const_mul (2 * Chr)).add (h2.const_mul (2 * Kx))).const_mul (Cj * Cs)
  obtain ⟨T, hTη, hT1, hTD₀, hTD₁, hTDd⟩ := ((hlim.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (D₀ * T₀)).and ((eventually_ge_atTop (1 / D₁)).and
      (eventually_ge_atTop (2 * Dd * T₀ / D₁)))))).exists
  set H := D₁ * T with hHdef
  have hH1 : 1 ≤ H := by
    rw [div_le_iff₀ hD₁] at hTD₁; rw [hHdef]; linarith
  have hH0 : 0 ≤ H := by linarith
  have hHT : 2 * Dd * T₀ ≤ H := by
    rw [div_le_iff₀ hD₁] at hTDd; rw [hHdef]; linarith
  set η := Cj * Cs * (2 * Chr * Real.exp (-(c * T)) + 2 * Kx * Real.exp (-H)) with hη
  have hη0 : 0 ≤ η := by positivity
  set CT := Ccr + Cj * Cs + Cj * Cs * (H * CJ + 2 * Chr) with hCT
  have hCT0 : 0 ≤ CT := by positivity
  refine ⟨R, hR, hR16, 2 * CT, Real.log CM, by positivity, Real.log_nonneg hCM, ?_⟩
  intro N _ β hβ hβB ε hε hεR q hqm hqb hq1 r _ _ u hu
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hlam : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  have hβBp : β ≤ max B 0 := hβB.trans (le_max_left _ _)
  obtain ⟨hq2m, hq2b, hq21⟩ := tilt_facts hKRi hMR0 hMR hεr hβ hβB hqlo hqm hqb hq1 r
  obtain ⟨q3, hq3m, hq3b, hq3ae, hq31⟩ := Replace.clamp_facts hq2m hQloQhi hq2b hq21
  obtain ⟨hSm, hS0, -, -, hSint⟩ := short_facts d hd3 ha hp1 hR ε
  obtain ⟨CS, hCS⟩ := exists_bound_of_isSmoothTest (isSmoothTest_short d hd3 a hp1 hR hε)
  have hCSle : ∀ x, shortKernel d ((d : ℝ) - 2) a p R ε x ≤ CS := fun x =>
    (le_abs_self _).trans (hCS (fun _ => x))
  have hlaw : coreLaw d ((d : ℝ) - 2) a p R ε β q r =
      repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q3 :=
    GlobalPI.repLaw_congr_ae _ β hq3ae
  have hent := hcr N β hβ hβB ε hε hεR q hqm hqb hq1 r u hu
  have hJ : jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β
      (tiltRef (heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε) β q r)
      (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i) u =
      jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q3
      (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i) u := by
    rw [← Sparse.jumpFormOn_univ, Sparse.jumpFormOn_congr_ae _ β hq3ae, Sparse.jumpFormOn_univ]
  rw [hJ] at hent
  have hs3 : Std (shortKernel d ((d : ℝ) - 2) a p R ε) β q3 Qhi :=
    std_short d hd3 ha hp1 hR ε hβ hQlo0 hq3m hq3b hq31
  have := hs3.isProb
  have hq3b' : ∀ i, ∀ᵐ x ∂torusHaar d, Qlo ≤ q3 i x ∧ q3 i x ≤ Qhi :=
    fun i => Eventually.of_forall (hq3b i)
  have hq3b0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q3 i x ∧ q3 i x ≤ Qhi :=
    fun i => Eventually.of_forall fun x => ⟨hQlo0.le.trans (hq3b i x).1, (hq3b i x).2⟩
  have hub := bm_of_isSmoothTest hu
  have hum := measurable_of_isSmoothTest hu
  -- the kept-row data
  have ht_le : ∀ (i : Fin N) (X : Config d N), rowTail (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k Finset.univ X i ≤
      fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i :=
    fun i X => rowTail_le_sum hlam hS0 k X i
  have hDk : ∀ (i : Fin N) (X : Config d N), ∃ D ⊆ Finset.univ.erase i, D.card ≤ k ∧
      ∑ j ∈ Finset.univ.erase i \ D, β / N * shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j) ≤
        rowTail (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k Finset.univ X i := by
    intro i X
    obtain ⟨D, hD, hDc, he⟩ := rowAfter_exists k (Finset.univ.erase i)
      (fun j => β / N * shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j))
    exact ⟨D, hD, hDc, le_of_eq he.symm⟩
  have hfar := hsp N β hβ hβB ε hε hεR q3 hq3m hq3b' hq31
    (fun i X => rowTail (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k Finset.univ X i)
    (fun i => SelSeeds.measurable_rowTail hSm _ _ _ i) ht_le hDk u hu
  have hsplit := jump_split hs3
    (fun i => bm_rowTail hSm hS0 hCSle hlam k i)
    (fun i X => rowTail_nonneg hlam hS0 k X i) hH0 hu
  have hone := hJ1 N β hβ hβB ε hε hεR q3 hq3m hq3b' hq31 u hu
  have hhigh := hHR N β hβ hβB ε hε hεR q3 hq3m hq3b' hq31 T T₀ H hT1 hT₀ hTD₀ le_rfl u hu
  have hexch := exchange_le hs3 hQhi0 hCSle hDd0 (hDd ε hε hεR) (le_of_eq hSint) hk1 hH1 hT₀
    hHT (hub.pow 2) (fun X => sq_nonneg (u X))
  rw [hSint] at hexch
  have hmomX := hmom N β hβ hβB ε hεR q3 hq3m hq3b0 hq31
  rw [← hlaw] at hfar hsplit hone hhigh hexch hmomX
  set P := coreLaw d ((d : ℝ) - 2) a p R ε β q r with hP
  set E := ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂P with hE
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  have hu2 : 0 ≤ ∫ X, u X ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  -- the high-row comparison `t 1{t>H} ≤ (1 + t) 1{t>H}`
  have hhigh' : ∫ X, u X ^ 2 * ∑ i, (if H < rowTail (shortKernel d ((d : ℝ) - 2) a p R ε)
        (β / N) k Finset.univ X i then rowTail (shortKernel d ((d : ℝ) - 2) a p R ε)
        (β / N) k Finset.univ X i else 0) ∂P ≤
      ∫ X, u X ^ 2 * ∑ i, (if H < rowTail (shortKernel d ((d : ℝ) - 2) a p R ε)
        (β / N) k Finset.univ X i then 1 + rowTail (shortKernel d ((d : ℝ) - 2) a p R ε)
        (β / N) k Finset.univ X i else 0) ∂P := by
    refine integral_mono ((hub.pow 2).mul (BM.sum _ fun i _ =>
        bm_high hSm hS0 hCSle hlam k H i)).integrable
      ((hub.pow 2).mul (BM.sum _ fun i _ => bm_high1 hSm hS0 hCSle hlam k H i)).integrable
      fun X => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
    split_ifs
    · linarith
    · exact le_rfl
  -- the large-row count
  set Z := ∫ X, (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ) * u X ^ 2
    ∂P with hZ
  have hbig : BM (fun X : Config d N =>
      (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ)) :=
    ⟨SelSeeds.measurable_bigRows hSm _ _ _, N, fun X => by
      rw [Nat.abs_cast]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)⟩
  have hZ0 : 0 ≤ Z := integral_nonneg fun X => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hKcoef : 2 * Qhi * Real.exp (β * Qhi * Ms) * Real.exp (-H) * Ms * β ≤
      Kx * Real.exp (-H) := by
    calc 2 * Qhi * Real.exp (β * Qhi * Ms) * Real.exp (-H) * Ms * β
        = (2 * Qhi * Ms * Real.exp (-H)) * (Real.exp (β * Qhi * Ms) * β) := by ring
      _ ≤ (2 * Qhi * Ms * Real.exp (-H)) * (Real.exp (max B 0 * Qhi * Ms) * max B 0) := by
          gcongr
      _ = Kx * Real.exp (-H) := by rw [hKx]; ring
  -- `J[t]`
  have hJt : jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q3
      (fun i X => rowTail (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k Finset.univ X i) u ≤
      (H * CJ + 2 * Chr) * E + (2 * Chr * Real.exp (-(c * T)) + 2 * Kx * Real.exp (-H)) * Z := by
    have a1 := mul_le_mul_of_nonneg_left hone hH0
    have a2 := hexch.trans (mul_le_mul_of_nonneg_right hKcoef hZ0)
    have a3 := hhigh'.trans hhigh
    linarith
  -- the entropy bound before absorption
  have hJfar0 : 0 ≤ jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q3
      (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i) u :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun X => mul_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg hlam (hS0 _))
      (integral_nonneg fun _ => sq_nonneg _)
  have hFlog : Integrable (fun X => (((u X ^ 2).toNNReal : ℝ≥0) : ℝ) *
      Real.log (((u X ^ 2).toNNReal : ℝ≥0) : ℝ)) P := by
    have h := (bm_mul_log hub).integrable (μ := P)
    refine h.congr (Eventually.of_forall fun X => ?_)
    simp only [Real.coe_toNNReal _ (sq_nonneg (u X))]
  have hfin := Ext.entropyExt_of_integrable P (fun X => (u X ^ 2).toNNReal)
    ((hum.pow_const 2).real_toNNReal.aemeasurable) hFlog
  set Ent := (entropyExt P (fun X => (u X ^ 2).toNNReal)
    ((hum.pow_const 2).real_toNNReal.aemeasurable)).toReal with hEnt
  have hne : entropyExt P (fun X => (u X ^ 2).toNNReal)
      ((hum.pow_const 2).real_toNNReal.aemeasurable) ≠ ⊤ := by
    rw [hfin]; exact ENNReal.ofReal_ne_top
  have hEnt1 : Ent ≤ Ccr * E + Cj * jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q3
      (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i) u :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hent
  have hEnt2 : Ent ≤ CT * E + η * Z := by
    have b1 := mul_le_mul_of_nonneg_left hfar hCj
    have b2 := mul_le_mul_of_nonneg_left hJt (mul_nonneg hCj hCs)
    rw [hCT, hη]
    linarith
  -- entropy duality
  have hME : Integrable (fun X => Real.exp
      (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ)) P :=
    (BM.integrable ⟨hbig.1.exp, Real.exp N, fun X => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by
        have := hbig.2
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))⟩)
  have hdual := Ext.integral_mul_sq_le_entropy P u
    (fun X => (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ)) hum hbig.1
    ((hub.pow 2).integrable) ((bm_mul_log hub).integrable) hME ((hbig.mul (hub.pow 2)).integrable)
  have hlog : Real.log (∫ X, Real.exp
      (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ) ∂P) ≤ Real.log CM :=
    Real.log_le_log (integral_exp_pos hME) hmomX
  have hZle : Z ≤ Ent + Real.log CM * ∫ X, u X ^ 2 ∂P := by
    rw [hZ]
    refine hdual.trans ?_
    rw [← hEnt]
    have := mul_le_mul_of_nonneg_right hlog hu2
    linarith
  -- absorption
  have habs := absorb (mul_nonneg hCT0 hE0) hη0 hTη hEnt2 hZle (Real.log_nonneg hCM) hu2
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hEnt]
  linarith

/-- The root's LSI conjunct for `d ≥ 5`, `s = d - 2` (composition with `completion_lsi`). -/
theorem coulomb_lsi (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (hd5 : 5 ≤ d) (hsc : s = (d : ℝ) - 2) (ha : 0 < a)
    (hqlo : 0 < qlo) :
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
  subst hsc
  have hp : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨R, hR, -, A, D, -, -, hcore⟩ := coulomb_core_lsi d hd5 a B qlo qhi ha hqlo 2 hp
  exact completion_lsi d hd ((d : ℝ) - 2) a B qlo qhi hs hsd ha hqlo 2 hp hR hcore

end UniformLSI.Lib.CoulombCore

end
