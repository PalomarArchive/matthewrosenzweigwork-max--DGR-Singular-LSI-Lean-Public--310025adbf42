import RieszPoincare.Providers.BPInter.Interfaces
import RieszPoincare.Providers.BPInter.Basic
import RieszPoincare.Providers.WholeRmeso.Field
import RieszPoincare.Providers.WholeRmesoFreq.Main
import RieszPoincare.Providers.BPExclusion.Micro

set_option autoImplicit false

/-!
# I-D. Assembly of `BPIntermediateExclusionStmt` (source L4120–L4128)

`bpIntermediate_of_lanes : BPSelectionStep → BPLaneB → BPBackgroundModulusStep →
BPIntermediateExclusionStmt`.

Route (copy-adapted, same root, no predecessor or DGPS code):
* per cell (`bp_cell_step`): `eq:first` (`WholeRmeso.first_order_cell`) and the integrated
  `frequencyLimitStep` for `V = −b`, combined by `WholeRmeso.cell_abstract`, give
  `E[f² w_Q n_Q] ≤ E[f² w_Q · bracket_Q] + 2|E[h_Q D_W h_Q]| + b₀r^{2−ξ}E∫_v(D_v h_Q)²`.
  Adapted from `WholeRmeso/CoreAssembly.lean` (`cell_step`, sha256
  `96ec187eec66da3816aa23f0dfd9009d5f8669db7eb34d74371054df84250ab8`); substitutions: `hQ u a T` ↦ `hBP u R`, `wQ` ↦ `wBP`, `κ ∈ cands` ↦ any `κ`
  (smoothness from `Basic.contDiff_hBP`), `V` ↦ `−b`, `wholeLaw` ↦ `bpLaw`.
* per level: the integrated `fieldStep` supplies `W_Q`; the alternative of `b_k` selects I-B or
  I-C for the bracket and I-B gives the test costs; `WholeRmeso.level_arith` normalizes.
* event: on `F(r)` with `f ≠ 0` all coordinates lie in `[−R, R]` (`BPExclusion.exists_coord_bound`),
  so I-A gives `1 ≤ G`; Markov for `ν = f²P` on `{f = 0} ∪ {1 ≤ G}` (`testMeasure_le_of_cover`).
* summation: adapted from `WholeRmeso/Assembly.lean` (`rmeso_of_steps`, `testMeasure_meso_le`,
  sha256 `03bfe5d63270557ed1a0eb16c4ceddbd86057ce6994bac05402f9ffb09707775`); substitutions:
  `mesoEvent` (window `A ≤ T`) ↦ `mesoLevelEvent` (no window), one tail ↦ the sum of the two
  tails of I-B and I-C, `cands` ↦ `boxCells`, `RsoftStep` ↦ `BPSelectionStep`.
-/

open MeasureTheory Real Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.BPInter

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP
open RieszPoincare.Providers.BoundedProfile

variable {d : ℕ}

/-! ### One cell -/

/-- One cell of the box family (`sec:Rlocal#cell-weighted-ibp` before summation) for the
bounded-profile law and the no-cutoff weights. -/
theorem bp_cell_step {N : ℕ} (hd : 2 ≤ d) (hN1 : 1 ≤ N) {s bds β ξ b₀ R : ℝ} {mexp j : ℕ}
    (hs1 : (d : ℝ) - 2 < s) (hs2 : s < d) (hbds : 0 < bds) (hβ0 : 0 ≤ β)
    (hξ1 : s + 2 - d < ξ) (hξ2 : ξ < 2) (hb₀ : 0 < b₀)
    {b : OneParticle d → ℝ} (hb : ContDiff ℝ ∞ b) {f : ParticleConfig d N → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (κ : Fin d → ℤ)
    {W : OneParticle d → OneParticle d} (hW : ContDiff ℝ ∞ W)
    (hdiv : ∀ x, ∑ k, (fderiv ℝ W x (EuclideanSpace.single k 1)) k = psiQ j κ x)
    (hP : IsFiniteMeasure (bpLaw d N s bds β b)) :
    ∫ X, f X ^ 2 * (wBP (wholeU d s) R j κ X * nQ j κ X) ∂bpLaw d N s bds β b ≤
      ∫ X, f X ^ 2 * wBP (wholeU d s) R j κ X *
          bpDriftBracket d N s bds β b ξ b₀ mexp j (cellCenter j κ) W X ∂bpLaw d N s bds β b +
        (2 * |∫ X, hBP (wholeU d s) R j κ f X *
            dD (hBP (wholeU d s) R j κ f) (commonField W) X ∂bpLaw d N s bds β b| +
          b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
            dD (hBP (wholeU d s) R j κ f)
              (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
            ∂bpLaw d N s bds β b) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hcoup : 0 ≤ s * bds * β := by positivity
  have hq0 : 0 ≤ b₀ * side j ^ (2 - ξ) :=
    mul_nonneg hb₀.le (Real.rpow_nonneg (side_pos j).le _)
  have hlam : 0 < lamJ mexp j := div_pos (pow_pos (JJ_pos j) _) (side_pos j)
  set V : OneParticle d → ℝ := fun x => -b x with hVdef
  have hV : ContDiff ℝ ∞ V := hb.neg
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_cast)
  set H := hBP (wholeU d s) R j κ f with hH
  have hh1 : ContDiff ℝ 1 H := (contDiff_hBP (wholeU d s) R j κ hf).of_le (by norm_cast)
  have hhc : HasCompactSupport H := hasCompactSupport_hBP (wholeU d s) R j κ hfc
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_cast)
  obtain ⟨i1, -, e3⟩ := first_order_cell (N := N) (by omega) hs0 hcoup V hV1 H hh1 hhc
    W hW1 (psiQ j κ) hdiv
  obtain ⟨j1, -, e4⟩ := WholeRmesoFreq.frequencyLimitStep d N s bds β hd hN1 hs1 hs2 hbds hβ0 V hV ξ hξ1 hξ2
    (lamJ mexp j) hlam j (cellCenter j κ) H hh1 hhc
  have hn : Integrable (fun X => H X ^ 2 * nQ j κ X) (bpLaw d N s bds β b) :=
    integrable_sq_mul_cont hP hh1.continuous hhc (continuous_nQ j κ)
  have hc := cell_abstract (P := bpLaw d N s bds β b) (h := H) (n := fun X => nQ j κ X)
    (S := fun X => ∑ i, psiQ j κ (ParticlePosition X i))
    (dU := fun X => dD (gibbsEnergy d N V s (s * bds * β)) (commonField W) X)
    (A := fun X => famSum (lamJ mexp j) (fun k m b' =>
      dD (cdiv (commonField (N := N) (locField ξ j (cellCenter j κ) k m b')))
        (commonField (locField ξ j (cellCenter j κ) k m b')) X))
    (Bf := fun X => famSum (lamJ mexp j) (fun k m b' =>
      dD (dD (gibbsEnergy d N V s (s * bds * β))
        (commonField (locField ξ j (cellCenter j κ) k m b')))
        (commonField (locField ξ j (cellCenter j κ) k m b')) X))
    (F := fun X => famSum (lamJ mexp j) (fun k m b' =>
      dD H (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2))
    (hD := fun X => dD H (commonField W) X) hq0 hn i1 (fun X => rfl) e3 j1 e4
  have hlhs : ∫ X, f X ^ 2 * (wBP (wholeU d s) R j κ X * nQ j κ X) ∂bpLaw d N s bds β b =
      ∫ X, H X ^ 2 * nQ j κ X ∂bpLaw d N s bds β b := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hH]; rw [hBP_sq]; ring
  have hrhs : ∫ X, f X ^ 2 * wBP (wholeU d s) R j κ X *
        bpDriftBracket d N s bds β b ξ b₀ mexp j (cellCenter j κ) W X ∂bpLaw d N s bds β b =
      ∫ X, H X ^ 2 * (dD (gibbsEnergy d N V s (s * bds * β)) (commonField W) X +
        b₀ * side j ^ (2 - ξ) * (famSum (lamJ mexp j) (fun k m b' =>
          dD (dD (gibbsEnergy d N V s (s * bds * β))
            (commonField (locField ξ j (cellCenter j κ) k m b')))
            (commonField (locField ξ j (cellCenter j κ) k m b')) X) -
          famSum (lamJ mexp j) (fun k m b' =>
            dD (cdiv (commonField (N := N) (locField ξ j (cellCenter j κ) k m b')))
              (commonField (locField ξ j (cellCenter j κ) k m b')) X)))
        ∂bpLaw d N s bds β b := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hH, bpDriftBracket]; rw [hBP_sq]
  rw [hlhs, hrhs]
  exact hc.2

/-- Summation of `bp_cell_step` over the box family. -/
theorem bp_summed_instance {N : ℕ} (hd : 2 ≤ d) (hN1 : 1 ≤ N) {s bds β ξ b₀ R : ℝ} {mexp j : ℕ}
    (hs1 : (d : ℝ) - 2 < s) (hs2 : s < d) (hbds : 0 < bds) (hβ0 : 0 ≤ β)
    (hξ1 : s + 2 - d < ξ) (hξ2 : ξ < 2) (hb₀ : 0 < b₀)
    {b : OneParticle d → ℝ} (hb : ContDiff ℝ ∞ b) {f : ParticleConfig d N → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (W : (Fin d → ℤ) → OneParticle d → OneParticle d) (hW : ∀ κ, ContDiff ℝ ∞ (W κ))
    (hdiv : ∀ κ x, ∑ k, (fderiv ℝ (W κ) x (EuclideanSpace.single k 1)) k = psiQ j κ x)
    (hP : IsFiniteMeasure (bpLaw d N s bds β b)) :
    ∑ κ ∈ boxCells d R j,
        ∫ X, f X ^ 2 * (wBP (wholeU d s) R j κ X * nQ j κ X) ∂bpLaw d N s bds β b ≤
      ∑ κ ∈ boxCells d R j, ∫ X, f X ^ 2 * wBP (wholeU d s) R j κ X *
          bpDriftBracket d N s bds β b ξ b₀ mexp j (cellCenter j κ) (W κ) X
          ∂bpLaw d N s bds β b +
        ∑ κ ∈ boxCells d R j,
          (2 * |∫ X, hBP (wholeU d s) R j κ f X *
              dD (hBP (wholeU d s) R j κ f) (commonField (W κ)) X ∂bpLaw d N s bds β b| +
            b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
              dD (hBP (wholeU d s) R j κ f)
                (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
              ∂bpLaw d N s bds β b) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun κ _ => bp_cell_step hd hN1 hs1 hs2 hbds hβ0 hξ1 hξ2 hb₀ hb hf hfc
    κ (hW κ) (hdiv κ) hP

/-! ### Markov for `ν = f² P` off `{f = 0}` -/

theorem testMeasure_le_of_cover {N : ℕ} (P : Measure (ParticleConfig d N))
    {g G : ParticleConfig d N → ℝ} (hgc : Continuous g) (hGm : Measurable G)
    (hG0 : ∀ X, 0 ≤ G X) (hint : Integrable (fun X => g X ^ 2 * G X) P)
    (E : Set (ParticleConfig d N)) (hE : ∀ X ∈ E, g X ≠ 0 → 1 ≤ G X) :
    testMeasure P g E ≤ ENNReal.ofReal (∫ X, g X ^ 2 * G X ∂P) := by
  set T := {X | g X = 0} ∪ {X | 1 ≤ G X}
  have hT : MeasurableSet T :=
    (measurableSet_eq_fun hgc.measurable measurable_const).union
      (measurableSet_le measurable_const hGm)
  have hET : E ⊆ T := fun X hX => by
    by_cases h : g X = 0
    · exact Or.inl h
    · exact Or.inr (hE X hX h)
  have hnn : 0 ≤ᵐ[P] fun X => g X ^ 2 * G X :=
    Eventually.of_forall fun X => mul_nonneg (sq_nonneg _) (hG0 X)
  calc testMeasure P g E ≤ testMeasure P g T := measure_mono hET
    _ = ∫⁻ X in T, ENNReal.ofReal (g X ^ 2) ∂P := by
        unfold testMeasure; exact withDensity_apply _ hT
    _ = ∫⁻ X, T.indicator (fun X => ENNReal.ofReal (g X ^ 2)) X ∂P :=
        (lintegral_indicator hT _).symm
    _ ≤ ∫⁻ X, ENNReal.ofReal (g X ^ 2 * G X) ∂P := by
        refine lintegral_mono fun X => ?_
        by_cases hX : X ∈ T
        · rw [Set.indicator_of_mem hX]
          rcases hX with h0 | h1
          · simp only [Set.mem_ofPred_eq] at h0; simp [h0]
          · simp only [Set.mem_ofPred_eq] at h1
            exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (sq_nonneg _) h1)
        · rw [Set.indicator_of_notMem hX]; exact bot_le
    _ = ENNReal.ofReal (∫ X, g X ^ 2 * G X ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

/-! ### Arithmetic of one level -/

lemma combine_arith {Sg A Bc CD CT Cm m e e' J3 J6 x y : ℝ} (hCD : 0 ≤ CD) (hCT : 0 ≤ CT)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hee : e ≤ e') (hJ3 : 0 ≤ J3) (hJ : J3 ≤ J6) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hCm : CD + 2 * CT ≤ Cm) (hS : Sg ≤ A + Bc)
    (hA : A ≤ CD * (m * e * 1 + J6 * 1 + x + y))
    (hB : Bc ≤ CT * (x + J3 * 1) + CT * (y + J6 * 1)) :
    Sg ≤ Cm * (m * e' * 1 + J6 * 1 + x + y) := by
  have hJ6 : 0 ≤ J6 := hJ3.trans hJ
  have h1 : CT * (x + J3 * 1) + CT * (y + J6 * 1) ≤ 2 * CT * (m * e * 1 + J6 * 1 + x + y) := by
    have := mul_le_mul_of_nonneg_left hJ hCT
    have := mul_nonneg hCT (mul_nonneg hm he)
    nlinarith
  have hP0 : 0 ≤ m * e * 1 + J6 * 1 + x + y := by positivity
  have h2 : (CD + 2 * CT) * (m * e * 1 + J6 * 1 + x + y) ≤
      Cm * (m * e' * 1 + J6 * 1 + x + y) := by
    have hme : m * e * 1 ≤ m * e' * 1 := by
      simpa using mul_le_mul_of_nonneg_left hee hm
    have hCm0 : 0 ≤ Cm := by linarith
    calc (CD + 2 * CT) * (m * e * 1 + J6 * 1 + x + y)
        ≤ Cm * (m * e * 1 + J6 * 1 + x + y) := mul_le_mul_of_nonneg_right hCm hP0
      _ ≤ Cm * (m * e' * 1 + J6 * 1 + x + y) :=
          mul_le_mul_of_nonneg_left (by linarith) hCm0
  nlinarith

/-! ### Measurability of the selection function -/

lemma continuous_selFunBP (u R C₀ : ℝ) {N : ℕ} (S : Finset ℕ) :
    Continuous fun X : ParticleConfig d N => ∑ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ +
      (mr N u j)⁻¹ * ∑ κ ∈ boxCells d R j, wBP u R j κ X * nQ j κ X) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.add
    (continuous_const.mul (continuous_finsetSum _ fun κ _ =>
      (continuous_wBP u R j κ).mul (continuous_nQ j κ))))

/-! ### The summed selection bound for the box family -/

/-- INTERNAL (proved below from I-B and I-C): `eq:eu-summed-selection` for the no-cutoff weights
over the box family, uniformly over the smooth class (both alternatives), with the two dyadic
tails of I-B and I-C. -/
def BPSummedSelStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ kap α : ℝ, ∀ η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∃ δ₁ ξ₁ δ₂ ξ₂ : ℝ, ∃ m₁ m₂ : ℕ, 0 < δ₁ ∧ 2 < (m₁ : ℝ) * ξ₁ ∧ 0 < δ₂ ∧ 2 < (m₂ : ℝ) * ξ₂ ∧
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L kap α C₁ b →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ (R : ℝ) (j : ℕ), (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₁ →
    ∑ κ ∈ boxCells d R j,
        ∫ X, f X ^ 2 * (wBP (wholeU d s) R j κ X * nQ j κ X) ∂bpLaw d N s bds β b ≤
      C * (mr N (wholeU d s) j *
            ((JJ j * side j ^ δ₁ + (JJ j ^ m₁) ^ (-ξ₁) +
              B * (JJ j ^ m₁) ^ (s + 2) * side j ^ (wholeU d s - s)) +
            (JJ j * side j ^ δ₂ + (JJ j ^ m₂) ^ (-ξ₂) +
              B * (JJ j ^ m₂) ^ (s + 2) * side j ^ (wholeU d s - s))) *
            ∫ X, f X ^ 2 ∂bpLaw d N s bds β b +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b +
          side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂bpLaw d N s bds β b) *
            PhysicalEnergy (bpLaw d N s bds β b) f) +
          mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) f)

lemma isProbability_bpLaw {N : ℕ} (hd : 0 < d) {s bds β : ℝ} (hs : 0 < s) (hbds : 0 ≤ bds)
    (hβ : 0 ≤ β) {b : OneParticle d → ℝ} (hb : ∫ x, Real.exp (b x) = 1) :
    IsProbabilityMeasure (bpLaw d N s bds β b) := by
  have hint : Integrable fun x => Real.exp (-(fun x => -b x) x) := by
    simp only [neg_neg]
    by_contra h
    rw [integral_undef h] at hb
    exact zero_ne_one hb
  exact (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (d := d) (N := N) hd hs
    (by positivity) (fun x => -b x) hint).1

lemma nonneg_e {B δ ξ s u : ℝ} (hB : 0 ≤ B) (m j : ℕ) :
    0 ≤ JJ j * side j ^ δ + (JJ j ^ m) ^ (-ξ) + B * (JJ j ^ m) ^ (s + 2) * side j ^ (u - s) := by
  have h1 := JJ_pos j
  have : 0 ≤ (JJ j ^ m) ^ (-ξ) := Real.rpow_nonneg (by positivity) _
  have : 0 ≤ (JJ j ^ m) ^ (s + 2) := Real.rpow_nonneg (by positivity) _
  have : 0 ≤ side j ^ δ := Real.rpow_nonneg (side_pos j).le _
  have : 0 ≤ side j ^ (u - s) := Real.rpow_nonneg (side_pos j).le _
  positivity

/-- `BPSummedSelStep` from I-B and I-C (with the integrated `fieldStep`, `frequencyLimitStep`). -/
theorem bpSummed_of_lanes (hB : BPLaneB) (hC : BPBackgroundModulusStep) : BPSummedSelStep := by
  intro d s bds hPar B L C₁ kap α η hη hηu
  obtain ⟨hd, hs1, hs2, hbds⟩ := hPar
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨hT, hDH⟩ := hB
  obtain ⟨ξ₁, m₁, δ₁, hξ11, hξ12, hmξ1, hδ1, hD1⟩ :=
    hDH d s bds ⟨hd, hs1, hs2, hbds⟩ B L C₁ kap α η hη hηu
  obtain ⟨ξ₂, m₂, δ₂, hξ21, hξ22, hmξ2, hδ2, hD2⟩ :=
    hC d s bds ⟨hd, hs1, hs2, hbds⟩ B L C₁ kap α η hη hηu
  obtain ⟨CW, hCW, hW⟩ := fieldStep d hd
  obtain ⟨b₁, hb₁, r₁, hr₁, CD₁, hCD₁, hdr1⟩ := hD1 CW hCW
  obtain ⟨b₂, hb₂, r₂, hr₂, CD₂, hCD₂, hdr2⟩ := hD2 CW hCW
  have hξ10 : 0 < ξ₁ := by linarith
  have hξ20 : 0 < ξ₂ := by linarith
  obtain ⟨CT₁, hCT₁, hc1⟩ :=
    hT d s bds ⟨hd, hs1, hs2, hbds⟩ B L C₁ kap α η hη hηu ξ₁ m₁ hξ10 hξ12 CW hCW b₁ hb₁
  obtain ⟨CT₂, hCT₂, hc2⟩ :=
    hT d s bds ⟨hd, hs1, hs2, hbds⟩ B L C₁ kap α η hη hηu ξ₂ m₂ hξ20 hξ22 CW hCW b₂ hb₂
  refine ⟨δ₁, ξ₁, δ₂, ξ₂, m₁, m₂, hδ1, hmξ1, hδ2, hmξ2, min (min r₁ r₂) 1,
    lt_min (lt_min hr₁ hr₂) one_pos, (CD₁ + 2 * CT₁) + (CD₂ + 2 * CT₂), by positivity, ?_⟩
  intro N hN2 β hβ0 hβB b hcls f hf hfc R j hlo hhi
  have hN1 : 1 ≤ N := by omega
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have hr1 : side j ≤ r₁ := hhi.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : side j ≤ r₂ := hhi.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrO : side j ≤ 1 := hhi.trans (min_le_right _ _)
  have hProb : IsProbabilityMeasure (bpLaw d N s bds β b) :=
    isProbability_bpLaw (by omega) hs0 hbds.le hβ0 hcls.2.1.2.2.1
  have hFin : IsFiniteMeasure (bpLaw d N s bds β b) := inferInstance
  choose Wf hWf using hW j
  have hFP : ∀ κ, FieldProps CW j (cellCenter j κ) (Wf κ) := fun κ => (hWf κ).1
  have hWs : ∀ κ, ContDiff ℝ ∞ (Wf κ) := fun κ => (hWf κ).1.1
  have hdiv : ∀ κ x, ∑ k', (fderiv ℝ (Wf κ) x (EuclideanSpace.single k' 1)) k' =
      psiQ j κ x := fun κ x => (hWf κ).2 x
  have hE00 : 0 ≤ ∫ X, f X ^ 2 ∂bpLaw d N s bds β b := integral_nonneg fun X => sq_nonneg _
  have hEn0 : 0 ≤ PhysicalEnergy (bpLaw d N s bds β b) f := integral_nonneg fun X => sq_nonneg _
  have he₁ := nonneg_e (δ := δ₁) (ξ := ξ₁) (s := s) (u := wholeU d s) hB0 m₁ j
  have he₂ := nonneg_e (δ := δ₂) (ξ := ξ₂) (s := s) (u := wholeU d s) hB0 m₂ j
  have hJ3 : 0 ≤ JJ j ^ 3 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b :=
    mul_nonneg (pow_nonneg (JJ_pos j).le 3) hE00
  have hJ36 : JJ j ^ 3 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b ≤
      JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_JJ j) (by norm_num)) hE00
  have hx0 : 0 ≤ side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂bpLaw d N s bds β b) *
      PhysicalEnergy (bpLaw d N s bds β b) f) := mul_nonneg (side_pos j).le (Real.sqrt_nonneg _)
  have hy0 : 0 ≤ mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) f := by
    have := side_pos j; have := mr_nonneg N (wholeU d s) j; positivity
  have hm0 : 0 ≤ mr N (wholeU d s) j * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b :=
    mul_nonneg (mr_nonneg _ _ _) hE00
  rcases hcls.2.1.2.2.2 with hH | hMod
  · have hsum := bp_summed_instance (R := R) (mexp := m₁) (j := j) hd hN1 hs1 hs2 hbds
      hβ0 hξ11 hξ12 hb₁ hcls.1 hf hfc Wf hWs hdiv hFin
    have hdr := hdr1 N hN2 β hβ0 hβB b hcls hH f hf hfc R j hlo hr1 Wf hFP
    have hcost := hc1 N hN2 β hβ0 hβB b hcls f hf hfc R j hlo hrO Wf hFP
    have := combine_arith (m := mr N (wholeU d s) j * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b)
      (J6 := JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b)
      (Cm := (CD₁ + 2 * CT₁) + (CD₂ + 2 * CT₂)) hCD₁ hCT₁ hm0 he₁
      (le_add_of_nonneg_right he₂) hJ3 hJ36 hx0 hy0 (by linarith) hsum
      (by refine hdr.trans (le_of_eq ?_); ring) (by refine hcost.trans (le_of_eq ?_); ring)
    refine this.trans (le_of_eq ?_); ring
  · have hsum := bp_summed_instance (R := R) (mexp := m₂) (j := j) hd hN1 hs1 hs2 hbds
      hβ0 hξ21 hξ22 hb₂ hcls.1 hf hfc Wf hWs hdiv hFin
    have hdr := hdr2 N hN2 β hβ0 hβB b hcls hMod f hf hfc R j hlo hr2 Wf hFP
    have hcost := hc2 N hN2 β hβ0 hβB b hcls f hf hfc R j hlo hrO Wf hFP
    have := combine_arith (m := mr N (wholeU d s) j * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b)
      (J6 := JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b)
      (Cm := (CD₁ + 2 * CT₁) + (CD₂ + 2 * CT₂)) hCD₂ hCT₂ hm0 he₂
      (le_add_of_nonneg_left he₁) hJ3 hJ36 hx0 hy0 (by linarith) hsum
      (by refine hdr.trans (le_of_eq ?_); ring) (by refine hcost.trans (le_of_eq ?_); ring)
    refine this.trans (le_of_eq ?_); ring

/-! ### Fixed `N`: the event under `ν = f² P` -/

/-- Markov plus I-A at fixed `N` (`k` fixed in the sequence). -/
theorem testMeasure_mesoLevel_le {N : ℕ} {s K u η r₀ C₀ R : ℝ} {M : ℕ}
    (P : Measure (ParticleConfig d N)) [IsFiniteMeasure P]
    (g : ParticleConfig d N → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hC₀ : 0 ≤ C₀) (hR : ∀ X, g X ≠ 0 → ∀ a k, |ParticlePosition X a k| ≤ R)
    (hA : ∀ j : ℕ, (N : ℝ) ^ (-η) ≤ side j → ∀ X : ParticleConfig d N,
      (∀ a k, |ParticlePosition X a k| ≤ R) → FirstViolation K u M j X →
      1 ≤ C₀ * ((JJ j ^ 2)⁻¹ + (mr N u j)⁻¹ * ∑ κ ∈ boxCells d R j, wBP u R j κ X * nQ j κ X))
    (S : Finset ℕ)
    (hS : ∀ j, (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ → ((2 : ℝ) ^ j)⁻¹ ≤ r₀ → j ∈ S) :
    testMeasure P g (mesoLevelEvent s K u M N η r₀) ≤
      ENNReal.ofReal (∑ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ * ∫ X, g X ^ 2 ∂P +
        (mr N u j)⁻¹ * ∑ κ ∈ boxCells d R j,
          ∫ X, g X ^ 2 * (wBP u R j κ X * nQ j κ X) ∂P)) := by
  set G : ParticleConfig d N → ℝ := fun X => ∑ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ +
      (mr N u j)⁻¹ * ∑ κ ∈ boxCells d R j, wBP u R j κ X * nQ j κ X) with hG_def
  have hGc : Continuous G := continuous_selFunBP u R C₀ S
  have hterm0 : ∀ j (X : ParticleConfig d N), 0 ≤ C₀ * ((JJ j ^ 2)⁻¹ +
      (mr N u j)⁻¹ * ∑ κ ∈ boxCells d R j, wBP u R j κ X * nQ j κ X) := fun j X =>
    mul_nonneg hC₀ (add_nonneg (inv_nonneg.2 (pow_nonneg (JJ_pos j).le 2))
      (mul_nonneg (inv_nonneg.2 (mr_nonneg _ _ _)) (Finset.sum_nonneg fun κ _ =>
        mul_nonneg (wBP_nonneg _ _ _ _ _) (nQ_nonneg _ _ _))))
  have hG0 : ∀ X, 0 ≤ G X := fun X => Finset.sum_nonneg fun j _ => hterm0 j X
  have hFin : IsFiniteMeasure P := inferInstance
  have hintG : Integrable (fun X => g X ^ 2 * G X) P :=
    integrable_sq_mul_cont hFin hgc hgs hGc
  have hcover : ∀ X ∈ mesoLevelEvent s K u M N η r₀, g X ≠ 0 → 1 ≤ G X := by
    intro X hX hgX
    obtain ⟨j, -, hlo, hhi, hF⟩ := hX
    have hj := hS j hlo hhi
    have h1 := hA j hlo X (hR X hgX) hF
    exact h1.trans (Finset.single_le_sum (f := fun j' => C₀ * ((JJ j' ^ 2)⁻¹ +
      (mr N u j')⁻¹ * ∑ κ ∈ boxCells d R j', wBP u R j' κ X * nQ j' κ X))
      (fun j' _ => hterm0 j' X) hj)
  refine (testMeasure_le_of_cover P hgc hGc.measurable hG0 hintG _ hcover).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  have hg2 : Integrable (fun X => g X ^ 2) P := by
    simpa using integrable_sq_mul_cont hFin hgc hgs (continuous_const (y := (1 : ℝ)))
  have hint : ∀ j, ∀ κ, Integrable (fun X => g X ^ 2 * (wBP u R j κ X * nQ j κ X)) P :=
    fun j κ => integrable_sq_mul_cont hFin hgc hgs
      ((continuous_wBP u R j κ).mul (continuous_nQ j κ))
  have hexpand : ∀ X, g X ^ 2 * G X = ∑ j ∈ S, (C₀ * (JJ j ^ 2)⁻¹ * g X ^ 2 +
      ∑ κ ∈ boxCells d R j, C₀ * (mr N u j)⁻¹ * (g X ^ 2 * (wBP u R j κ X * nQ j κ X))) := by
    intro X
    simp only [G, Finset.mul_sum, mul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun κ _ => by ring
  have hintj : ∀ j ∈ S, Integrable (fun X => C₀ * (JJ j ^ 2)⁻¹ * g X ^ 2 +
      ∑ κ ∈ boxCells d R j, C₀ * (mr N u j)⁻¹ * (g X ^ 2 * (wBP u R j κ X * nQ j κ X))) P :=
    fun j _ => (hg2.const_mul _).add (integrable_finsetSum _ fun κ _ => (hint j κ).const_mul _)
  simp_rw [hexpand]
  rw [integral_finsetSum _ hintj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_add (hg2.const_mul _) (integrable_finsetSum _ fun κ _ =>
    (hint j κ).const_mul _), integral_const_mul, integral_finsetSum _ fun κ _ =>
    (hint j κ).const_mul _, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [integral_const_mul]; ring

/-! ### `BPIntermediateExclusionStmt` -/

/-- Final summation (adapted from `rmeso_of_steps`): I-A and the summed selection bound give
`BPIntermediateExclusionStmt`. -/
theorem bpIntermediate_of_steps (hA : BPSelectionStep) (hSS : BPSummedSelStep) :
    BPIntermediateExclusionStmt := by
  intro d s bds hPar B L C₁ kap α K hK M η hη hηu N βs bs g hseq ε hε
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hPar.1
  have hs0 : 0 < s := by linarith [hPar.2.1]
  have hu0 : 0 < wholeU d s := by unfold wholeU; linarith [hPar.2.2.1]
  have hus : s < wholeU d s := by unfold wholeU; linarith [hPar.2.2.1]
  have hηu' : η * wholeU d s < 1 := by rwa [lt_div_iff₀ hu0] at hηu
  have hη1 : η ≤ 1 := by
    have hu1 : 1 ≤ wholeU d s := by unfold wholeU; linarith [hPar.2.1]
    nlinarith
  obtain ⟨C₀, hC₀, hA'⟩ := hA d (wholeU d s) K η M hu0 hK hη hηu'
  obtain ⟨δ₁, ξ₁, δ₂, ξ₂, m₁, m₂, hδ1, hmξ1, hδ2, hmξ2, r₁, hr₁, Cm, hCm0, hS'⟩ :=
    hSS d s bds hPar B L C₁ kap α η hη hηu
  obtain ⟨hNmono, hN2, hβ, hcls, hgsm, -, hnorm, hE⟩ := hseq
  have hB : 0 ≤ B := (hβ 0).1.trans (hβ 0).2
  set t : ℕ → ℝ := fun j => tailTerm Cm B δ₁ ξ₁ s (wholeU d s) m₁ j +
    tailTerm Cm B δ₂ ξ₂ s (wholeU d s) m₂ j with ht_def
  have ht0 : ∀ j, 0 ≤ t j := fun j =>
    add_nonneg (tailTerm_nonneg hCm0 hB m₁ j) (tailTerm_nonneg hCm0 hB m₂ j)
  have hts : Summable t :=
    (summable_tailTerm hCm0 hB hδ1 (by linarith) hus hs0.le).add
      (summable_tailTerm hCm0 hB hδ2 (by linarith) hus hs0.le)
  have hev : ∀ᶠ j₀ in atTop, C₀ * ∑' i, t (i + j₀) < ε / 2 ∧ side j₀ ≤ r₁ := by
    have h1 : Tendsto (fun j₀ => C₀ * ∑' i, t (i + j₀)) atTop (𝓝 0) := by
      simpa using (tendsto_sum_nat_add t).const_mul C₀
    have h2 : Tendsto side atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact (h1.eventually (gt_mem_nhds (by linarith))).and (h2.eventually (ge_mem_nhds hr₁))
  obtain ⟨j₀, hj₀, hj₀r⟩ := hev.exists
  refine ⟨side j₀, side_pos j₀, ?_⟩
  have hNt : Tendsto (fun k => ((N k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNmono.tendsto_atTop
  have hlog := (tendsto_logPow_mul_rpow (ε := 1 - η * wholeU d s) (by linarith)).comp hNt
  have hlim : Tendsto (fun k => C₀ * Cm * (2 * ((1 + Real.log (N k) / Real.log 2) ^ 7 *
      ((N k : ℕ) : ℝ) ^ (-(1 - η * wholeU d s)))) +
      2 * C₀ * Cm * (2 * PhysicalEnergy (bpLaw d (N k) s bds (βs k) (bs k)) (g k)))
      atTop (𝓝 0) := by
    have := ((hlog.const_mul 2).const_mul (C₀ * Cm)).add
      ((hE.const_mul 2).const_mul (2 * C₀ * Cm))
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with k hk
  have hn2 : 2 ≤ N k := hN2 k
  have hn1 : 1 ≤ N k := by omega
  have hProb : IsProbabilityMeasure (bpLaw d (N k) s bds (βs k) (bs k)) :=
    isProbability_bpLaw (by have := hPar.1; omega) hs0 hPar.2.2.2.le (hβ k).1 (hcls k).2.1.2.2.1
  obtain ⟨R, -, hR⟩ := BPExclusion.exists_coord_bound (hgsm k).2
  set S := (Finset.range (N k + 1)).filter fun j =>
    ((N k : ℕ) : ℝ) ^ (-η) ≤ side j ∧ side j ≤ side j₀ with hS_def
  have hSmem : ∀ j ∈ S, ((N k : ℕ) : ℝ) ^ (-η) ≤ side j ∧ side j ≤ side j₀ := fun j hj =>
    (Finset.mem_filter.1 hj).2
  have hmeso := testMeasure_mesoLevel_le (s := s) (K := K) (M := M) (r₀ := side j₀)
    (bpLaw d (N k) s bds (βs k) (bs k)) (g k) (hgsm k).1.continuous (hgsm k).2 hC₀ hR
    (fun j hlo X hX hF => hA' (N k) j hn1 hlo R X hX hF) S
    (fun j hlo hhi => by
      refine Finset.mem_filter.2 ⟨?_, hlo, hhi⟩
      rw [Finset.mem_range]
      have hn0 : (0 : ℝ) < N k := by exact_mod_cast hn1
      have h1 : (2 : ℝ) ^ j ≤ ((N k : ℕ) : ℝ) ^ η := by
        have := inv_anti₀ (Real.rpow_pos_of_pos hn0 _) hlo
        rwa [inv_inv, Real.rpow_neg hn0.le, inv_inv] at this
      have h2 : ((N k : ℕ) : ℝ) ^ η ≤ N k := by
        calc ((N k : ℕ) : ℝ) ^ η ≤ ((N k : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hη1
          _ = N k := Real.rpow_one _
      have h3 : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self
      have : (j : ℝ) < N k := by linarith
      have : j < N k := by exact_mod_cast this
      omega)
  refine hmeso.trans (ENNReal.ofReal_le_ofReal ?_)
  set E := PhysicalEnergy (bpLaw d (N k) s bds (βs k) (bs k)) (g k)
  have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  have hlev : ∀ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ * ∫ X, g k X ^ 2 ∂bpLaw d (N k) s bds (βs k) (bs k) +
      (mr (N k) (wholeU d s) j)⁻¹ * ∑ κ ∈ boxCells d R j,
        ∫ X, g k X ^ 2 * (wBP (wholeU d s) R j κ X * nQ j κ X)
          ∂bpLaw d (N k) s bds (βs k) (bs k)) ≤
      C₀ * t j + C₀ * Cm * ((JJ j ^ 6 + 1) / mr (N k) (wholeU d s) j) +
        2 * C₀ * Cm * (side j ^ 2 * E) := by
    intro j hj
    have hcore := hS' (N k) hn2 (βs k) (hβ k).1 (hβ k).2 (bs k) (hcls k) (g k) (hgsm k).1
      (hgsm k).2 R j (hSmem j hj).1 ((hSmem j hj).2.trans hj₀r)
    rw [hnorm k] at hcore ⊢
    refine (level_arith hC₀ hCm0 (one_le_mr hn1 hu0.le hηu' (hSmem j hj).1) hE0
      (side_pos j).le hcore).trans ?_
    have htj : (JJ j ^ 2)⁻¹ + Cm * ((JJ j * side j ^ δ₁ + (JJ j ^ m₁) ^ (-ξ₁) +
        B * (JJ j ^ m₁) ^ (s + 2) * side j ^ (wholeU d s - s)) +
        (JJ j * side j ^ δ₂ + (JJ j ^ m₂) ^ (-ξ₂) +
        B * (JJ j ^ m₂) ^ (s + 2) * side j ^ (wholeU d s - s))) ≤ t j := by
      have et : t j = tailTerm Cm B δ₁ ξ₁ s (wholeU d s) m₁ j +
          tailTerm Cm B δ₂ ξ₂ s (wholeU d s) m₂ j := rfl
      have : 0 ≤ (JJ j ^ 2)⁻¹ := inv_nonneg.2 (pow_nonneg (JJ_pos j).le 2)
      rw [et, tailTerm, tailTerm, mul_add]
      linarith
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left htj hC₀) le_rfl) le_rfl
  refine (Finset.sum_le_sum hlev).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hS1 : ∑ j ∈ S, t j ≤ ∑' i, t (i + j₀) := by
    refine sum_le_tail ht0 hts S j₀ fun j hj => ?_
    refine le_of_not_gt fun hlt => ?_
    have : side j₀ < side j := by
      unfold side
      exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hlt)
    linarith [(hSmem j hj).2]
  have hS2 := sum_J6_div_mr_le hn1 hη.le hη1 hu0.le S fun j hj => (hSmem j hj).1
  have hS3 : ∑ j ∈ S, side j ^ 2 * E ≤ 2 * E := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (sum_side_sq_le S) hE0
  have hCC : 0 ≤ C₀ * Cm := mul_nonneg hC₀ hCm0
  have e1 := mul_le_mul_of_nonneg_left hS1 hC₀
  have e2 := mul_le_mul_of_nonneg_left hS2 hCC
  have e3 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 2 * C₀ * Cm)
  linarith

/-- **I-D**: `thm:boundedprofile#intermediate-exclusion` from the three lanes. -/
theorem bpIntermediate_of_lanes (hA : BPSelectionStep) (hB : BPLaneB)
    (hC : BPBackgroundModulusStep) : BPIntermediateExclusionStmt :=
  bpIntermediate_of_steps hA (bpSummed_of_lanes hB hC)

end RieszPoincare.Providers.BPInter
