module

public import Mathlib
public import UniformLSI.Lib.Replace.Hole
public import UniformLSI.Lib.Replace.JumpOne

/-!
# The unified conditional replacement (`prop:unified-conditional-replacement`)

`Ent_P(f²) ≤ C 𝓔_P(f) + Cj J[u^far]` for the positive Coulomb core law `P`, and the truncated
variant `Ent_P(f²) ≤ C_H 𝓔_P(f) + Cj J[u^far 1_{u > H}]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.Completion
  UniformLSI.Lib.SmallStrength UniformLSI.Lib.Reveal UniformLSI.Lib.GlobalPI

noncomputable section

variable {d N : ℕ}

/-- Bounds of the tilted references. -/
theorem tilt_facts {KR : Torus d → ℝ} (hKRi : Integrable KR (torusHaar d))
    {MR : ℝ} (hMR0 : 0 ≤ MR) (hMR : ∀ x, |KR x| ≤ MR) {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {B β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) {qlo qhi : ℝ} (hqlo : 0 < qlo)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (r : Measure (Torus d)) [IsProbabilityMeasure r] :
    (∀ i, Measurable (tiltRef (heatSmooth KR ε) β q r i)) ∧
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo * Real.exp (-2 * max B 0 * MR) ≤
        tiltRef (heatSmooth KR ε) β q r i x ∧
        tiltRef (heatSmooth KR ε) β q r i x ≤ max qhi qlo * Real.exp (2 * max B 0 * MR)) ∧
      (∀ i, ∫ x, tiltRef (heatSmooth KR ε) β q r i x ∂torusHaar d = 1) := by
  have hB'0 : 0 ≤ max B 0 := le_max_right _ _
  have hβB' : β ≤ max B 0 := hβB.trans (le_max_left _ _)
  have hKc : Continuous (heatSmooth KR ε) := continuous_heatSmooth hKRi hε
  have hKM : ∀ x, |heatSmooth KR ε x| ≤ MR := Regular.abs_heatSmooth_le_of_bound hKRi hMR hε
  have hβM := mul_le_mul_of_nonneg_right hβB' hMR0
  refine ⟨measurable_tiltRef hKc β hqm r, fun i => ?_,
    integral_tiltRef hKc β hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1 r⟩
  filter_upwards [tiltRef_bounds hKc hKM hβ hqm hqlo.le hqb hq1 r i] with x hx
  refine ⟨le_trans ?_ hx.1, hx.2.trans ?_⟩
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hqlo.le
    linarith
  · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hqlo.le.trans (le_max_right _ _))
    linarith

/-- Clamping references with a.e. two-sided bounds to pointwise bounds. -/
theorem clamp_facts {q2 : Fin N → Torus d → ℝ} (hm : ∀ i, Measurable (q2 i)) {lo hi : ℝ}
    (hlohi : lo ≤ hi) (hb : ∀ i, ∀ᵐ x ∂torusHaar d, lo ≤ q2 i x ∧ q2 i x ≤ hi)
    (h1 : ∀ i, ∫ x, q2 i x ∂torusHaar d = 1) :
    ∃ q3 : Fin N → Torus d → ℝ, (∀ i, Measurable (q3 i)) ∧ (∀ i x, lo ≤ q3 i x ∧ q3 i x ≤ hi) ∧
      (∀ i, q2 i =ᵐ[torusHaar d] q3 i) ∧ (∀ i, ∫ x, q3 i x ∂torusHaar d = 1) := by
  have hae : ∀ i, q2 i =ᵐ[torusHaar d] fun x => max lo (min (q2 i x) hi) := fun i => by
    filter_upwards [hb i] with x hx
    rw [min_eq_left hx.2, max_eq_right hx.1]
  refine ⟨fun i x => max lo (min (q2 i x) hi),
    fun i => measurable_const.max ((hm i).min measurable_const),
    fun i x => ⟨le_max_left _ _, max_le hlohi (min_le_right _ _)⟩, hae, fun i => ?_⟩
  rw [← integral_congr_ae (hae i), h1 i]

/-- The replacement bound with an explicit jump constant `C_at q₊/q₋`. -/
theorem master_bound (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    (B qlo qhi : ℝ) (hqlo : 0 < qlo) {R : ℝ} (hR : 0 < R) (hR16 : R ≤ 1 / 16) {Cat : ℝ}
    (hCat : 1 ≤ Cat)
    (hfact : ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
        [IsProbabilityMeasure (coreLaw d ((d : ℝ) - 2) a p R ε β q r)]
        (F : Config d N → ℝ≥0) (hFm : Measurable F),
        Integrable (fun X => (F X : ℝ)) (coreLaw d ((d : ℝ) - 2) a p R ε β q r) →
        entropyExt (coreLaw d ((d : ℝ) - 2) a p R ε β q r) F hFm.aemeasurable ≤
          ENNReal.ofReal Cat *
            ∑ i : Fin N, ∫⁻ xA, condEnt (X := fun _ : Fin N => Torus d)
                (coreLaw d ((d : ℝ) - 2) a p R ε β q r) F hFm {i}ᶜ xA
              ∂(splitMeasure (X := fun _ : Fin N => Torus d)
                  (coreLaw d ((d : ℝ) - 2) a p R ε β q r) {i}ᶜ).fst)
    {MR : ℝ} (hMR0 : 0 ≤ MR) (hMR : ∀ x, |longKernel d ((d : ℝ) - 2) a p R x| ≤ MR) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
        [IsProbabilityMeasure (coreLaw d ((d : ℝ) - 2) a p R ε β q r)]
        (f : Config d N → ℝ) (hf : IsSmoothTest f),
        entropyExt (coreLaw d ((d : ℝ) - 2) a p R ε β q r) (fun X => (f X ^ 2).toNNReal)
            ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
          ENNReal.ofReal
            (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂coreLaw d ((d : ℝ) - 2) a p R ε β q r +
              Cat * (max qhi qlo * Real.exp (2 * max B 0 * MR) /
                (qlo * Real.exp (-2 * max B 0 * MR))) *
                jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β
                (tiltRef (heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε) β q r)
                (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N)
                  (Real.sqrt ε) X i) f) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd' : (d : ℝ) - 2 < d := by linarith
  have hKRi : Integrable (longKernel d ((d : ℝ) - 2) a p R) (torusHaar d) :=
    integrable_longKernel a hsd' p R
  have hB'0 : 0 ≤ max B 0 := le_max_right _ _
  set Qlo := qlo * Real.exp (-2 * max B 0 * MR) with hQlo
  set Qhi := max qhi qlo * Real.exp (2 * max B 0 * MR) with hQhi
  have hQlo0 : 0 < Qlo := mul_pos hqlo (Real.exp_pos _)
  have hQloQhi : Qlo ≤ Qhi := by
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hqlo.le.trans (le_max_right _ _))
    nlinarith [mul_nonneg hB'0 hMR0]
  obtain ⟨Csp, hCsp0, hhole⟩ := hole_split d hd a ha p hp hR hR16 B Qlo Qhi
  set k := Qhi / Qlo with hk
  have hk0 : 0 ≤ k := div_nonneg (hQlo0.le.trans hQloQhi) hQlo0.le
  refine ⟨Cat * Csp, mul_nonneg (by linarith) hCsp0, ?_⟩
  intro N β hβ hβB ε hε hεR q hqm hqb hq1 r _ _ u hu
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  obtain ⟨hq2m, hq2b, hq21⟩ := tilt_facts hKRi hMR0 hMR hεr hβ hβB hqlo hqm hqb hq1 r
  set q2 := tiltRef (heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε) β q r with hq2
  obtain ⟨q3, hq3m, hq3b, hq3ae, hq31⟩ := clamp_facts hq2m hQloQhi hq2b hq21
  obtain ⟨hSm, hS0, hSe, hSi, -⟩ := short_facts d hd ha hp hR ε
  obtain ⟨CS, hCS⟩ := exists_bound_of_isSmoothTest (isSmoothTest_short d hd a hp hR hε)
  set S := shortKernel d ((d : ℝ) - 2) a p R ε with hS
  have hCSle : ∀ x, S x ≤ CS := fun x => (le_abs_self _).trans (hCS (fun _ => x))
  have hb : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  set v : Torus d → ℝ := fun y => β / N * S y with hv
  have hvok : VOk v := ⟨measurable_const.mul hSm, fun y => mul_nonneg hb (hS0 y),
    fun y => by simp only [hv, hSe y], hSi.const_mul _⟩
  set G := pinData (k := N) (J := 0) v (fun l => l.elim0) (fun l => l.elim0) q3 with hG
  have hGok : G.Ok Qhi := pinData_ok hvok _ (fun l => l.elim0) _ q3 hq3m
    (fun i x => hQlo0.le.trans (hq3b i x).1) (fun i x => (hq3b i x).2) hq31
  have hP3 : coreLaw d ((d : ℝ) - 2) a p R ε β q r = repLaw S β q3 := by
    show repLaw S β q2 = repLaw S β q3
    exact repLaw_congr_ae _ _ hq3ae
  have hPG : coreLaw d ((d : ℝ) - 2) a p R ε β q r = Qm G := by
    rw [hP3, CoreFact.repLaw_eq_pinnedLaw S hSm hS0 β hβ q3 hq3m
      (fun i x => hQlo0.le.trans (hq3b i x).1) Qhi (fun i x => (hq3b i x).2) hq31
      (fun l => l.elim0) (fun l => l.elim0)]
    exact pinnedLaw_eq_Qm hvok.ve _ _ q3
  have hs3 := std_short d hd ha hp hR ε hβ hQlo0 hq3m hq3b hq31
  -- the hole laws
  have hhp : ∀ (i : Fin N) (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d),
      Regular.holePot G i xA = pointPot S (fun _ => (β / N).toNNReal) xA := fun i xA =>
    funext fun x => by
      simp only [Regular.holePot, hG, pinData, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        pointPot, Real.coe_toNNReal _ hb, hv]
  have hκ : ∀ (i : Fin N) (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d) y,
      siteCond S β q3 ((splitEquiv (X := fun _ : Fin N => Torus d)
        ({i}ᶜ : Finset (Fin N))).symm (xA, y)) i = condRef (G.q i) (Regular.holePot G i xA) := by
    intro i xA y
    rw [hhp]
    show condRef (q3 i) (sitePot S β _ i) = condRef (q3 i) _
    congr 1
    funext z
    unfold sitePot pointPot
    simp only [Real.coe_toNNReal _ hb]
    rw [Finset.mul_sum]
    exact (sum_compl_eq i xA y (fun w => β / N * S (z - w))).symm
  have hhole' : ∀ (i : Fin N) (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
      [IsProbabilityMeasure (condRef (G.q i) (Regular.holePot G i xA))]
      (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (condRef (G.q i) (Regular.holePot G i xA)) (fun X => (f X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (Csp * ∫ X, ‖labeledGradient f hf X‖ ^ 2
            ∂condRef (G.q i) (Regular.holePot G i xA) +
          k * ∫ Y, (fun X : Config d N => farRow S (β / N) (Real.sqrt ε) X i)
              ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
                (xA, (Regular.eB i).symm Y)) *
            (f Y - ∫ Y', f Y' ∂condRef (G.q i) (Regular.holePot G i xA)) ^ 2
            ∂condRef (G.q i) (Regular.holePot G i xA)) := by
    intro i xA hinst f hf
    have heq : condRef (G.q i) (Regular.holePot G i xA) =
        condRef (q3 i) (pointPot S (fun _ => (β / N).toNNReal) xA) := by
      show condRef (q3 i) (Regular.holePot G i xA) = _
      rw [hhp]
    have hinst' : IsProbabilityMeasure
        (condRef (q3 i) (pointPot S (fun _ => (β / N).toNNReal) xA)) := by
      rw [← heq]; exact hinst
    have h := hhole N β hβ hβB ε hε hεR (q3 i) (hq3m i) hQlo0 (hq3b i) i xA f hf
    rw [@Regular.entropyExt_congr_measure _ _ _ _ hinst hinst' heq _ _
      ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable, heq]
    exact h
  -- assemble
  set P := coreLaw d ((d : ℝ) - 2) a p R ε β q r with hP
  set F : Config d N → ℝ≥0 := fun X => (u X ^ 2).toNNReal with hF
  have hFm : Measurable F := ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal
  have hFi : Integrable (fun X => (F X : ℝ)) P := by
    obtain ⟨Cu, hCu⟩ := exists_bound_of_isSmoothTest hu
    refine Integrable.of_bound hFm.coe_nnreal_real.aestronglyMeasurable (Cu ^ 2)
      (Eventually.of_forall fun X => ?_)
    show ‖((u X ^ 2).toNNReal : ℝ)‖ ≤ Cu ^ 2
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hCu X
    nlinarith [abs_nonneg (u X), sq_abs (u X)]
  have h1 := hfact N β hβ hβB ε hεR q hqm
    (fun i => (hqb i).mono fun _ hx => ⟨hqlo.le.trans hx.1, hx.2⟩) hq1 r F hFm hFi
  have hfB : BM u := ⟨measurable_of_isSmoothTest hu, exists_bound_of_isSmoothTest hu⟩
  have hW : ∀ i, BM (fun X : Config d N => farRow S (β / N) (Real.sqrt ε) X i) := fun i =>
    bm_farRow hSm hS0 hCSle _ _ i
  have hsite : ∀ i : Fin N, ∫⁻ xA, condEnt (X := fun _ : Fin N => Torus d) P F hFm ({i}ᶜ) xA
      ∂(splitMeasure (X := fun _ : Fin N => Torus d) P ({i}ᶜ)).fst ≤
      ENNReal.ofReal (Csp * ∫ X, blk (labeledGradient u hu X) i ∂P +
        k * ∫ X, farRow S (β / N) (Real.sqrt ε) X i * jumpInner S β q3 u i X ∂P) := fun i =>
    site_bound_extra hGok rfl P hPG hu i hCsp0 hk0 (fun X => siteCond S β q3 X i) (hκ i) (hW i)
      (fun X => farRow_nonneg hS0 hb _ X i) ((hW i).mul (bm_jumpInner hs3 hfB i)) (hhole' i)
  have hterm : ∀ i : Fin N, 0 ≤ Csp * ∫ X, blk (labeledGradient u hu X) i ∂P +
      k * ∫ X, farRow S (β / N) (Real.sqrt ε) X i * jumpInner S β q3 u i X ∂P := fun i =>
    add_nonneg (mul_nonneg hCsp0 (integral_nonneg fun X => blk_nonneg _ _))
      (mul_nonneg hk0 (integral_nonneg fun X => mul_nonneg (farRow_nonneg hS0 hb _ X i)
        (jumpInner_nonneg _ _ _ _ _ _)))
  have hE : ∑ i : Fin N, Csp * ∫ X, blk (labeledGradient u hu X) i ∂P =
      Csp * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂P := by
    rw [← Finset.mul_sum,
      ← integral_finsetSum _ fun i _ => (bm_blk_labeledGradient hu i).integrable]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    exact (norm_sq_eq_sum_blk _).symm
  have hJ : ∑ i : Fin N, k * ∫ X, farRow S (β / N) (Real.sqrt ε) X i * jumpInner S β q3 u i X ∂P =
      k * jumpForm S β q2 (fun i X => farRow S (β / N) (Real.sqrt ε) X i) u := by
    rw [← Finset.mul_sum, jumpForm_congr_ae S β hq3ae, jumpForm_eq, ← hP3]
  calc entropyExt P (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable
      ≤ ENNReal.ofReal Cat * ∑ i : Fin N, ∫⁻ xA,
          condEnt (X := fun _ : Fin N => Torus d) P F hFm ({i}ᶜ) xA
          ∂(splitMeasure (X := fun _ : Fin N => Torus d) P ({i}ᶜ)).fst := h1
    _ ≤ ENNReal.ofReal Cat * ∑ i : Fin N, ENNReal.ofReal
          (Csp * ∫ X, blk (labeledGradient u hu X) i ∂P +
            k * ∫ X, farRow S (β / N) (Real.sqrt ε) X i * jumpInner S β q3 u i X ∂P) := by
        gcongr with i
        exact hsite i
    _ = ENNReal.ofReal (Cat * (Csp * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂P +
          k * jumpForm S β q2 (fun i X => farRow S (β / N) (Real.sqrt ε) X i) u)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hterm i,
          ← ENNReal.ofReal_mul (by linarith), Finset.sum_add_distrib, hE, hJ]
    _ = _ := by
        congr 1
        ring

/-- **`prop:unified-conditional-replacement`** (`eq:replacement-entropy-start` and the truncated
variant), positive Coulomb core `G_ε = shortKernel d (d-2) a p R ε`, `0 < ε ≤ R²`, core law
`P = coreLaw d (d-2) a p R ε β q r` (references `q_{i,r} = tiltRef K_{R,ε} β q r i`), `λ = β/N`,
`h = √ε`.  The radius `R` and the factorization constant `C_at` are those of
`Completion.common_completion`; `Cj` stands for `(q₊/q₋) C_at`.  The second conjunct is the
`u_i^far 1_{u_i > H}` variant with an `H`-dependent energy constant and the same `Cj`. -/
theorem conditional_replacement (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    (B qlo qhi : ℝ) (hqlo : 0 < qlo) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 16 ∧ ∃ Cj : ℝ, 0 ≤ Cj ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
        ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
        (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
        (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
        ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
          [IsProbabilityMeasure (coreLaw d ((d : ℝ) - 2) a p R ε β q r)]
          (f : Config d N → ℝ) (hf : IsSmoothTest f),
          entropyExt (coreLaw d ((d : ℝ) - 2) a p R ε β q r) (fun X => (f X ^ 2).toNNReal)
              ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
            ENNReal.ofReal
              (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂coreLaw d ((d : ℝ) - 2) a p R ε β q r +
                Cj * jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β
                  (tiltRef (heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε) β q r)
                  (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N)
                    (Real.sqrt ε) X i) f)) ∧
      ∀ H : ℝ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
        ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
        (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
        (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
        ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
          [IsProbabilityMeasure (coreLaw d ((d : ℝ) - 2) a p R ε β q r)]
          (f : Config d N → ℝ) (hf : IsSmoothTest f),
          entropyExt (coreLaw d ((d : ℝ) - 2) a p R ε β q r) (fun X => (f X ^ 2).toNNReal)
              ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
            ENNReal.ofReal
              (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂coreLaw d ((d : ℝ) - 2) a p R ε β q r +
                Cj * jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β
                  (tiltRef (heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε) β q r)
                  (fun i X => if H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i
                    then farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N)
                      (Real.sqrt ε) X i else 0) f) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
  have hsd' : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  obtain ⟨R, hR, hR16, ⟨Cat, hCat, hfact⟩, -⟩ :=
    common_completion d hd2 ((d : ℝ) - 2) a B qlo qhi hs0 le_rfl ha hqlo p hpR
  have hKRc : Continuous (longKernel d ((d : ℝ) - 2) a p R) :=
    continuous_longKernel hsd' p hR hd1
  have hKRi : Integrable (longKernel d ((d : ℝ) - 2) a p R) (torusHaar d) :=
    integrable_longKernel a hsd' p R
  obtain ⟨MR, hMR0, hMR⟩ := exists_abs_le_of_continuous hKRc
  obtain ⟨Cm, hCm0, hmaster⟩ :=
    master_bound d hd a ha p hp B qlo qhi hqlo hR hR16 hCat hfact hMR0 hMR
  have hB'0 : 0 ≤ max B 0 := le_max_right _ _
  set Qlo := qlo * Real.exp (-2 * max B 0 * MR) with hQlo
  set Qhi := max qhi qlo * Real.exp (2 * max B 0 * MR) with hQhi
  have hQlo0 : 0 < Qlo := mul_pos hqlo (Real.exp_pos _)
  have hQloQhi : Qlo ≤ Qhi := by
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hqlo.le.trans (le_max_right _ _))
    nlinarith [mul_nonneg hB'0 hMR0]
  obtain ⟨C1, hC10, hC1⟩ := jumpForm_one_le d hd a ha p hp hR hR16 B Qlo Qhi hQlo0
  have hk0 : 0 ≤ Qhi / Qlo := div_nonneg (hQlo0.le.trans hQloQhi) hQlo0.le
  have hCk : 0 ≤ Cat * (Qhi / Qlo) := mul_nonneg (by linarith) hk0
  refine ⟨R, hR, hR16, Cat * (Qhi / Qlo), hCk, ⟨Cm, hCm0, hmaster⟩, fun H =>
    ⟨Cm + Cat * (Qhi / Qlo) * max H 0 * C1, by positivity, ?_⟩⟩
  intro N β hβ hβB ε hε hεR q hqm hqb hq1 r _ _ u hu
  have hm := hmaster N β hβ hβB ε hε hεR q hqm hqb hq1 r u hu
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  obtain ⟨hq2m, hq2b, hq21⟩ := tilt_facts hKRi hMR0 hMR hεr hβ hβB hqlo hqm hqb hq1 r
  obtain ⟨q3, hq3m, hq3b, hq3ae, hq31⟩ := clamp_facts hq2m hQloQhi hq2b hq21
  obtain ⟨hSm, hS0, -, -, -⟩ := short_facts d hd ha hp hR ε
  obtain ⟨CS, hCS⟩ := exists_bound_of_isSmoothTest (isSmoothTest_short d hd a hp hR hε)
  have hCSle : ∀ x, shortKernel d ((d : ℝ) - 2) a p R ε x ≤ CS := fun x =>
    (le_abs_self _).trans (hCS (fun _ => x))
  have hs3 := std_short d hd ha hp hR ε hβ hQlo0 hq3m hq3b hq31
  have hfB : BM u := ⟨measurable_of_isSmoothTest hu, exists_bound_of_isSmoothTest hu⟩
  have hb : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  have hJ := jumpForm_le hs3 hfB
    (b := fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i)
    (b' := fun i X => if H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i
      then farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i else 0)
    (fun i => bm_farRow hSm hS0 hCSle _ _ i) (fun i => bm_truncRow hSm hS0 hCSle _ _ H i)
    (c := max H 0) fun i X => by
      split_ifs with hc
      · linarith [le_max_right H 0]
      · have := farRow_le_fullRow hS0 hb (Real.sqrt ε) X i
        linarith [le_max_left H 0, not_lt.1 hc]
  rw [← jumpForm_congr_ae _ β hq3ae, ← jumpForm_congr_ae _ β hq3ae,
    ← jumpForm_congr_ae _ β hq3ae] at hJ
  have hJ1 := hC1 N β hβ hβB ε hε hεR _ hq2m hq2b hq21 u hu
  have hPeq : coreLaw d ((d : ℝ) - 2) a p R ε β q r =
      repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β
        (tiltRef (heatSmooth (longKernel d ((d : ℝ) - 2) a p R) ε) β q r) := rfl
  rw [← hPeq] at hJ1
  have t1 := mul_le_mul_of_nonneg_left hJ hCk
  have t2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ1 (le_max_right H 0)) hCk
  linarith

end

end UniformLSI.Lib.Replace

end
