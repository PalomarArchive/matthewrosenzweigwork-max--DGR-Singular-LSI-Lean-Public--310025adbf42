module

public import Mathlib
public import UniformLSI.Lib.Replace.Basic
public import UniformLSI.Lib.Replace.ShortSplit

/-!
# Rows and the weighted replacement form

`farRow` as a sum of far parts, its bounds and measurability, and monotonicity of `jumpForm` in
the weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

theorem farRow_eq (G : Torus d → ℝ) (lam h : ℝ) (X : Config d N) (i : Fin N) :
    farRow G lam h X i = ∑ j ∈ Finset.univ.erase i, lam * farPart G h (X i - X j) := by
  unfold farRow farPart
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : h ≤ torusDist (X i - X j) <;> simp [hc]

theorem farRow_nonneg {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ℝ) (X : Config d N) (i : Fin N) : 0 ≤ farRow G lam h X i := by
  rw [farRow_eq]
  exact Finset.sum_nonneg fun j _ => mul_nonneg hlam (farPart_nonneg hG0 h _)

theorem farPart_le {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) (h : ℝ) (x : Torus d) :
    farPart G h x ≤ G x := by
  unfold farPart; split_ifs
  · exact le_rfl
  · exact hG0 x

theorem farRow_le_fullRow {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ℝ) (X : Config d N) (i : Fin N) : farRow G lam h X i ≤ fullRow G lam X i := by
  rw [farRow_eq]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (farPart_le hG0 h _) hlam

theorem measurable_fullRow {G : Torus d → ℝ} (hGm : Measurable G) (lam : ℝ) (i : Fin N) :
    Measurable (fun X : Config d N => fullRow G lam X i) :=
  Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (hGm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))

theorem bm_farRow {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) {CG : ℝ}
    (hCG : ∀ x, G x ≤ CG) (lam h : ℝ) (i : Fin N) :
    BM (fun X : Config d N => farRow G lam h X i) := by
  have e : (fun X : Config d N => farRow G lam h X i) =
      fun X => ∑ j ∈ Finset.univ.erase i, lam * farPart G h (X i - X j) :=
    funext fun X => farRow_eq G lam h X i
  rw [e]
  refine BM.sum _ fun j _ => BM.const_mul ?_ lam
  refine ⟨(measurable_farPart hGm h).comp ((measurable_pi_apply i).sub (measurable_pi_apply j)),
    CG, fun X => ?_⟩
  rw [abs_of_nonneg (farPart_nonneg hG0 h _)]
  exact (farPart_le hG0 h _).trans (hCG _)

theorem bm_truncRow {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) {CG : ℝ}
    (hCG : ∀ x, G x ≤ CG) (lam h H : ℝ) (i : Fin N) :
    BM (fun X : Config d N => if H < fullRow G lam X i then farRow G lam h X i else 0) := by
  obtain ⟨hm, C, hC⟩ := bm_farRow (N := N) hGm hG0 hCG lam h i
  refine ⟨Measurable.ite (measurableSet_lt measurable_const (measurable_fullRow hGm lam i)) hm
    measurable_const, |C|, fun X => ?_⟩
  simp only
  split_ifs
  · exact (hC X).trans (le_abs_self _)
  · simp

/-- The inner replacement integral `∫ |f(X) - f(X^{i→z})|² dν_i^X(z)`. -/
def jumpInner (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (f : Config d N → ℝ)
    (i : Fin N) (X : Config d N) : ℝ :=
  ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond G β q X i

theorem jumpForm_eq (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (b : Fin N → Config d N → ℝ) (f : Config d N → ℝ) :
    jumpForm G β q b f = ∑ i, ∫ X, b i X * jumpInner G β q f i X ∂repLaw G β q := rfl

theorem jumpInner_nonneg (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (f : Config d N → ℝ) (i : Fin N) (X : Config d N) : 0 ≤ jumpInner G β q f i X :=
  integral_nonneg fun _ => sq_nonneg _

theorem bm_jumpInner {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}
    (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    BM (jumpInner g β q f i) := by
  obtain ⟨Cf, hCf0, hCf⟩ := hf.exists_bound
  have hΦ : BM (Function.uncurry fun X Y : Config d N => (f X - f Y) ^ 2) := by
    refine ⟨((hf.1.comp measurable_fst).sub (hf.1.comp measurable_snd)).pow_const 2,
      4 * Cf ^ 2, fun p => ?_⟩
    simp only [Function.uncurry]
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_le.1 (hCf p.1)
    have h2 := abs_le.1 (hCf p.2)
    nlinarith
  have e : jumpInner g β q f i = fun X =>
      (∫ z, siteWeight g β q X i z * (fun X Y : Config d N => (f X - f Y) ^ 2) X
        (Function.update X i z) ∂torusHaar d) / siteZ g β q X i :=
    funext fun X => integral_siteCond hs X i (fun z => (f X - f (Function.update X i z)) ^ 2)
  refine ⟨?_, 4 * Cf ^ 2, fun X => ?_⟩
  · rw [e]
    exact (bm_siteInner hs i hΦ).1.div (hs.bm_siteZ i).1
  · rw [abs_of_nonneg (jumpInner_nonneg _ _ _ _ _ _), e]
    have hZ := hs.siteZ_pos X i
    rw [div_le_iff₀ hZ]
    have hle := integral_mono (integrable_siteInner hs i hΦ X)
      (((hs.bm_w X i).integrable).mul_const (4 * Cf ^ 2)) fun z => by
        simp only
        refine mul_le_mul_of_nonneg_left ?_ (siteWeight_nonneg hs.q0 X i z)
        have h1 := abs_le.1 (hCf X)
        have h2 := abs_le.1 (hCf (Function.update X i z))
        nlinarith
    rw [integral_mul_const] at hle
    calc _ ≤ _ := hle
      _ = 4 * Cf ^ 2 * siteZ g β q X i := by rw [mul_comm]; rfl

/-- Monotonicity of the weighted replacement form in the weights. -/
theorem jumpForm_le {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}
    (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) {b b' : Fin N → Config d N → ℝ}
    (hb : ∀ i, BM (b i)) (hb' : ∀ i, BM (b' i)) {c : ℝ} (hle : ∀ i X, b i X ≤ b' i X + c) :
    jumpForm g β q b f ≤ jumpForm g β q b' f + c * jumpForm g β q (fun _ _ => 1) f := by
  have := hs.isProb
  rw [jumpForm_eq, jumpForm_eq, jumpForm_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hI := bm_jumpInner hs hf i
  have i1 := ((hb i).mul hI).integrable (μ := repLaw g β q)
  have i2 := ((hb' i).mul hI).integrable (μ := repLaw g β q)
  have i3 := (((BM.const (1 : ℝ)).mul hI).const_mul c).integrable (μ := repLaw g β q)
  calc ∫ X, b i X * jumpInner g β q f i X ∂repLaw g β q
      ≤ ∫ X, (b' i X * jumpInner g β q f i X + c * (1 * jumpInner g β q f i X))
          ∂repLaw g β q := integral_mono i1 (i2.add i3) fun X => by
        have := mul_le_mul_of_nonneg_right (hle i X) (jumpInner_nonneg g β q f i X)
        simp only
        linarith
    _ = _ := by rw [integral_add i2 i3, integral_const_mul]

end

end UniformLSI.Lib.Replace

end
