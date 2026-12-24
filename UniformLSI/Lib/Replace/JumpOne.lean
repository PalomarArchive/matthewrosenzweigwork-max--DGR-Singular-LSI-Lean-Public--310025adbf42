module

public import Mathlib
public import UniformLSI.Lib.Replace.Basic

/-!
# The unweighted replacement form

`J[1] ≤ 4 ∑_i P Var_{ν_i}(f)`, and with the one-site Poincaré inequality `J[1] ≤ C 𝓔_P(f)`
(`jumpForm_one_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds UniformLSI.Lib.GlobalPI

noncomputable section

section JumpOne

variable {d N : ℕ} {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem siteOp_update_self (i : Fin N) (h : Config d N → ℝ) (X : Config d N) (z : Torus d) :
    siteOp g β q i h (Function.update X i z) = siteOp g β q i h X := by
  unfold siteOp
  simp only [siteWeight_update_self, siteZ_update_self, Function.update_idem]

theorem integral_site_eq (hs : Std g β q qp) (X : Config d N) (i : Fin N) (h : Torus d → ℝ) :
    ∫ Y, h (Y 0) ∂siteCond g β q X i =
      (∫ z, siteWeight g β q X i z * h z ∂torusHaar d) / siteZ g β q X i :=
  integral_siteCond hs X i h

theorem siteVar_eq_siteOp (hs : Std g β q qp) (f : Config d N → ℝ) (X : Config d N)
    (i : Fin N) :
    siteVar g β q f X i =
      siteOp g β q i (fun Z => (f Z - siteOp g β q i f Z) ^ 2) X := by
  have hm : ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond g β q X i = siteOp g β q i f X :=
    integral_siteCond hs X i (fun z => f (Function.update X i z))
  unfold siteVar
  rw [hm, integral_siteCond hs X i (fun z => (f (Function.update X i z) - siteOp g β q i f X) ^ 2)]
  show _ = (∫ z, siteWeight g β q X i z *
    (fun Z => (f Z - siteOp g β q i f Z) ^ 2) (Function.update X i z) ∂torusHaar d) /
      siteZ g β q X i
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [siteOp_update_self]

/-- One-site bound `∫_P ∫ |f(X) - f(X^{i→z})|² dν_i ≤ 4 ∫_P Var_{ν_i}(f)`. -/
theorem jump_site_le (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    ∫ X, (1 : ℝ) * ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond g β q X i
        ∂repLaw g β q ≤
      4 * ∫ X, siteVar g β q f X i ∂repLaw g β q := by
  have := hs.isProb
  set m := siteOp g β q i f with hmdef
  have hm : BM m := (bm_foldOp hs [i] hf : BM (siteOp g β q i f))
  have hfm : BM (fun Z => (f Z - m Z) ^ 2) := (hf.sub hm).pow 2
  set v := siteOp g β q i (fun Z => (f Z - m Z) ^ 2) with hvdef
  have hv : BM v := (bm_foldOp hs [i] hfm : BM (siteOp g β q i (fun Z => (f Z - m Z) ^ 2)))
  have hvar : ∀ X, siteVar g β q f X i = v X := fun X => siteVar_eq_siteOp hs f X i
  have hpt : ∀ X, (1 : ℝ) * ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2
      ∂siteCond g β q X i ≤ 2 * (f X - m X) ^ 2 + 2 * v X := by
    intro X
    have hZ := hs.siteZ_pos X i
    rw [one_mul, integral_siteCond hs X i (fun z => (f X - f (Function.update X i z)) ^ 2)]
    have hw := hs.bm_w X i
    have hfu : BM (fun z => f (Function.update X i z)) := hf.comp (measurable_update X)
    have i1 : Integrable (fun z => siteWeight g β q X i z * (f X - f (Function.update X i z)) ^ 2)
        (torusHaar d) := (hw.mul (((BM.const (f X)).sub hfu).pow 2)).integrable
    have i2 : Integrable (fun z => siteWeight g β q X i z *
        (2 * (f X - m X) ^ 2 + 2 * (f (Function.update X i z) - m X) ^ 2)) (torusHaar d) :=
      (hw.mul ((BM.const (2 * (f X - m X) ^ 2)).add
        (((hfu.sub (BM.const (m X))).pow 2).const_mul 2))).integrable
    have hle := integral_mono i1 i2 fun z => by
      simp only
      refine mul_le_mul_of_nonneg_left ?_ (siteWeight_nonneg hs.q0 X i z)
      nlinarith [sq_nonneg (f X + f (Function.update X i z) - 2 * m X)]
    have hrhs : (∫ z, siteWeight g β q X i z *
        (2 * (f X - m X) ^ 2 + 2 * (f (Function.update X i z) - m X) ^ 2) ∂torusHaar d) /
          siteZ g β q X i = 2 * (f X - m X) ^ 2 + 2 * v X := by
      have i3 : Integrable (fun z => siteWeight g β q X i z * (2 * (f X - m X) ^ 2))
          (torusHaar d) := (hw.mul (BM.const _)).integrable
      have i4 : Integrable (fun z => siteWeight g β q X i z *
          (2 * (f (Function.update X i z) - m X) ^ 2)) (torusHaar d) :=
        (hw.mul (((hfu.sub (BM.const (m X))).pow 2).const_mul 2)).integrable
      simp_rw [mul_add]
      rw [integral_add i3 i4, integral_mul_const]
      have e4 : ∫ z, siteWeight g β q X i z * (2 * (f (Function.update X i z) - m X) ^ 2)
          ∂torusHaar d = 2 * ∫ z, siteWeight g β q X i z *
            (f (Function.update X i z) - m (Function.update X i z)) ^ 2 ∂torusHaar d := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hmdef, siteOp_update_self]
        ring
      rw [e4, show ∫ z, siteWeight g β q X i z ∂torusHaar d = siteZ g β q X i from rfl, hvdef]
      unfold siteOp
      field_simp
    rw [← hrhs]
    exact div_le_div_of_nonneg_right hle hZ.le
  have hI : Integrable (fun X => 2 * (f X - m X) ^ 2 + 2 * v X) (repLaw g β q) :=
    ((hfm.const_mul 2).add (hv.const_mul 2)).integrable
  have h1 := integral_mono_of_nonneg (Eventually.of_forall fun X => mul_nonneg zero_le_one
    (integral_nonneg fun Y => sq_nonneg _)) hI (Eventually.of_forall hpt)
  refine h1.trans (le_of_eq ?_)
  have hsv : ∫ X, v X ∂repLaw g β q = ∫ X, (f X - m X) ^ 2 ∂repLaw g β q :=
    integral_siteOp hs i hfm
  rw [integral_add ((hfm.const_mul 2).integrable) ((hv.const_mul 2).integrable),
    integral_const_mul, integral_const_mul, ← hsv]
  simp_rw [hvar]
  ring

end JumpOne

/-- `J[1] ≤ C 𝓔_P(f)` (after `eq:replacement-form`): the unweighted replacement form is bounded
by the energy, for the positive Coulomb core and references with common two-sided bounds. -/
theorem jumpForm_one_le (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B qlo qhi : ℝ) (hqlo : 0 < qlo) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q (fun _ _ => 1) f ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
            ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q := by
  have _ := hR1
  obtain ⟨qH, hqHdef⟩ : ∃ x : ℝ, x = max qhi qlo := ⟨_, rfl⟩
  have hloH : qlo ≤ qH := hqHdef ▸ le_max_right _ _
  have hhiH : qhi ≤ qH := hqHdef ▸ le_max_left _ _
  obtain ⟨Cc, hCc0, hCc⟩ := core_site_pi d hd a ha p hp hR B qlo qH hqlo
  refine ⟨4 * Cc, by positivity, ?_⟩
  intro N β hβ0 hβB ε hε _ q hqm hqb hq1 f hf
  -- clamp the densities
  set q' : Fin N → Torus d → ℝ := fun i x => max qlo (min (q i x) qH) with hq'
  have hq'm : ∀ i, Measurable (q' i) := fun i =>
    measurable_const.max ((hqm i).min measurable_const)
  have hq'b : ∀ i z, qlo ≤ q' i z ∧ q' i z ≤ qH := fun i z =>
    ⟨le_max_left _ _, max_le hloH (min_le_right _ _)⟩
  have hq'ae : ∀ i, q i =ᵐ[torusHaar d] q' i := fun i => by
    filter_upwards [hqb i] with x hx
    show q i x = max qlo (min (q i x) qH)
    rw [min_eq_left (hx.2.trans hhiH), max_eq_right hx.1]
  have hq'1 : ∀ i, ∫ x, q' i x ∂torusHaar d = 1 := fun i => by
    rw [← integral_congr_ae (hq'ae i), hq1 i]
  rw [jumpForm_congr_ae _ _ hq'ae, repLaw_congr_ae _ _ hq'ae]
  have hs := std_short d hd ha hp hR ε hβ0 hqlo hq'm hq'b hq'1
  have := hs.isProb
  have hfB : BM f := ⟨measurable_of_isSmoothTest hf, exists_bound_of_isSmoothTest hf⟩
  set G := shortKernel d ((d : ℝ) - 2) a p R ε with hG
  have hsite : ∀ i, ∫ X, siteVar G β q' f X i ∂repLaw G β q' ≤
      Cc * ∫ X, blk (labeledGradient f hf X) i ∂repLaw G β q' := by
    intro i
    have hb := bm_blk_labeledGradient hf i
    have hv : BM (fun X => siteVar G β q' f X i) := by
      have h := (bm_foldOp hs [i] ((hfB.sub (bm_foldOp hs [i] hfB : BM (siteOp G β q' i f))).pow 2) :
        BM (siteOp G β q' i (fun Z => (f Z - siteOp G β q' i f Z) ^ 2)))
      have e : (fun X => siteVar G β q' f X i) =
          siteOp G β q' i (fun Z => (f Z - siteOp G β q' i f Z) ^ 2) :=
        funext fun X => siteVar_eq_siteOp hs f X i
      rw [e]; exact h
    have hop : BM (siteOp G β q' i (fun Z => blk (labeledGradient f hf Z) i)) :=
      (bm_foldOp hs [i] hb : BM (siteOp G β q' i (fun Z => blk (labeledGradient f hf Z) i)))
    calc ∫ X, siteVar G β q' f X i ∂repLaw G β q'
        ≤ ∫ X, Cc * siteOp G β q' i (fun Z => blk (labeledGradient f hf Z) i) X
            ∂repLaw G β q' :=
          integral_mono hv.integrable (hop.const_mul Cc).integrable fun X =>
            hCc N β hβ0 hβB ε hε q' hq'm hq'b hq'1 f hf X i
      _ = Cc * ∫ X, blk (labeledGradient f hf X) i ∂repLaw G β q' := by
          rw [integral_const_mul, integral_siteOp hs i hb]
  unfold jumpForm
  calc ∑ i, ∫ X, (fun _ _ => (1 : ℝ)) i X * ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2
        ∂siteCond G β q' X i ∂repLaw G β q'
      ≤ ∑ i, 4 * (Cc * ∫ X, blk (labeledGradient f hf X) i ∂repLaw G β q') :=
        Finset.sum_le_sum fun i _ => (jump_site_le hs hfB i).trans
          (mul_le_mul_of_nonneg_left (hsite i) (by norm_num))
    _ = 4 * Cc * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q' := by
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          ← integral_finsetSum _ fun i _ => (bm_blk_labeledGradient hf i).integrable]
        have e : ∫ X, ∑ i, blk (labeledGradient f hf X) i ∂repLaw G β q' =
            ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q' :=
          integral_congr_ae (Eventually.of_forall fun X => (norm_sq_eq_sum_blk _).symm)
        rw [e]; ring

end

end UniformLSI.Lib.Replace

end
