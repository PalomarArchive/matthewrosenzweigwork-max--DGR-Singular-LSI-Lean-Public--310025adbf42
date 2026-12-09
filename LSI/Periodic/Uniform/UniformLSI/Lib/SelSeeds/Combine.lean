module

public import Mathlib
public import UniformLSI.Lib.GlobalPI.Slice
public import UniformLSI.Lib.ReplGap.Main

/-!
# From one-site bounds to the seed bound

If on every slice the weight `w_i` satisfies a centred bound `ν_i(w_i (f - ν_i f)²) ≤ A ν_i|∇_i f|²`
and a mean bound `ν_i(w_i) ≤ E_i` with `E_i` independent of `x_i`, then splitting
`f² ≤ 2(f - ν_i f)² + 2(ν_i f)²`, using `(ν_i f)² ≤ ν_i(f²)` and the invariance `P ν_i = P` gives
`P(f² ∑_i w_i) ≤ 2A 𝓔_P(f) + 2 P((∑_i E_i) f²)` (`seed_sum_le`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GlobalPI UniformLSI.Lib.GroundState

noncomputable section

section Combine

variable {d N : ℕ} {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem siteOp_eq (X : Config d N) (i : Fin N) (h : Config d N → ℝ) :
    siteOp g β q i h X =
      (∫ z, siteWeight g β q X i z * h (Function.update X i z) ∂torusHaar d) / siteZ g β q X i :=
  rfl

theorem integrable_siteWeight_mul (hs : Std g β q qp) (X : Config d N) (i : Fin N)
    {h : Torus d → ℝ} (hh : BM h) :
    Integrable (fun z => siteWeight g β q X i z * h z) (torusHaar d) :=
  ((hs.bm_w X i).mul hh).integrable

/-- `(ν_i f)² ≤ ν_i(f²)` in weighted form. -/
theorem sq_mean_le (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (X : Config d N)
    (i : Fin N) :
    ((∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d) /
        siteZ g β q X i) ^ 2 ≤
      (∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2 ∂torusHaar d) /
        siteZ g β q X i := by
  have hZ := hs.siteZ_pos X i
  have h := siteZ_sq_mul_siteVar hs hf X i
  have hv := mul_nonneg (sq_nonneg (siteZ g β q X i)) (siteVar_nonneg (g := g) (β := β) (q := q) f X i)
  rw [h] at hv
  rw [div_pow, div_le_div_iff₀ (by positivity) hZ]
  nlinarith

theorem seed_sum_le (hs : Std g β q qp) {f : Config d N → ℝ} (hf : IsSmoothTest f)
    {w : Fin N → Config d N → ℝ} (hw : ∀ i, BM (w i)) (hw0 : ∀ i X, 0 ≤ w i X)
    {E : Fin N → Config d N → ℝ} (hE : ∀ i, BM (E i))
    (hEu : ∀ i X z, E i (Function.update X i z) = E i X) {A : ℝ}
    (hcent : ∀ i X, ∫ Y, w i (Function.update X i (Y 0)) *
        (f (Function.update X i (Y 0)) -
          ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond g β q X i) ^ 2 ∂siteCond g β q X i ≤
      A * ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i ∂siteCond g β q X i)
    (hmean : ∀ i X, ∫ Y, w i (Function.update X i (Y 0)) ∂siteCond g β q X i ≤ E i X) :
    ∫ X, f X ^ 2 * ∑ i, w i X ∂repLaw g β q ≤
      2 * A * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw g β q +
        2 * ∫ X, (∑ i, E i X) * f X ^ 2 ∂repLaw g β q := by
  have := hs.isProb
  have hfB : BM f := ⟨measurable_of_isSmoothTest hf, exists_bound_of_isSmoothTest hf⟩
  set H : Fin N → Config d N → ℝ := fun i Z => blk (labeledGradient f hf Z) i with hH
  have hHB : ∀ i, BM (H i) := fun i => bm_blk_labeledGradient hf i
  -- the pointwise one-site bound
  have hsite : ∀ i X, siteOp g β q i (fun Z => f Z ^ 2 * w i Z) X ≤
      2 * A * siteOp g β q i (H i) X + 2 * siteOp g β q i (fun Z => E i Z * f Z ^ 2) X := by
    intro i X
    have hZ := hs.siteZ_pos X i
    set Z := siteZ g β q X i
    set u : Torus d → ℝ := fun z => f (Function.update X i z) with hu
    set wt : Torus d → ℝ := fun z => w i (Function.update X i z) with hwt
    have huB : BM u := hfB.comp (measurable_update X)
    have hwB : BM wt := (hw i).comp (measurable_update X)
    set c : ℝ := (∫ z, siteWeight g β q X i z * u z ∂torusHaar d) / Z with hc
    have hcν : ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond g β q X i = c :=
      integral_siteCond hs X i u
    have h1 := hcent i X
    rw [hcν, integral_siteCond hs X i (fun z => wt z * (u z - c) ^ 2),
      integral_siteCond hs X i (fun z => H i (Function.update X i z))] at h1
    have h2 := hmean i X
    rw [integral_siteCond hs X i wt] at h2
    have hJ := sq_mean_le hs hfB X i
    -- the weighted integrals
    have hi1 : Integrable (fun z => siteWeight g β q X i z * (wt z * (u z - c) ^ 2))
        (torusHaar d) := integrable_siteWeight_mul hs X i (hwB.mul ((huB.sub (BM.const c)).pow 2))
    have hi2 : Integrable (fun z => siteWeight g β q X i z * wt z) (torusHaar d) :=
      integrable_siteWeight_mul hs X i hwB
    have hmono : ∫ z, siteWeight g β q X i z * (u z ^ 2 * wt z) ∂torusHaar d ≤
        2 * ∫ z, siteWeight g β q X i z * (wt z * (u z - c) ^ 2) ∂torusHaar d +
          2 * c ^ 2 * ∫ z, siteWeight g β q X i z * wt z ∂torusHaar d := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul 2)
        (hi2.const_mul _)]
      refine integral_mono (integrable_siteWeight_mul hs X i ((huB.pow 2).mul hwB))
        ((hi1.const_mul 2).add (hi2.const_mul _)) fun z => ?_
      have hW0 : 0 ≤ siteWeight g β q X i z := siteWeight_nonneg hs.q0 X i z
      have hw0' : 0 ≤ wt z := hw0 i _
      have : u z ^ 2 * wt z ≤ 2 * (wt z * (u z - c) ^ 2) + 2 * c ^ 2 * wt z := by
        nlinarith [sq_nonneg (u z - 2 * c), mul_nonneg hw0' (sq_nonneg (u z - 2 * c))]
      calc siteWeight g β q X i z * (u z ^ 2 * wt z)
          ≤ siteWeight g β q X i z * (2 * (wt z * (u z - c) ^ 2) + 2 * c ^ 2 * wt z) :=
            mul_le_mul_of_nonneg_left this hW0
        _ = 2 * (siteWeight g β q X i z * (wt z * (u z - c) ^ 2)) +
            2 * c ^ 2 * (siteWeight g β q X i z * wt z) := by ring
    -- assemble
    have hE0 : 0 ≤ E i X := by
      refine le_trans ?_ h2
      exact div_nonneg (integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z)
        (hw0 i _)) hZ.le
    have hEf : siteOp g β q i (fun Z => E i Z * f Z ^ 2) X =
        E i X * ((∫ z, siteWeight g β q X i z * u z ^ 2 ∂torusHaar d) / Z) := by
      rw [siteOp_eq]
      simp_rw [hEu i X]
      rw [mul_div_assoc', ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hu]
      ring
    rw [siteOp_eq, siteOp_eq, hEf]
    have hm2 : 0 ≤ (∫ z, siteWeight g β q X i z * u z ^ 2 ∂torusHaar d) / Z :=
      div_nonneg (integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z)
        (sq_nonneg _)) hZ.le
    have hmono' := div_le_div_of_nonneg_right hmono hZ.le
    have e1 : (∫ z, siteWeight g β q X i z * (f (Function.update X i z) ^ 2 *
        w i (Function.update X i z)) ∂torusHaar d) =
        ∫ z, siteWeight g β q X i z * (u z ^ 2 * wt z) ∂torusHaar d := rfl
    rw [e1]
    have hm0 : 0 ≤ (∫ z, siteWeight g β q X i z * wt z ∂torusHaar d) / Z :=
      div_nonneg (integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z)
        (hw0 i _)) hZ.le
    have hc2 : c ^ 2 * ((∫ z, siteWeight g β q X i z * wt z ∂torusHaar d) / Z) ≤
        (∫ z, siteWeight g β q X i z * u z ^ 2 ∂torusHaar d) / Z * E i X :=
      mul_le_mul hJ h2 hm0 hm2
    have e2 : (2 * (∫ z, siteWeight g β q X i z * (wt z * (u z - c) ^ 2) ∂torusHaar d) +
        2 * c ^ 2 * ∫ z, siteWeight g β q X i z * wt z ∂torusHaar d) / Z =
        2 * ((∫ z, siteWeight g β q X i z * (wt z * (u z - c) ^ 2) ∂torusHaar d) / Z) +
          2 * (c ^ 2 * ((∫ z, siteWeight g β q X i z * wt z ∂torusHaar d) / Z)) := by
      field_simp
    rw [e2] at hmono'
    have e3 : (∫ z, siteWeight g β q X i z * H i (Function.update X i z) ∂torusHaar d) / Z =
        (∫ z, siteWeight g β q X i z * (fun z => H i (Function.update X i z)) z ∂torusHaar d) /
          Z := rfl
    rw [e3]
    nlinarith [h1, hmono', hc2]
  -- integrate
  have hP : ∀ i, ∫ X, f X ^ 2 * w i X ∂repLaw g β q ≤
      2 * A * ∫ X, H i X ∂repLaw g β q + 2 * ∫ X, E i X * f X ^ 2 ∂repLaw g β q := by
    intro i
    have hB1 : BM (fun Z => f Z ^ 2 * w i Z) := (hfB.pow 2).mul (hw i)
    have hB2 : BM (fun Z => E i Z * f Z ^ 2) := (hE i).mul (hfB.pow 2)
    have hb1 : BM (siteOp g β q i (fun Z => f Z ^ 2 * w i Z)) := bm_foldOp hs [i] hB1
    have hb2 : BM (siteOp g β q i (H i)) := bm_foldOp hs [i] (hHB i)
    have hb3 : BM (siteOp g β q i (fun Z => E i Z * f Z ^ 2)) := bm_foldOp hs [i] hB2
    rw [← integral_siteOp hs i hB1, ← integral_siteOp hs i (hHB i), ← integral_siteOp hs i hB2,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hb2.const_mul _).integrable (hb3.const_mul _).integrable]
    exact integral_mono hb1.integrable ((hb2.const_mul _).add (hb3.const_mul _)).integrable
      fun X => hsite i X
  have hsum1 : ∫ X, f X ^ 2 * ∑ i, w i X ∂repLaw g β q =
      ∑ i, ∫ X, f X ^ 2 * w i X ∂repLaw g β q := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => ((hfB.pow 2).mul (hw i)).integrable
  have hsum2 : ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw g β q = ∑ i, ∫ X, H i X ∂repLaw g β q := by
    rw [← integral_finsetSum _ fun i _ => (hHB i).integrable]
    exact integral_congr_ae (Eventually.of_forall fun X => norm_sq_eq_sum_blk _)
  have hsum3 : ∫ X, (∑ i, E i X) * f X ^ 2 ∂repLaw g β q =
      ∑ i, ∫ X, E i X * f X ^ 2 ∂repLaw g β q := by
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ fun i _ => ((hE i).mul (hfB.pow 2)).integrable
  rw [hsum1, hsum2, hsum3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hP i

end Combine

end

end UniformLSI.Lib.SelSeeds

end
