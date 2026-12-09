module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.FejerRep
public import UniformLSI.Lib.SmoothTransfer.Calc

/-!
# The `cas` features on configurations

`s_m(X) = Σ_i cas_m(x_i)` is a smooth test with `⟨∇s_m, v⟩ = Σ_i (cos θ_{m,i} - sin θ_{m,i})
θ_{m,i}(v)`, `θ_{m,i}(y) = 2π Σ_j m_j y_{(i,j)}`. Hence `|∇s_m|² ≤ N (1 + 2√2π|m|)²` and, over the
negation-closed set `M_n`, `Σ_m λ_m ⟨∇s_m, v⟩² ≤ N L_K² |v|²`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped ComplexOrder

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-- `θ_{m,i}(y) = 2π Σ_j m_j y_{(i,j)}`. -/
noncomputable def phaseN (m : Fin d → ℤ) (i : Fin N) : Cover d N →L[ℝ] ℝ :=
  ∑ j, (2 * Real.pi * (m j : ℝ)) • EuclideanSpace.proj (i, j)

theorem phaseN_apply (m : Fin d → ℤ) (i : Fin N) (y : Cover d N) :
    phaseN m i y = ∑ j, 2 * Real.pi * (m j : ℝ) * y (i, j) := by
  simp [phaseN]

theorem phaseN_neg_apply (m : Fin d → ℤ) (i : Fin N) (y : Cover d N) :
    phaseN (-m) i y = -phaseN m i y := by
  simp only [phaseN_apply, Pi.neg_apply, Int.cast_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mFourier_coverProj_N (m : Fin d → ℤ) (y : Cover d N) (i : Fin N) :
    UnitAddTorus.mFourier m (coverProj y i) = Complex.exp (phaseN m i y * I) := by
  have h : UnitAddTorus.mFourier m (coverProj y i) =
      ∏ j, fourier (m j) (((y (i, j) : ℝ)) : UnitAddCircle) := rfl
  rw [h, phaseN_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem cas_coverProj (m : Fin d → ℤ) (y : Cover d N) (i : Fin N) :
    cas m (coverProj y i) = Real.cos (phaseN m i y) + Real.sin (phaseN m i y) := by
  rw [cas, mFourier_coverProj_N, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem casSum_comp (m : Fin d → ℤ) :
    (fun X : Config d N => ∑ i, cas m (X i)) ∘ coverProj =
      fun y => ∑ i, (Real.cos (phaseN m i y) + Real.sin (phaseN m i y)) := by
  funext y
  simp only [Function.comp_apply, cas_coverProj]

theorem isSmoothTest_casSum (m : Fin d → ℤ) :
    IsSmoothTest (fun X : Config d N => ∑ i, cas m (X i)) := by
  unfold IsSmoothTest
  rw [casSum_comp]
  exact ContDiff.sum fun i _ => (Real.contDiff_cos.comp (phaseN m i).contDiff).add
    (Real.contDiff_sin.comp (phaseN m i).contDiff)

theorem inner_labeledGradient_casSum (m : Fin d → ℤ) (X : Config d N) (v : Cover d N) :
    inner ℝ (labeledGradient _ (isSmoothTest_casSum (N := N) m) X) v =
      ∑ i, (Real.cos (phaseN m i (coverRep X)) - Real.sin (phaseN m i (coverRep X))) *
        phaseN m i v := by
  rw [← fderiv_lift_apply, casSum_comp]
  set y := coverRep X
  have hd : HasFDerivAt (fun y => ∑ i, (Real.cos (phaseN m i y) + Real.sin (phaseN m i y)))
      (∑ i, (-Real.sin (phaseN m i y) • phaseN m i + Real.cos (phaseN m i y) • phaseN m i)) y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((phaseN m i).hasFDerivAt (x := y)).cos.add ((phaseN m i).hasFDerivAt (x := y)).sin
  rw [hd.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Bounds -/

theorem phaseN_sq_le (m : Fin d → ℤ) (i : Fin N) (v : Cover d N) :
    phaseN m i v ^ 2 ≤ 4 * Real.pi ^ 2 * freqSq m * ∑ j, v (i, j) ^ 2 := by
  rw [phaseN_apply]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => 2 * Real.pi * (m j : ℝ))
    (fun j => v (i, j))
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [freqSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem norm_sq_cover (v : Cover d N) : ‖v‖ ^ 2 = ∑ i, ∑ j, v (i, j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_casSum_sq_le (m : Fin d → ℤ) (X : Config d N) (v : Cover d N) :
    inner ℝ (labeledGradient _ (isSmoothTest_casSum (N := N) m) X) v ^ 2 ≤
      N * ∑ i, (Real.cos (phaseN m i (coverRep X)) - Real.sin (phaseN m i (coverRep X))) ^ 2 *
        phaseN m i v ^ 2 := by
  rw [inner_labeledGradient_casSum]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i =>
    (Real.cos (phaseN m i (coverRep X)) - Real.sin (phaseN m i (coverRep X))) * phaseN m i v)
  simpa [mul_pow] using this

/-- `|∇s_m|² ≤ N (1 + 2√2π|m|)²`. -/
theorem norm_labeledGradient_casSum_sq_le (m : Fin d → ℤ) (X : Config d N) :
    ‖labeledGradient _ (isSmoothTest_casSum (N := N) m) X‖ ^ 2 ≤
      N * (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq m)) ^ 2 := by
  set g := labeledGradient _ (isSmoothTest_casSum (N := N) m) X
  set C := (N : ℝ) * (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq m)) ^ 2
  have hf0 : 0 ≤ freqSq m := by unfold freqSq; positivity
  have hC : ∀ v, inner ℝ g v ^ 2 ≤ C * ‖v‖ ^ 2 := by
    intro v
    refine (inner_casSum_sq_le m X v).trans ?_
    have h1 : ∀ i, (Real.cos (phaseN m i (coverRep X)) - Real.sin (phaseN m i (coverRep X))) ^ 2 *
        phaseN m i v ^ 2 ≤ 8 * Real.pi ^ 2 * freqSq m * ∑ j, v (i, j) ^ 2 := by
      intro i
      set a := phaseN m i (coverRep X)
      have hc : (Real.cos a - Real.sin a) ^ 2 ≤ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a + Real.sin a)]
      have hp := phaseN_sq_le m i v
      have : 0 ≤ phaseN m i v ^ 2 := sq_nonneg _
      calc (Real.cos a - Real.sin a) ^ 2 * phaseN m i v ^ 2 ≤ 2 * phaseN m i v ^ 2 :=
            mul_le_mul_of_nonneg_right hc this
        _ ≤ 2 * (4 * Real.pi ^ 2 * freqSq m * ∑ j, v (i, j) ^ 2) := by linarith
        _ = _ := by ring
    have h2 : 8 * Real.pi ^ 2 * freqSq m ≤ (1 + 2 * Real.sqrt 2 * Real.pi *
        Real.sqrt (freqSq m)) ^ 2 := by
      have e : (2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq m)) ^ 2 =
          8 * Real.pi ^ 2 * freqSq m := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hf0]; ring
      have : 0 ≤ 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq m) := by positivity
      nlinarith
    calc (N : ℝ) * ∑ i, (Real.cos (phaseN m i (coverRep X)) -
          Real.sin (phaseN m i (coverRep X))) ^ 2 * phaseN m i v ^ 2
        ≤ N * ∑ i, 8 * Real.pi ^ 2 * freqSq m * ∑ j, v (i, j) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) (Nat.cast_nonneg _)
      _ = N * (8 * Real.pi ^ 2 * freqSq m) * ‖v‖ ^ 2 := by
          rw [norm_sq_cover, ← Finset.mul_sum]; ring
      _ ≤ C * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hg := hC g
  rw [real_inner_self_eq_norm_sq] at hg
  rcases (sq_nonneg ‖g‖).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- **Lipschitz bound for the feature family.** -/
theorem sum_lam_inner_casSum_le {K : Torus d → ℝ}
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
    (n : ℕ) (X : Config d N) (v : Cover d N) :
    ∑ m ∈ fset n K, fw n m * fcoef K m *
        inner ℝ (labeledGradient _ (isSmoothTest_casSum (N := N) m) X) v ^ 2 ≤
      N * fourierLip K ^ 2 * ‖v‖ ^ 2 := by
  have hlam : ∀ m ∈ fset n K, 0 ≤ fw n m * fcoef K m := fun m hm =>
    (lam_pos_of_mem_fset hm).le
  calc ∑ m ∈ fset n K, fw n m * fcoef K m *
        inner ℝ (labeledGradient _ (isSmoothTest_casSum (N := N) m) X) v ^ 2
      ≤ ∑ m ∈ fset n K, fw n m * fcoef K m * (N * ∑ i,
          (Real.cos (phaseN m i (coverRep X)) - Real.sin (phaseN m i (coverRep X))) ^ 2 *
            phaseN m i v ^ 2) :=
        Finset.sum_le_sum fun m hm =>
          mul_le_mul_of_nonneg_left (inner_casSum_sq_le m X v) (hlam m hm)
    _ = N * ∑ i, ∑ m ∈ fset n K, fw n m * fcoef K m *
          ((Real.cos (phaseN m i (coverRep X)) - Real.sin (phaseN m i (coverRep X))) ^ 2 *
            phaseN m i v ^ 2) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    _ = N * ∑ i, ∑ m ∈ fset n K, 4 * Real.pi ^ 2 * (fw n m * fcoef K m) *
          (∑ j, (m j : ℝ) * v (i, j)) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hodd : ∑ m ∈ fset n K, fw n m * fcoef K m * (phaseN m i v ^ 2 *
            (Real.sin (phaseN m i (coverRep X)) * Real.cos (phaseN m i (coverRep X)))) = 0 := by
          refine sum_odd_eq_zero _ (fun m hm => neg_mem_fset hm) _ fun m => ?_
          rw [lam_neg, phaseN_neg_apply, phaseN_neg_apply, Real.sin_neg, Real.cos_neg]
          ring
        have hsplit : ∀ m, fw n m * fcoef K m *
            ((Real.cos (phaseN m i (coverRep X)) - Real.sin (phaseN m i (coverRep X))) ^ 2 *
              phaseN m i v ^ 2) =
            4 * Real.pi ^ 2 * (fw n m * fcoef K m) * (∑ j, (m j : ℝ) * v (i, j)) ^ 2 -
              2 * (fw n m * fcoef K m * (phaseN m i v ^ 2 *
                (Real.sin (phaseN m i (coverRep X)) * Real.cos (phaseN m i (coverRep X))))) := by
          intro m
          have hs := Real.sin_sq_add_cos_sq (phaseN m i (coverRep X))
          have hp : phaseN m i v = 2 * Real.pi * ∑ j, (m j : ℝ) * v (i, j) := by
            rw [phaseN_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hp]
          linear_combination (fw n m * fcoef K m * (2 * Real.pi *
            ∑ j, (m j : ℝ) * v (i, j)) ^ 2) * hs
        simp_rw [hsplit]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hodd, mul_zero, sub_zero]
    _ ≤ N * ∑ i, fourierLip K ^ 2 * ∑ j, v (i, j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
        exact sum_lip_le hKF hKs (fset n K) (fw n) (fw_le_one n) _
    _ = N * fourierLip K ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_sq_cover, ← Finset.mul_sum]; ring

end UniformLSI.Lib.SmoothTransfer
