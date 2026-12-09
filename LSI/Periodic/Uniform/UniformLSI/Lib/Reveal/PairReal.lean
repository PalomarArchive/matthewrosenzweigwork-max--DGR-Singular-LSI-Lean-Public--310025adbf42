module

public import Mathlib

/-!
# Real-variable inequality for the common pair lemma

`klFun_pair_ineq`: for `x y ≥ 0`, `(x-1)(y-1) + klFun x + klFun y ≥ 0`
(source eq. `eq:common-entropy-product`, with `ψ = klFun`).  Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open Set InformationTheory
open Real

namespace UniformLSI.Lib.Reveal

/-- The one-variable gap `k x = x log x - 2x + 3 - e^{1-x}`. -/
noncomputable def gapK (x : ℝ) : ℝ := x * log x - 2 * x + 3 - exp (1 - x)

lemma gapK_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gapK x := by
  rcases hx.eq_or_lt with rfl | hx
  · have := Real.exp_one_lt_d9
    simp only [gapK, log_zero, mul_zero, sub_zero]
    norm_num at this ⊢
    linarith
  · -- convexity on `(0, ∞)` and a critical point at `1`
    have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) gapK := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => log x - 1 + exp (1 - x))
        (f'' := fun x => x⁻¹ - exp (1 - x)) (convex_Ioi 0) ?_ ?_ ?_ ?_
      · have : ContinuousOn gapK (Ioi 0) := by
          unfold gapK
          refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_const) ?_
          · exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)
          · fun_prop
          · fun_prop
        exact this
      · intro x hx
        rw [interior_Ioi] at hx ⊢
        have hx' : x ≠ 0 := ne_of_gt hx
        have h1 := (Real.hasDerivAt_mul_log hx')
        have h2 : HasDerivAt (fun x : ℝ => exp (1 - x)) (-exp (1 - x)) x := by
          have := ((hasDerivAt_id x).const_sub 1).exp
          simpa using this
        have h3 := ((h1.sub ((hasDerivAt_id x).const_mul 2)).add_const 3).sub h2
        convert! h3.hasDerivWithinAt using 1
        ring
      · intro x hx
        rw [interior_Ioi] at hx ⊢
        have hx' : x ≠ 0 := ne_of_gt hx
        have h1 := Real.hasDerivAt_log hx'
        have h2 : HasDerivAt (fun x : ℝ => exp (1 - x)) (-exp (1 - x)) x := by
          have := ((hasDerivAt_id x).const_sub 1).exp
          simpa using this
        have h3 := ((h1.sub_const 1).add h2)
        convert! h3.hasDerivWithinAt using 1
      · intro x hx
        rw [interior_Ioi] at hx
        have h := Real.add_one_le_exp (x - 1)
        have h2 : exp (1 - x) * exp (x - 1) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos : 0 < exp (1 - x) := Real.exp_pos _
        have : exp (1 - x) ≤ x⁻¹ := by
          rw [← one_div, le_div_iff₀ hx]
          nlinarith
        linarith
    have hmin : IsMinOn gapK (Ioi (0 : ℝ)) 1 := by
      refine hconv.isMinOn_of_rightDeriv_eq_zero (by simp) ?_
      have h1 := (Real.hasDerivAt_mul_log (one_ne_zero))
      have h2 : HasDerivAt (fun x : ℝ => exp (1 - x)) (-exp (1 - 1)) 1 := by
        have := ((hasDerivAt_id (1:ℝ)).const_sub 1).exp
        simpa using this
      have h3 := ((h1.sub ((hasDerivAt_id (1:ℝ)).const_mul 2)).add_const 3).sub h2
      have : HasDerivAt gapK 0 1 := by
        convert! h3 using 1
        norm_num
      exact this.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)
    have h1 : gapK 1 = 0 := by simp [gapK]; norm_num
    have h2 : gapK 1 ≤ gapK x := hmin hx
    linarith

/-- Fenchel-Young for `y log y`: `y log y ≥ y t - e^{t-1}`. -/
lemma mul_log_ge (y t : ℝ) (hy : 0 ≤ y) : y * t - exp (t - 1) ≤ y * log y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp only [zero_mul, log_zero, mul_zero, zero_sub, neg_nonpos]
    exact (Real.exp_pos _).le
  · have h := Real.add_one_le_exp (t - 1 - log y)
    rw [Real.exp_sub, Real.exp_log hy] at h
    rw [le_div_iff₀ hy] at h
    nlinarith

lemma klFun_pair_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x - 1) * (y - 1) + klFun x + klFun y := by
  have h1 := mul_log_ge y (2 - x) hy
  have h2 := gapK_nonneg hx
  unfold gapK at h2
  unfold klFun
  have : exp (2 - x - 1) = exp (1 - x) := by ring_nf
  rw [this] at h1
  nlinarith

end UniformLSI.Lib.Reveal
