module

public import RieszPoincare.Providers.Ann.IBP

@[expose] public section

/-!
# Characters on the lift and the annular test functions (tool for `lem:ann#fourier-coefficient`)

`e_m(y) = exp(2πi m·y) = mFourier m (torusProj y)`, and the test function
`φ_{k,ℓ} = 2e_{-ℓ} - e_{k-ℓ} - e_{-k-ℓ} = 2(1 - cos 2πk·y) e_{-ℓ}`, which vanishes to second
order on the lattice; its first two derivatives.
-/

open MeasureTheory Set Filter Real Topology
open scoped ContDiff

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `L_m v = 2πi ⟨m, v⟩`. -/
noncomputable def freqCLM (m : Fin d → ℤ) : (E d) →L[ℝ] ℂ :=
  (2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (freqVec m)))

lemma freqCLM_apply (m : Fin d → ℤ) (v : E d) :
    freqCLM m v = 2 * π * Complex.I * (inner ℝ (freqVec m) v : ℂ) := by
  simp [freqCLM]

lemma freqVec_add (m m' : Fin d → ℤ) : freqVec (m + m') = freqVec m + freqVec m' := by
  ext j; simp [freqVec]

lemma freqVec_neg (m : Fin d → ℤ) : freqVec (-m) = -freqVec m := by
  ext j; simp [freqVec]

lemma freqVec_sub (m m' : Fin d → ℤ) : freqVec (m - m') = freqVec m - freqVec m' := by
  ext j; simp [freqVec]

/-- The character `e_m(y) = exp(2πi m·y)` on the lift. -/
noncomputable def ex (m : Fin d → ℤ) (y : E d) : ℂ := Complex.exp (freqCLM m y)

lemma hasFDerivAt_ex (m : Fin d → ℤ) (y : E d) : HasFDerivAt (ex m) (ex m y • freqCLM m) y :=
  HasFDerivAt.cexp (freqCLM m).hasFDerivAt

lemma contDiff_ex (m : Fin d → ℤ) : ContDiff ℝ ∞ (ex (d := d) m) :=
  Complex.contDiff_exp.comp (freqCLM m).contDiff

lemma ex_eq_mFourier (m : Fin d → ℤ) (y : E d) :
    ex m y = UnitAddTorus.mFourier m (torusProj d y) := by
  simp only [ex, UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply,
    div_one, freqCLM_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [freqVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma ex_latInv (m : Fin d → ℤ) : LatInv (ex (d := d) m) := fun y p hp => by
  rw [ex_eq_mFourier, ex_eq_mFourier, torusProj_add, hp, add_zero]

lemma norm_ex (m : Fin d → ℤ) (y : E d) : ‖ex m y‖ = 1 := by
  rw [ex_eq_mFourier, norm_mFourier_apply]

lemma ex_add (m m' : Fin d → ℤ) (y : E d) : ex (m + m') y = ex m y * ex m' y := by
  rw [ex_eq_mFourier, ex_eq_mFourier, ex_eq_mFourier, UnitAddTorus.mFourier_add]

lemma ex_zero_point (m : Fin d → ℤ) : ex m (0 : E d) = 1 := by
  simp [ex]

lemma ex_add_ex_neg (k : Fin d → ℤ) (y : E d) :
    ex k y + ex (-k) y = ((2 * Real.cos (2 * π * inner ℝ (freqVec k) y) : ℝ) : ℂ) := by
  simp only [ex, freqCLM_apply, freqVec_neg, inner_neg_left]
  push_cast
  rw [Complex.two_cos]
  congr 1 <;> congr 1 <;> ring

/-- The annular test function `φ_{k,ℓ} = 2e_{-ℓ} - e_{k-ℓ} - e_{-k-ℓ}`. -/
noncomputable def phiK (k ℓ : Fin d → ℤ) (y : E d) : ℂ :=
  2 * ex (-ℓ) y - ex (k - ℓ) y - ex (-k - ℓ) y

lemma phiK_eq (k ℓ : Fin d → ℤ) (y : E d) :
    phiK k ℓ y = ((2 * (1 - Real.cos (2 * π * inner ℝ (freqVec k) y)) : ℝ) : ℂ) * ex (-ℓ) y := by
  have h1 : ex (k - ℓ) y = ex k y * ex (-ℓ) y := by rw [sub_eq_add_neg, ex_add]
  have h2 : ex (-k - ℓ) y = ex (-k) y * ex (-ℓ) y := by rw [sub_eq_add_neg, ex_add]
  have h3 := ex_add_ex_neg k y
  simp only [phiK, h1, h2]
  have : ((2 * (1 - Real.cos (2 * π * inner ℝ (freqVec k) y)) : ℝ) : ℂ) =
      2 - (ex k y + ex (-k) y) := by rw [h3]; push_cast; ring
  rw [this]; ring

lemma contDiff_phiK (k ℓ : Fin d → ℤ) : ContDiff ℝ ∞ (phiK (d := d) k ℓ) :=
  (((contDiff_const.mul (contDiff_ex _)).sub (contDiff_ex _)).sub (contDiff_ex _))

lemma phiK_latInv (k ℓ : Fin d → ℤ) : LatInv (phiK (d := d) k ℓ) := fun y p hp => by
  simp only [phiK, ex_latInv _ y p hp]

lemma hasFDerivAt_phiK (k ℓ : Fin d → ℤ) (y : E d) :
    HasFDerivAt (phiK k ℓ) ((2 : ℂ) • (ex (-ℓ) y • freqCLM (-ℓ)) -
      ex (k - ℓ) y • freqCLM (k - ℓ) - ex (-k - ℓ) y • freqCLM (-k - ℓ)) y := by
  have h := ((HasFDerivAt.const_mul (hasFDerivAt_ex (-ℓ) y) (2 : ℂ)).sub
    (hasFDerivAt_ex (k - ℓ) y)).sub (hasFDerivAt_ex (-k - ℓ) y)
  exact h

lemma fderiv_phiK_apply (k ℓ : Fin d → ℤ) (y v : E d) :
    fderiv ℝ (phiK k ℓ) y v = 2 * (freqCLM (-ℓ) v * ex (-ℓ) y) -
      freqCLM (k - ℓ) v * ex (k - ℓ) y - freqCLM (-k - ℓ) v * ex (-k - ℓ) y := by
  rw [(hasFDerivAt_phiK k ℓ y).fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Second derivative of `φ_{k,ℓ}`: `∂_w ∂_v φ = ∑ c L_m v L_m w e_m`. -/
lemma fderiv_dphiK_apply (k ℓ : Fin d → ℤ) (v y w : E d) :
    fderiv ℝ (fun y => fderiv ℝ (phiK k ℓ) y v) y w =
      2 * (freqCLM (-ℓ) v * freqCLM (-ℓ) w * ex (-ℓ) y) -
        freqCLM (k - ℓ) v * freqCLM (k - ℓ) w * ex (k - ℓ) y -
        freqCLM (-k - ℓ) v * freqCLM (-k - ℓ) w * ex (-k - ℓ) y := by
  have he : (fun y => fderiv ℝ (phiK k ℓ) y v) = fun y =>
      2 * (freqCLM (-ℓ) v * ex (-ℓ) y) - freqCLM (k - ℓ) v * ex (k - ℓ) y -
        freqCLM (-k - ℓ) v * ex (-k - ℓ) y := by
    funext y; exact fderiv_phiK_apply k ℓ y v
  rw [he]
  have h := ((HasFDerivAt.const_mul (HasFDerivAt.const_mul (hasFDerivAt_ex (-ℓ) y)
    (freqCLM (-ℓ) v)) (2 : ℂ)).sub (HasFDerivAt.const_mul (hasFDerivAt_ex (k - ℓ) y)
      (freqCLM (k - ℓ) v))).sub (HasFDerivAt.const_mul (hasFDerivAt_ex (-k - ℓ) y)
      (freqCLM (-k - ℓ) v))
  have h' : HasFDerivAt (fun y => 2 * (freqCLM (-ℓ) v * ex (-ℓ) y) -
      freqCLM (k - ℓ) v * ex (k - ℓ) y - freqCLM (-k - ℓ) v * ex (-k - ℓ) y) _ y := h
  rw [h'.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma fderiv_phiK_zero (k ℓ : Fin d → ℤ) : fderiv ℝ (phiK k ℓ) (0 : E d) = 0 := by
  ext v
  rw [fderiv_phiK_apply]
  simp only [ex_zero_point, mul_one, freqCLM_apply, freqVec_neg, freqVec_sub, inner_neg_left,
    inner_sub_left, ContinuousLinearMap.zero_apply]
  push_cast
  ring

/-- `|φ_{k,ℓ}(y)| ≤ 4π²|k|²|y|²`. -/
lemma norm_phiK_le (k ℓ : Fin d → ℤ) (y : E d) :
    ‖phiK k ℓ y‖ ≤ 4 * π ^ 2 * ‖freqVec k‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [phiK_eq, norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs]
  set θ := 2 * π * inner ℝ (freqVec k) y
  have h1 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have h0 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : |inner ℝ (freqVec k) y| ≤ ‖freqVec k‖ * ‖y‖ := abs_real_inner_le_norm _ _
  have h3 : inner ℝ (freqVec k) y ^ 2 ≤ (‖freqVec k‖ * ‖y‖) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2; rwa [sq_abs] at this
  rw [abs_of_nonneg (by positivity)]
  have : θ ^ 2 = 4 * π ^ 2 * inner ℝ (freqVec k) y ^ 2 := by simp only [θ]; ring
  nlinarith [Real.pi_pos]

/-- `|∂_v φ_{k,ℓ}(y)| ≤ M|y|‖v‖` (mean value theorem; `Dφ(0) = 0`, `D²φ` bounded). -/
lemma exists_fderiv_phiK_bound (k ℓ : Fin d → ℤ) :
    ∃ M, 0 ≤ M ∧ ∀ y v : E d, ‖fderiv ℝ (phiK k ℓ) y v‖ ≤ M * ‖y‖ * ‖v‖ := by
  have hC : ContDiff ℝ ∞ (phiK (d := d) k ℓ) := contDiff_phiK k ℓ
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ (phiK (d := d) k ℓ))) :=
    ((contDiff_infty.mp hC 2).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (phiK_latInv (d := d) k ℓ).fderiv.fderiv.exists_bound hD2
  refine ⟨max M 0, le_max_right _ _, fun y v => ?_⟩
  have hdiff : ∀ z ∈ (univ : Set (E d)), DifferentiableAt ℝ (fderiv ℝ (phiK k ℓ)) z := fun z _ =>
    ((contDiff_infty.mp hC 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z _ => (hM z).trans (le_max_left M 0)) convex_univ (mem_univ (0 : E d)) (mem_univ y)
  rw [fderiv_phiK_zero, sub_zero, sub_zero] at hmv
  calc ‖fderiv ℝ (phiK k ℓ) y v‖ ≤ ‖fderiv ℝ (phiK k ℓ) y‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ max M 0 * ‖y‖ * ‖v‖ := by gcongr

end RieszPoincare.Providers.Ann
