module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Weights
public import RieszPoincare.Providers.SmoothCase.Middle.Population

@[expose] public section

set_option autoImplicit false

/-!
# Gradients of the cube bumps (`eq:middle#cube-population-bounds`, source L929–L944)

`|∇ψ_Q| ≤ C/R` for the cube bump of side `R = 2^{-i}` (`norm_fderiv_psiLift_le`), and
`∇ψ_Q(z) = 0` off the support (`fderiv_psiLift_eq_zero`).  Consequently the lifted occupation
number `n_Q` has the derivative `nDer` with per-label bounds `nBeta`, and
`∑_l |∇_l n_Q| ≤ C L_{X_N} N R^u / R` for `R ≥ r` (`sum_nBeta_le`, source L944).
-/

open Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MidTestCost

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
  RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.TorusIBP
  RieszPoincare.Providers.TorusKernel RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma exists_deriv_bumpProfile_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ t, |deriv bumpProfile t| ≤ D := by
  have hc : Continuous (deriv bumpProfile) :=
    (contDiff_bumpProfile (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv bumpProfile) := by
    have : HasCompactSupport bumpProfile := bumpBase.hasCompactSupport
    exact this.deriv
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩

/-- A fixed bound for `|φ'|`. -/
noncomputable def bumpD : ℝ := Classical.choose exists_deriv_bumpProfile_le

lemma bumpD_nonneg : 0 ≤ bumpD := (Classical.choose_spec exists_deriv_bumpProfile_le).1

lemma abs_deriv_bumpProfile_le (t : ℝ) : |deriv bumpProfile t| ≤ bumpD :=
  (Classical.choose_spec exists_deriv_bumpProfile_le).2 t

lemma deriv_bumpProfile_eq_zero {t : ℝ} (ht : bumpProfile t = 0) : deriv bumpProfile t = 0 := by
  have : IsLocalMin bumpProfile t :=
    Filter.Eventually.of_forall fun y => by rw [ht]; exact bumpProfile_nonneg y
  exact this.deriv_eq_zero

lemma differentiable_bumpProfile : Differentiable ℝ bumpProfile :=
  (contDiff_bumpProfile (n := 1)).differentiable (by norm_num)

/-- `t ↦ sin²(π(t-c))/ρ²`. -/
noncomputable def sinSq (c ρ t : ℝ) : ℝ := Real.sin (π * (t - c)) ^ 2 / ρ ^ 2

lemma hasDerivAt_sinSq (c ρ t : ℝ) :
    HasDerivAt (sinSq c ρ)
      (2 * π * Real.sin (π * (t - c)) * Real.cos (π * (t - c)) / ρ ^ 2) t := by
  have h1 : HasDerivAt (fun t => π * (t - c)) π t := by
    simpa using ((hasDerivAt_id t).sub_const c).const_mul π
  have h2 := (h1.sin.pow 2).div_const (ρ ^ 2)
  have h3 : HasDerivAt (fun t => Real.sin (π * (t - c)) ^ 2 / ρ ^ 2) _ t := h2
  exact h3.congr_deriv (by norm_num <;> ring)

/-- The one-variable factor `t ↦ φ(sin²(π(t-c))/ρ²)` has derivative bounded by `4π D/ρ`. -/
lemma abs_bump_sinSq_deriv_le (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    |deriv bumpProfile (sinSq c ρ t) *
        (2 * π * Real.sin (π * (t - c)) * Real.cos (π * (t - c)) / ρ ^ 2)| ≤
      bumpD * (4 * π / ρ) := by
  by_cases h0 : bumpProfile (sinSq c ρ t) = 0
  · rw [deriv_bumpProfile_eq_zero h0, zero_mul, abs_zero]
    have := bumpD_nonneg
    positivity
  · have hlt : sinSq c ρ t < 2 := by
      by_contra h
      push Not at h
      exact h0 (bumpProfile_eq_zero (by
        rw [abs_of_nonneg (by unfold sinSq; positivity)]; exact h))
    set θ := π * (t - c)
    have hsq : Real.sin θ ^ 2 < (2 * ρ) ^ 2 := by
      have : Real.sin θ ^ 2 < 2 * ρ ^ 2 := by
        unfold sinSq at hlt
        rwa [div_lt_iff₀ (by positivity)] at hlt
      nlinarith [sq_nonneg ρ]
    have hs : |Real.sin θ| ≤ 2 * ρ := (abs_lt_of_sq_lt_sq hsq (by positivity)).le
    have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hg : |2 * π * Real.sin θ * Real.cos θ / ρ ^ 2| ≤ 4 * π / ρ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 2), div_le_div_iff₀ (by positivity) hρ]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have h1 : 2 * π * |Real.sin θ| * |Real.cos θ| ≤ 2 * π * (2 * ρ) * 1 := by
        gcongr
      nlinarith [Real.pi_pos]
    rw [abs_mul]
    exact mul_le_mul (abs_deriv_bumpProfile_le _) hg (abs_nonneg _) bumpD_nonneg

/-- The lift of `ψ_Q`. -/
noncomputable def psiLift (d i : ℕ) (κ : Fin d → ℤ) (z : E d) : ℝ := psiQ d i κ (torusProj d z)

lemma psiLift_eq (i : ℕ) (κ : Fin d → ℤ) (z : E d) :
    psiLift d i κ z = ∏ k ∈ univ, (fun t => bumpProfile (sinSq (cellCenterReal i κ k)
      (Real.sin (π / 2 ^ (i + 1))) t)) (EuclideanSpace.proj (𝕜 := ℝ) k z) := by
  unfold psiLift sinSq
  exact psiQ_coe i κ (fun k => z k)

lemma norm_proj_le (k : Fin d) : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x k

/-- Lower bound `sin(π/2^{i+1}) ≥ 2^{-i}` (Jordan). -/
lemma inv_pow_le_sin_half_cell (i : ℕ) : ((2 : ℝ) ^ i)⁻¹ ≤ Real.sin (π / 2 ^ (i + 1)) := by
  have hx0 : 0 ≤ π / 2 ^ (i + 1) := by positivity
  have hx1 : π / 2 ^ (i + 1) ≤ π / 2 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have := Real.mul_le_sin hx0 hx1
  have e : 2 / π * (π / 2 ^ (i + 1)) = ((2 : ℝ) ^ i)⁻¹ := by
    rw [pow_succ]; field_simp
  linarith

theorem hasFDerivAt_psiLift (i : ℕ) (κ : Fin d → ℤ) (z : E d) :
    ∃ ψ' : (E d) →L[ℝ] ℝ, HasFDerivAt (psiLift d i κ) ψ' z ∧
      ‖ψ'‖ ≤ d * (bumpD * (4 * π)) * 2 ^ i := by
  classical
  set ρ := Real.sin (π / 2 ^ (i + 1)) with hρ
  have hρ0 : 0 < ρ := sin_half_cell_pos i
  set Φ : Fin d → ℝ → ℝ := fun k t => bumpProfile (sinSq (cellCenterReal i κ k) ρ t)
  set Φ' : Fin d → ℝ → ℝ := fun k t => deriv bumpProfile (sinSq (cellCenterReal i κ k) ρ t) *
    (2 * π * Real.sin (π * (t - cellCenterReal i κ k)) *
      Real.cos (π * (t - cellCenterReal i κ k)) / ρ ^ 2)
  have hΦ : ∀ k t, HasDerivAt (Φ k) (Φ' k t) t := fun k t =>
    (differentiable_bumpProfile _).hasDerivAt.comp t (hasDerivAt_sinSq _ ρ t)
  set g : Fin d → (E d) → ℝ := fun k => Φ k ∘ EuclideanSpace.proj (𝕜 := ℝ) k
  have hg : ∀ k ∈ (univ : Finset (Fin d)),
      HasFDerivAt (g k) (Φ' k (z k) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k)) z :=
    fun k _ => (hΦ k (z k)).comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).hasFDerivAt
  have hprod := HasFDerivAt.finsetProd hg
  have hfun : psiLift d i κ = fun x => ∏ k ∈ univ, g k x := by
    funext x; rw [psiLift_eq]; rfl
  refine ⟨_, hfun ▸ hprod, ?_⟩
  have hρi : 1 / ρ ≤ 2 ^ i := by
    rw [div_le_iff₀ hρ0]
    have := inv_pow_le_sin_half_cell i
    rw [← hρ] at this
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    calc (1 : ℝ) = 2 ^ i * (2 ^ i)⁻¹ := (mul_inv_cancel₀ h2.ne').symm
      _ ≤ 2 ^ i * ρ := by gcongr
  have hterm : ∀ k ∈ (univ : Finset (Fin d)),
      ‖(∏ j ∈ univ.erase k, g j z) • (Φ' k (z k) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k))‖
        ≤ bumpD * (4 * π) * 2 ^ i := by
    intro k _
    have hD := bumpD_nonneg
    rw [norm_smul, norm_smul]
    have hp0 : 0 ≤ ∏ j ∈ univ.erase k, g j z :=
      prod_nonneg fun j _ => bumpProfile_nonneg _
    have hp1 : ∏ j ∈ univ.erase k, g j z ≤ 1 :=
      prod_le_one₀ (fun j _ => bumpProfile_nonneg _) fun j _ => bumpProfile_le_one _
    have h1 : ‖∏ j ∈ univ.erase k, g j z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hp0]; exact hp1
    have h2 : ‖Φ' k (z k)‖ ≤ bumpD * (4 * π / ρ) := abs_bump_sinSq_deriv_le _ hρ0 _
    have h3 := norm_proj_le (d := d) k
    have hB : bumpD * (4 * π / ρ) ≤ bumpD * (4 * π) * 2 ^ i := by
      rw [show bumpD * (4 * π / ρ) = bumpD * (4 * π) * (1 / ρ) by ring]
      exact mul_le_mul_of_nonneg_left hρi (mul_nonneg bumpD_nonneg (by positivity))
    calc ‖∏ j ∈ univ.erase k, g j z‖ * (‖Φ' k (z k)‖ * ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k‖)
        ≤ 1 * (bumpD * (4 * π / ρ) * 1) := by gcongr
      _ ≤ _ := by rw [one_mul, mul_one]; exact hB
  calc _ ≤ ∑ k ∈ (univ : Finset (Fin d)), ‖(∏ j ∈ univ.erase k, g j z) •
        (Φ' k (z k) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ (univ : Finset (Fin d)), bumpD * (4 * π) * 2 ^ i := sum_le_sum hterm
    _ = _ := by simp; ring

lemma differentiable_psiLift (i : ℕ) (κ : Fin d → ℤ) : Differentiable ℝ (psiLift d i κ) :=
  fun z => (hasFDerivAt_psiLift i κ z).choose_spec.1.differentiableAt

lemma norm_fderiv_psiLift_le (i : ℕ) (κ : Fin d → ℤ) (z : E d) :
    ‖fderiv ℝ (psiLift d i κ) z‖ ≤ d * (bumpD * (4 * π)) * 2 ^ i := by
  obtain ⟨ψ', h1, h2⟩ := hasFDerivAt_psiLift i κ z
  rw [h1.fderiv]; exact h2

lemma fderiv_psiLift_eq_zero {i : ℕ} {κ : Fin d → ℤ} {z : E d} (h : psiLift d i κ z = 0) :
    fderiv ℝ (psiLift d i κ) z = 0 := by
  have : IsLocalMin (psiLift d i κ) z :=
    Filter.Eventually.of_forall fun y => by rw [h]; exact psiQ_nonneg _ _ _
  exact this.fderiv_eq_zero

/-! ### The lifted occupation number -/

variable {N : ℕ}

lemma nQ_lift (i : ℕ) (κ : Fin d → ℤ) (y : LiftSpace d N) :
    nQ d i κ (ConfigurationLift d N y) = ∑ l, psiLift d i κ (labelProj d N l y) := rfl

/-- The derivative of the lifted `n_Q`. -/
noncomputable def nDer (i : ℕ) (κ : Fin d → ℤ) (y : LiftSpace d N) : LiftSpace d N →L[ℝ] ℝ :=
  ∑ l, (fderiv ℝ (psiLift d i κ) (labelProj d N l y)).comp (labelProj d N l)

/-- `|∇_l n_Q|` majorant. -/
noncomputable def nBeta (i : ℕ) (κ : Fin d → ℤ) (y : LiftSpace d N) (l : Fin N) : ℝ :=
  ‖fderiv ℝ (psiLift d i κ) (labelProj d N l y)‖

lemma hasFDerivAt_nQ (i : ℕ) (κ : Fin d → ℤ) (y : LiftSpace d N) :
    HasFDerivAt (fun y => nQ d i κ (ConfigurationLift d N y)) (nDer i κ y) y := by
  have : (fun y => nQ d i κ (ConfigurationLift d N y)) =
      fun y => ∑ l, psiLift d i κ (labelProj d N l y) := funext fun y => nQ_lift i κ y
  rw [this]
  exact HasFDerivAt.fun_sum fun l _ =>
    (differentiable_psiLift i κ _).hasFDerivAt.comp y (labelProj d N l).hasFDerivAt

lemma nDer_bound (i : ℕ) (κ : Fin d → ℤ) (y W : LiftSpace d N) :
    |nDer i κ y W| ≤ ∑ l, nBeta i κ y l * ‖labelProj d N l W‖ := by
  unfold nDer nBeta
  rw [_root_.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

lemma nBeta_nonneg (i : ℕ) (κ : Fin d → ℤ) (y : LiftSpace d N) (l : Fin N) :
    0 ≤ nBeta i κ y l := norm_nonneg _

/-- **`∑_l |∇_l n_Q| ≤ C L_{X_N} N R^u / R`** for `R = 2^{-i} ≥ r = 2^{-j}`. -/
theorem sum_nBeta_le {u : ℝ} (hu : 0 ≤ u) {i j : ℕ} (hij : i ≤ j) (κ : Fin d → ℤ)
    (y : LiftSpace d N) :
    ∑ l, nBeta i κ y l ≤
      (d * (bumpD * (4 * π)) * 9 ^ d * 2 ^ u * 2 ^ u) * Lx d u j (ConfigurationLift d N y) *
        2 ^ i * mr N u i := by
  classical
  set X := ConfigurationLift d N y
  set Cψ := d * (bumpD * (4 * π)) with hCψ
  have hCψ0 : 0 ≤ Cψ := by have := bumpD_nonneg; positivity
  set v : ℝ := 2 / 2 ^ i
  have hv : ((2 : ℝ) ^ j)⁻¹ ≤ v := by
    have h1 : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ i)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
    have h2 : ((2 : ℝ) ^ i)⁻¹ ≤ v := by
      simp only [v]; rw [div_eq_mul_inv]; linarith [(by positivity : (0 : ℝ) < ((2 : ℝ) ^ i)⁻¹)]
    exact h1.trans h2
  have hterm : ∀ l, nBeta i κ y l ≤
      Cψ * 2 ^ i * (if ‖X l - cellCenter d i κ‖ < v then 1 else 0) := by
    intro l
    by_cases hl : ‖X l - cellCenter d i κ‖ < v
    · rw [if_pos hl, mul_one]; exact norm_fderiv_psiLift_le i κ _
    · rw [if_neg hl, mul_zero]
      have h0 : psiLift d i κ (labelProj d N l y) = 0 := by
        by_contra h
        exact hl (norm_sub_lt_of_psiQ_ne_zero h)
      unfold nBeta
      rw [fderiv_psiLift_eq_zero h0, norm_zero]
  have hcard := card_ball_le_Lx hu X (cellCenter d i κ) hv
  have hvu : v ^ u = 2 ^ u * (((2 : ℝ) ^ i)⁻¹) ^ u := by
    simp only [v]; rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity)]
  calc ∑ l, nBeta i κ y l ≤ ∑ l, Cψ * 2 ^ i * (if ‖X l - cellCenter d i κ‖ < v then 1 else 0) :=
        sum_le_sum fun l _ => hterm l
    _ = Cψ * 2 ^ i * ((univ.filter fun l => ‖X l - cellCenter d i κ‖ < v).card : ℝ) := by
        rw [← mul_sum, sum_boole]
    _ ≤ Cψ * 2 ^ i * (9 ^ d * 2 ^ u * Lx d u j X * N * v ^ u) := by gcongr
    _ = _ := by rw [hvu]; unfold mr; ring

end RieszPoincare.Providers.SmoothCase.MidTestCost
