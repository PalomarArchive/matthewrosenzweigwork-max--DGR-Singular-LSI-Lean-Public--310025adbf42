module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Profile
public import RieszPoincare.Providers.TorusPair.RegBounds

@[expose] public section

set_option autoImplicit false

/-!
# Calculus of one localized shear (source §2.5, L1033–L1053)

For one member `v = |k|^{-(d+ξ)/2} h(x) φ(2πk·x) P_k e_a` (`φ = cos` or `sin`) of the localized
family `locField` we compute, on the periodic lift `ṽ = φ̃ w`, `w = P_k e_a ⊥ k`:

* `div v = |k|^{-(d+ξ)/2} φ(2πk·x) ∇h·w` (`psiL`; the `|k|`-term drops since `w ⊥ k`);
* `(v·∇)v = φ̃ (∇φ̃·w) w`, `v·∇ div v = |k|^{-(d+ξ)/2} φ φ̃ D²h(w,w)` (L1047–L1053);

and the resulting per-member bounds by `w_k = |k|^{-d-ξ}` times constants depending only on
`d, j, c` (the `|k|`-free bounds behind `eq:cov`, used for the frequency limit L1070–L1078).
-/

open MeasureTheory Real Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MidFreq

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### The trigonometric factor -/

/-- `cos` (`true`) or `sin` (`false`). -/
noncomputable def trigF (b : Bool) : ℝ → ℝ := if b then Real.cos else Real.sin

/-- Its derivative. -/
noncomputable def trigF' (b : Bool) : ℝ → ℝ := if b then fun t => -Real.sin t else Real.cos

lemma hasDerivAt_trigF (b : Bool) (t : ℝ) : HasDerivAt (trigF b) (trigF' b t) t := by
  cases b
  · simpa [trigF, trigF'] using Real.hasDerivAt_sin t
  · simpa [trigF, trigF'] using Real.hasDerivAt_cos t

lemma abs_trigF_le (b : Bool) (t : ℝ) : |trigF b t| ≤ 1 := by
  cases b
  · simpa [trigF] using Real.abs_sin_le_one t
  · simpa [trigF] using Real.abs_cos_le_one t

lemma trigF_periodic (b : Bool) (t : ℝ) (m : ℤ) : trigF b (t - m * (2 * π)) = trigF b t := by
  cases b
  · simp [trigF, Real.sin_sub_int_mul_two_pi]
  · simp [trigF, Real.cos_sub_int_mul_two_pi]

/-! ### The lift of one member -/

/-- The lifted profile `h̃ = h ∘ π`. -/
noncomputable def HL (d j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : ℝ := profH d j c (torusProj d z)

/-- `|k|^{-(d+ξ)/2}`. -/
noncomputable def lamK (d : ℕ) (ξ : ℝ) (k : Fin d → ℤ) : ℝ := ‖freqVec k‖ ^ (-((d : ℝ) + ξ) / 2)

/-- The constant direction `w = P_k e_a`. -/
noncomputable def wv {R : ℝ} (v : LocIdx d R) : E d :=
  projPerp (freqVec v.1.1) (EuclideanSpace.single v.2.1 1)

/-- The scalar amplitude `φ̃(z) = h̃(z) |k|^{-(d+ξ)/2} φ(2πk·z)`. -/
noncomputable def phiL (d j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (z : E d) : ℝ :=
  HL d j c z * lamK d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)

/-- The lifted divergence `ψ(z) = |k|^{-(d+ξ)/2} φ(2πk·z) ∇h̃(z)·w`. -/
noncomputable def psiL (d j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (z : E d) : ℝ :=
  lamK d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) * fderiv ℝ (HL d j c) z (wv v)

lemma contDiff_HL (j : ℕ) (c : UnitAddTorus (Fin d)) : ContDiff ℝ ∞ (HL d j c) :=
  contDiff_profH_lift j c

lemma HL_nonneg (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : 0 ≤ HL d j c z := by
  unfold HL profH
  exact Real.rpow_nonneg (by positivity) _

lemma HL_le_one (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : HL d j c z ≤ 1 := by
  unfold HL profH
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
  · have : 0 ≤ ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * ‖torusProj d z a - c a‖) ^ 2 := by
      positivity
    linarith
  · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

lemma lamK_nonneg (ξ : ℝ) (k : Fin d → ℤ) : 0 ≤ lamK d ξ k := Real.rpow_nonneg (norm_nonneg _) _

lemma lamK_sq (ξ : ℝ) (k : Fin d → ℤ) : lamK d ξ k ^ 2 = rieszWeight d ξ k := by
  unfold lamK rieszWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

lemma freqVec_ne_zero {R : ℝ} (hR : 1 ≤ R) (v : LocIdx d R) : freqVec v.1.1 ≠ 0 := by
  intro h
  have := v.1.2
  rw [h, norm_zero] at this
  linarith

lemma inner_freqVec_wv {R : ℝ} (hR : 1 ≤ R) (v : LocIdx d R) : ⟪freqVec v.1.1, wv v⟫ = 0 := by
  have hk : ‖freqVec v.1.1‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.mpr (freqVec_ne_zero hR v); positivity
  unfold wv
  rw [projPerp_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    mul_comm ((‖freqVec v.1.1‖ ^ 2)⁻¹) _, mul_assoc, inv_mul_cancel₀ hk, mul_one, sub_self]

lemma norm_wv_le {R : ℝ} (v : LocIdx d R) : ‖wv v‖ ≤ 1 := by
  unfold wv
  refine ((projPerp (freqVec v.1.1)).le_opNorm _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]
  exact norm_projPerp_le _

lemma abs_phiL_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (z : E d) : |phiL d j c ξ v z| ≤ lamK d ξ v.1.1 := by
  unfold phiL
  rw [abs_mul, abs_mul, abs_of_nonneg (HL_nonneg j c z), abs_of_nonneg (lamK_nonneg ξ _)]
  have h1 := HL_le_one j c z
  have h2 := abs_trigF_le v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)
  have h3 := lamK_nonneg ξ v.1.1
  have h4 := HL_nonneg j c z
  calc HL d j c z * lamK d ξ v.1.1 * |trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)|
      ≤ 1 * lamK d ξ v.1.1 * 1 := by gcongr
    _ = _ := by ring

/-- **Lift of a localized member**: `v(π z) = φ̃(z) w`. -/
theorem locField_lift (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (z : E d) : locField d j c ξ R v (torusProj d z) = phiL d j c ξ v z • wv v := by
  have h := periodic_profile (trigF_periodic v.2.2) v.1.1 z
  simp only [trigF] at h
  simp only [locField, phiL, HL, trigF, wv, lamK, h]

lemma contDiff_phiL (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R) :
    ContDiff ℝ ∞ (phiL d j c ξ v) := by
  have hT : ContDiff ℝ ∞ (trigF v.2.2) := by
    cases v.2.2
    · simpa [trigF] using Real.contDiff_sin
    · simpa [trigF] using Real.contDiff_cos
  unfold phiL
  exact ((contDiff_HL j c).mul contDiff_const).mul
    (hT.comp (contDiff_const.mul ((innerSL ℝ (freqVec v.1.1)).contDiff)))

lemma contDiff_locField_lift (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ}
    (v : LocIdx d R) : ContDiff ℝ ∞ (fun z => locField d j c ξ R v (torusProj d z)) := by
  have e : (fun z => locField d j c ξ R v (torusProj d z)) = fun z => phiL d j c ξ v z • wv v :=
    funext (locField_lift j c ξ v)
  rw [e]
  exact (contDiff_phiL j c ξ v).smul contDiff_const

/-! ### Derivatives -/

lemma hasFDerivAt_trig (b : Bool) (k z : E d) :
    HasFDerivAt (fun z => trigF b (2 * π * ⟪k, z⟫))
      (trigF' b (2 * π * ⟪k, z⟫) • ((2 * π) • innerSL ℝ k)) z := by
  have h1 : HasFDerivAt (fun z => 2 * π * ⟪k, z⟫) ((2 * π) • innerSL ℝ k) z :=
    (innerSL ℝ k).hasFDerivAt.const_mul (2 * π)
  exact (hasDerivAt_trigF b _).comp_hasFDerivAt z h1

lemma fderiv_phiL_apply (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (z u : E d) :
    fderiv ℝ (phiL d j c ξ v) z u = lamK d ξ v.1.1 *
      (fderiv ℝ (HL d j c) z u * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) +
        HL d j c z * (trigF' v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) *
          (2 * π * ⟪freqVec v.1.1, u⟫))) := by
  have hH : HasFDerivAt (HL d j c) (fderiv ℝ (HL d j c) z) z :=
    ((contDiff_HL j c).differentiable (by simp) z).hasFDerivAt
  have h := (hH.mul_const (lamK d ξ v.1.1)).mul (hasFDerivAt_trig v.2.2 (freqVec v.1.1) z)
  have e : phiL d j c ξ v = fun z => HL d j c z * lamK d ξ v.1.1 *
      trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) := rfl
  rw [(show HasFDerivAt (phiL d j c ξ v) _ z from h).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.mul_apply', innerSL_apply_apply]
  ring

/-- `∇φ̃ · w = ψ` (the `|k|`-term vanishes since `w ⊥ k`). -/
lemma fderiv_phiL_wv (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (v : LocIdx d R) (z : E d) :
    fderiv ℝ (phiL d j c ξ v) z (wv v) = psiL d j c ξ v z := by
  rw [fderiv_phiL_apply, inner_freqVec_wv hR, psiL]
  ring

lemma fderiv_psiL_apply (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (z u : E d) :
    fderiv ℝ (psiL d j c ξ v) z u = lamK d ξ v.1.1 *
      (trigF' v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) * (2 * π * ⟪freqVec v.1.1, u⟫) *
          fderiv ℝ (HL d j c) z (wv v) +
        trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) *
          fderiv ℝ (fderiv ℝ (HL d j c)) z u (wv v)) := by
  have hD : HasFDerivAt (fderiv ℝ (HL d j c)) (fderiv ℝ (fderiv ℝ (HL d j c)) z) z :=
    (((contDiff_HL j c).fderiv_right (m := 1) (by norm_cast)).differentiable
      (by simp) z).hasFDerivAt
  have hDw := hD.clm_apply (hasFDerivAt_const (wv v) z)
  have h := ((hasFDerivAt_trig v.2.2 (freqVec v.1.1) z).const_mul (lamK d ξ v.1.1)).mul hDw
  have e : psiL d j c ξ v = fun z => lamK d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) *
      fderiv ℝ (HL d j c) z (wv v) := rfl
  rw [(show HasFDerivAt (psiL d j c ξ v) _ z from h).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply,
    map_zero, innerSL_apply_apply, add_zero]
  ring

/-- `v·∇ div v`: `Dψ(z)(φ̃(z) w) = |k|^{-(d+ξ)/2} φ φ̃ D²h̃(w,w)`. -/
lemma fderiv_psiL_self (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (v : LocIdx d R) (z : E d) :
    fderiv ℝ (psiL d j c ξ v) z (phiL d j c ξ v z • wv v) = lamK d ξ v.1.1 *
      trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫) *
        (phiL d j c ξ v z * fderiv ℝ (fderiv ℝ (HL d j c)) z (wv v) (wv v)) := by
  rw [fderiv_psiL_apply, inner_smul_right, inner_freqVec_wv hR, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- `(v·∇)v`: `Dṽ(z)(ṽ(z)) = φ̃(z) ψ(z) w`. -/
lemma fderiv_vL_self (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (v : LocIdx d R) (z : E d) :
    fderiv ℝ (fun z => locField d j c ξ R v (torusProj d z)) z
        (locField d j c ξ R v (torusProj d z)) =
      (phiL d j c ξ v z * psiL d j c ξ v z) • wv v := by
  have e : (fun z => locField d j c ξ R v (torusProj d z)) = fun z => phiL d j c ξ v z • wv v :=
    funext (locField_lift j c ξ v)
  have hφ : HasFDerivAt (phiL d j c ξ v) (fderiv ℝ (phiL d j c ξ v) z) z :=
    ((contDiff_phiL j c ξ v).differentiable (by simp) z).hasFDerivAt
  rw [locField_lift j c ξ v z, e, (hφ.smul_const (wv v)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [map_smul, smul_eq_mul, fderiv_phiL_wv j c ξ hR v z]

/-! ### Divergence on the lift -/

/-- For any torus field, `div v (π z)` is computed at `z` itself (periodicity of the lift). -/
lemma torusDiv_torusProj (v : UnitAddTorus (Fin d) → E d) (z : E d) :
    torusDiv v (torusProj d z) =
      ∑ j, fderiv ℝ (fun z => v (torusProj d z) j) z (EuclideanSpace.single j 1) := by
  obtain ⟨n, hn⟩ := exists_int_sub_torusRep (d := d) z
  set p : E d := WithLp.toLp 2 (fun j => ((-n j : ℤ) : ℝ))
  have hrep : torusRep d (torusProj d z) = z + p := by
    ext j; simp only [PiLp.add_apply, p, PiLp.toLp_apply]; push_cast; linarith [hn j]
  unfold torusDiv
  rw [hrep]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_periodic]
  intro z'
  simp only [p]
  rw [lift_periodic (fun x => v x j)]

/-- `div v = ψ` on the lift. -/
lemma sum_fderiv_vL (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (v : LocIdx d R) (z : E d) :
    ∑ a, fderiv ℝ (fun z => locField d j c ξ R v (torusProj d z) a) z
      (EuclideanSpace.single a 1) = psiL d j c ξ v z := by
  have hφ : HasFDerivAt (phiL d j c ξ v) (fderiv ℝ (phiL d j c ξ v) z) z :=
    ((contDiff_phiL j c ξ v).differentiable (by simp) z).hasFDerivAt
  have ha : ∀ a, fderiv ℝ (fun z => locField d j c ξ R v (torusProj d z) a) z
      (EuclideanSpace.single a 1) = fderiv ℝ (phiL d j c ξ v) z (EuclideanSpace.single a 1) *
        wv v a := fun a => by
    have e : (fun z => locField d j c ξ R v (torusProj d z) a) =
        fun z => phiL d j c ξ v z * wv v a := funext fun z => by
      rw [locField_lift]; simp [smul_eq_mul]
    rw [e, (hφ.mul_const (wv v a)).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [ha]
  rw [← fderiv_phiL_wv j c ξ hR v z]
  conv_rhs => rw [← sum_inner_single_smul (wv v)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  ring

lemma torusDiv_locField (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (v : LocIdx d R) (z : E d) :
    torusDiv (locField d j c ξ R v) (torusProj d z) = psiL d j c ξ v z := by
  rw [torusDiv_torusProj, sum_fderiv_vL j c ξ hR v z]

lemma contDiff_psiL (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R) :
    ContDiff ℝ ∞ (psiL d j c ξ v) := by
  have hT : ContDiff ℝ ∞ (trigF v.2.2) := by
    cases v.2.2
    · simpa [trigF] using Real.contDiff_sin
    · simpa [trigF] using Real.contDiff_cos
  have hD : ContDiff ℝ ∞ (fun z => fderiv ℝ (HL d j c) z (wv v)) :=
    ((contDiff_HL j c).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  unfold psiL
  exact (contDiff_const.mul (hT.comp (contDiff_const.mul
    ((innerSL ℝ (freqVec v.1.1)).contDiff)))).mul hD

/-! ### Uniform constants of the profile on the unit box -/

lemma exists_profile_bounds (j : ℕ) (c : UnitAddTorus (Fin d)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ x : UnitAddTorus (Fin d),
      ‖fderiv ℝ (HL d j c) (torusRep d x)‖ ≤ C₁ ∧
      ∀ u u' : E d, |fderiv ℝ (fderiv ℝ (HL d j c)) (torusRep d x) u u'| ≤ C₂ * ‖u‖ * ‖u'‖ := by
  have h1 : Continuous (fderiv ℝ (HL d j c)) := (contDiff_HL j c).continuous_fderiv (by simp)
  have h2 : Continuous (fun y => iteratedFDeriv ℝ 2 (HL d j c) y) :=
    (contDiff_HL j c).continuous_iteratedFDeriv
      (by exact_mod_cast RieszPoincare.Providers.TorusCrs.nat_le_inf 2)
  obtain ⟨C₁, hC₁⟩ := (unitBox_compact d).exists_bound_of_continuousOn h1.norm.continuousOn
  obtain ⟨C₂, hC₂⟩ := (unitBox_compact d).exists_bound_of_continuousOn h2.norm.continuousOn
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, fun x => ⟨?_, fun u u' => ?_⟩⟩
  · have := hC₁ _ (torusRep_mem_unitBox d x)
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  · have hb := hC₂ _ (torusRep_mem_unitBox d x)
    rw [norm_norm] at hb
    have e2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (HL d j c) (torusRep d x) ![u, u']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e2
    rw [← e2, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 (HL d j c) (torusRep d x)).le_opNorm _).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.trans (le_max_left _ _)) (by positivity)

/-! ### Per-member bounds -/

lemma norm_locField_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x : UnitAddTorus (Fin d)) : ‖locField d j c ξ R v x‖ ≤ lamK d ξ v.1.1 := by
  rw [← torusProj_torusRep d x, locField_lift, norm_smul, Real.norm_eq_abs]
  calc |phiL d j c ξ v (torusRep d x)| * ‖wv v‖ ≤ lamK d ξ v.1.1 * 1 :=
        mul_le_mul (abs_phiL_le j c ξ v _) (norm_wv_le v) (norm_nonneg _) (lamK_nonneg ξ _)
    _ = _ := mul_one _

lemma abs_psiL_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    {C₁ : ℝ} (z : E d) (hC : ‖fderiv ℝ (HL d j c) z‖ ≤ C₁) :
    |psiL d j c ξ v z| ≤ lamK d ξ v.1.1 * C₁ := by
  unfold psiL
  rw [abs_mul, abs_mul, abs_of_nonneg (lamK_nonneg ξ _)]
  have h2 := abs_trigF_le v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)
  have h3 : |fderiv ℝ (HL d j c) z (wv v)| ≤ C₁ := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (HL d j c) z).le_opNorm _).trans ?_
    calc ‖fderiv ℝ (HL d j c) z‖ * ‖wv v‖ ≤ C₁ * 1 :=
          mul_le_mul hC (norm_wv_le v) (norm_nonneg _) ((norm_nonneg _).trans hC)
      _ = C₁ := mul_one _
  have h4 := lamK_nonneg ξ v.1.1
  calc lamK d ξ v.1.1 * |trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)| *
        |fderiv ℝ (HL d j c) z (wv v)| ≤ lamK d ξ v.1.1 * 1 * C₁ := by gcongr
    _ = _ := by ring

end RieszPoincare.Providers.SmoothCase.MidFreq
