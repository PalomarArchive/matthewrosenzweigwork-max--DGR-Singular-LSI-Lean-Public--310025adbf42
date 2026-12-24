module

public import RieszPoincare.Providers.SmoothCase.MPRewrite.Moments

@[expose] public section

set_option autoImplicit false

/-!
# `eq:plain-covariance` closed forms for the localized family (source §2.5, L1041–L1058)

For the localized family `v = |k|^{-(d+ξ)/2} h φ(2πk·x) P_k e_a` (`locField`, all `|k| ≥ R`,
`R ≥ 1`), with `v = h u`, `u = |k|^{-(d+ξ)/2} φ(2πk·x) P_k e_a` (`uL`):

* `∑_v B(u, u) = a_j ∑_a B(e_a, e_a)` for every bilinear map `B` (`hasSum_uL_bilin`), hence
  `∑_v B(v, v) = a_j h² ∑_a B(e_a, e_a)` (`hasSum_locField_bilin`);
* `∑_v (v·∇)v = a_j h ∇h` (`hasSum_selfTransport`);
* `∑_v v·∇ div v = a_j h Δh` (`hasSum_divTransport`);
* `∑_v ⟨v, e⟩² = a_j h² |e|²` (`hasSum_inner_sq`).

All sums are genuine `HasSum`s over the full index type `LocIdx d R`.
-/

open Real Finset
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.SmoothCase.MPRewrite

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MidFreq RieszPoincare.Providers.TorusKernel
open RieszPoincareDraft RieszPoincare.Providers.TorusIBP

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The unit-amplitude member `u = |k|^{-(d+ξ)/2} φ(2πk·z) P_k e_a` on the lift. -/
noncomputable def uL (ξ : ℝ) {R : ℝ} (v : LocIdx d R) (z : E d) : E d :=
  (lamK d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)) • wv v

lemma locField_eq_uL (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (z : E d) : locField d j c ξ R v (torusProj d z) = HL d j c z • uL ξ v z := by
  rw [locField_lift, uL, smul_smul, phiL, mul_assoc]

lemma norm_uL_le (ξ : ℝ) {R : ℝ} (v : LocIdx d R) (z : E d) : ‖uL ξ v z‖ ≤ lamK d ξ v.1.1 := by
  rw [uL, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (lamK_nonneg ξ _)]
  have h1 := abs_trigF_le v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)
  have h2 := norm_wv_le v
  have h3 := lamK_nonneg ξ v.1.1
  calc lamK d ξ v.1.1 * |trigF v.2.2 (2 * π * ⟪freqVec v.1.1, z⟫)| * ‖wv v‖
      ≤ lamK d ξ v.1.1 * 1 * 1 := by gcongr
    _ = _ := by ring

lemma trigF_sq_add (θ : ℝ) : trigF true θ * trigF true θ + trigF false θ * trigF false θ = 1 := by
  simp only [trigF, if_true, Bool.false_eq_true, if_false]
  nlinarith [Real.cos_sq_add_sin_sq θ]

section Bilin

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Family covariance, bilinear form**: `∑_v B(u_v, u_v) = a_j ∑_a B(e_a, e_a)`. -/
theorem hasSum_uL_bilin (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] F) (z : E d) :
    HasSum (fun v : LocIdx d R => B (uL ξ v z) (uL ξ v z))
      (aJ d ξ R • ∑ a, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) := by
  set f : LocIdx d R → F := fun v => B (uL ξ v z) (uL ξ v z)
  have hb : ∀ v, ‖f v‖ ≤ ‖B‖ * rieszWeight d ξ v.1.1 := fun v => by
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [← lamK_sq, mul_assoc, sq]
    have := norm_uL_le ξ v z
    have := lamK_nonneg ξ v.1.1
    gcongr
  have hsum : Summable f :=
    Summable.of_norm_bounded ((summable_locWeight hd hξ R).mul_left ‖B‖) hb
  have hfib : ∀ k : HighFreq d R, ∑' p : Fin d × Bool, f (k, p) =
      rieszWeight d ξ k.1 • ∑ a, B (projPerp (freqVec k.1) (EuclideanSpace.single a 1))
        (projPerp (freqVec k.1) (EuclideanSpace.single a 1)) := fun k => by
    rw [tsum_fintype, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    simp only [f, uL, wv, map_smul, ContinuousLinearMap.smul_apply, smul_smul, ← add_smul]
    congr 1
    rw [← lamK_sq]
    have := trigF_sq_add (2 * π * ⟪freqVec k.1, z⟫)
    linear_combination (lamK d ξ k.1) ^ 2 * this
  have h := hsum.hasSum
  rw [hsum.tsum_prod, tsum_congr hfib, (hasSum_bilin_projPerp hd hξ hR B).tsum_eq] at h
  exact h

/-- `∑_v B(v, v) = a_j h² ∑_a B(e_a, e_a)` for the localized family at `x = π(z)`. -/
theorem hasSum_locField_bilin (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R)
    (j : ℕ) (c : UnitAddTorus (Fin d)) (B : (E d) →L[ℝ] (E d) →L[ℝ] F) (z : E d) :
    HasSum (fun v : LocIdx d R => B (locField d j c ξ R v (torusProj d z))
        (locField d j c ξ R v (torusProj d z)))
      ((aJ d ξ R * HL d j c z ^ 2) •
        ∑ a, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) := by
  have h := (hasSum_uL_bilin hd hξ hR B z).const_smul (HL d j c z * HL d j c z)
  rw [smul_smul, show HL d j c z * HL d j c z * aJ d ξ R = aJ d ξ R * HL d j c z ^ 2 by ring] at h
  refine h.congr_fun fun v => ?_
  simp only [locField_eq_uL, map_smul, ContinuousLinearMap.smul_apply, smul_smul]

end Bilin

/-- `∇f(z) = ∑_a ∂_a f(z) e_a`. -/
lemma gradient_eq_sum (f : (E d) → ℝ) (z : E d) :
    gradient f z = ∑ a, fderiv ℝ f z (EuclideanSpace.single a 1) • EuclideanSpace.single a 1 := by
  conv_lhs => rw [← sum_inner_single_smul (gradient f z)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

/-- **`∑_v (v·∇)v = a_j h ∇h`** for the localized family (L1047–L1053). -/
theorem hasSum_selfTransport (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R)
    (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HasSum (fun v : LocIdx d R =>
        fderiv ℝ (fun y => locField d j c ξ R v (torusProj d y)) z
          (locField d j c ξ R v (torusProj d z)))
      ((aJ d ξ R * HL d j c z) • gradient (HL d j c) z) := by
  set B₂ : (E d) →L[ℝ] (E d) →L[ℝ] (E d) :=
    (fderiv ℝ (HL d j c) z).smulRight (ContinuousLinearMap.id ℝ (E d))
  have h := (hasSum_uL_bilin hd hξ hR B₂ z).const_smul (HL d j c z)
  have hB : ∑ a, B₂ (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) =
      gradient (HL d j c) z := by
    rw [gradient_eq_sum]
    rfl
  rw [hB, smul_smul, mul_comm] at h
  refine h.congr_fun fun v => ?_
  rw [fderiv_vL_self j c ξ hR v z]
  simp only [B₂, uL, map_smul, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul, phiL, psiL]
  congr 1
  ring

/-- **`∑_v v·∇ div v = a_j h Δh`** for the localized family (L1047–L1053). -/
theorem hasSum_divTransport (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R)
    (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HasSum (fun v : LocIdx d R =>
        fderiv ℝ (fun y => torusDiv (locField d j c ξ R v) (torusProj d y)) z
          (locField d j c ξ R v (torusProj d z)))
      (aJ d ξ R * HL d j c z *
        ∑ a, fderiv ℝ (fderiv ℝ (HL d j c)) z (EuclideanSpace.single a 1)
          (EuclideanSpace.single a 1)) := by
  have h := (hasSum_uL_bilin hd hξ hR (fderiv ℝ (fderiv ℝ (HL d j c)) z) z).mul_left
    (HL d j c z)
  simp only [smul_eq_mul] at h
  rw [show HL d j c z * (aJ d ξ R * ∑ a, fderiv ℝ (fderiv ℝ (HL d j c)) z
      (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) = aJ d ξ R * HL d j c z *
      ∑ a, fderiv ℝ (fderiv ℝ (HL d j c)) z (EuclideanSpace.single a 1)
        (EuclideanSpace.single a 1) by ring] at h
  refine h.congr_fun fun v => ?_
  have e : (fun y => torusDiv (locField d j c ξ R v) (torusProj d y)) = psiL d j c ξ v :=
    funext (torusDiv_locField j c ξ hR v)
  rw [e, locField_lift, fderiv_psiL_self j c ξ hR v z]
  simp only [uL, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, phiL]
  ring

/-- **`∑_v ⟨v, e⟩² = a_j h² |e|²`** for the localized family (L1041–L1046). -/
theorem hasSum_inner_sq (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R)
    (j : ℕ) (c : UnitAddTorus (Fin d)) (z e : E d) :
    HasSum (fun v : LocIdx d R => ⟪locField d j c ξ R v (torusProj d z), e⟫ ^ 2)
      (aJ d ξ R * profH d j c (torusProj d z) ^ 2 * ‖e‖ ^ 2) := by
  have h := hasSum_locField_bilin hd hξ hR j c ((innerSL ℝ e).smulRight (innerSL ℝ e)) z
  have hT : ∑ a, ((innerSL ℝ e).smulRight (innerSL ℝ e)) (EuclideanSpace.single a (1 : ℝ))
      (EuclideanSpace.single a 1) = ‖e‖ ^ 2 := by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [sq]
  rw [hT, smul_eq_mul] at h
  refine h.congr_fun fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, real_inner_comm e, sq]

/-- `∑_v |v(x)|² ≤ …` is summable; more precisely `|v(x)|² ≤ w_k`. -/
lemma norm_locField_sq_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x : UnitAddTorus (Fin d)) : ‖locField d j c ξ R v x‖ ^ 2 ≤ rieszWeight d ξ v.1.1 := by
  rw [← lamK_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_locField_le j c ξ v x) 2

/-- Summability of `∑_v B(v(x) - v(x'), v(x) - v(x'))` for a bounded bilinear `B`. -/
lemma summable_bilin_diff (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) (j : ℕ)
    (c : UnitAddTorus (Fin d)) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (x x' : UnitAddTorus (Fin d)) :
    Summable (fun v : LocIdx d R => B (locField d j c ξ R v x - locField d j c ξ R v x')
      (locField d j c ξ R v x - locField d j c ξ R v x')) := by
  refine Summable.of_norm_bounded ((summable_locWeight hd hξ R).mul_left (4 * ‖B‖)) fun v => ?_
  refine (B.le_opNorm₂ _ _).trans ?_
  have h1 : ‖locField d j c ξ R v x - locField d j c ξ R v x'‖ ≤ 2 * lamK d ξ v.1.1 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_locField_le j c ξ v x, norm_locField_le j c ξ v x'])
  rw [← lamK_sq]
  have := norm_nonneg (locField d j c ξ R v x - locField d j c ξ R v x')
  have := lamK_nonneg ξ v.1.1
  have := norm_nonneg B
  calc ‖B‖ * ‖locField d j c ξ R v x - locField d j c ξ R v x'‖ *
        ‖locField d j c ξ R v x - locField d j c ξ R v x'‖
      ≤ ‖B‖ * (2 * lamK d ξ v.1.1) * (2 * lamK d ξ v.1.1) := by gcongr
    _ = 4 * ‖B‖ * lamK d ξ v.1.1 ^ 2 := by ring

end RieszPoincare.Providers.SmoothCase.MPRewrite
