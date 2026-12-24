module

public import RieszPoincare.Providers.SmoothCase.MidFreq.Field

@[expose] public section

set_option autoImplicit false

/-!
# `D_v div D_v` and `D_v² U` for fields with self-transport (source §2.5, L1041–L1078)

`TorusPair.commonDeriv_commonDeriv_potential` covers self-transport-free shears only.  The
localized family has `(v·∇)v = φ̃ ψ w ≠ 0`, so we redo that computation keeping the
self-transport terms:
`D_v² U(X) = -∑_i [Db̃(y_i)(Dṽ(y_i)v_i) + D²b̃(y_i)(v_i,v_i)]
  + β N⁻¹ ∑_{i<j} [DG(z_{ij})(Dṽ(y_i)v_i - Dṽ(y_j)v_j) + D²G(z_{ij})(δ_{ij},δ_{ij})]`.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MidFreq

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `D_v` of a one-body sum `Φ = ∑_i ψ̃(y_i)` read on the lift. -/
lemma commonDeriv_oneBody (v : UnitAddTorus (Fin d) → E d) {ψ : (E d) → ℝ}
    (hψ : Differentiable ℝ ψ) {Φ : Configuration d N → ℝ}
    (hΦ : ∀ y, Φ (ConfigurationLift d N y) = ∑ i, ψ (labelProj d N i y))
    (X : Configuration d N) :
    commonDeriv v Φ X = ∑ i, fderiv ℝ ψ (torusRep d (X i)) (v (X i)) := by
  unfold commonDeriv
  rw [inner_coordinateGradient]
  have e : (fun z => Φ (ConfigurationLift d N z)) = fun y => ∑ i, ψ (labelProj d N i y) :=
    funext hΦ
  have h : HasFDerivAt (fun y => ∑ i, ψ (labelProj d N i y))
      (∑ i, (fderiv ℝ ψ (labelProj d N i (configRep d N X))).comp (labelProj d N i))
      (configRep d N X) :=
    HasFDerivAt.fun_sum fun i _ => (hψ _).hasFDerivAt.comp _ (labelProj d N i).hasFDerivAt
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, labelProj_configRep,
    labelProj_commonField]

/-- `D_v div D_v` for a localized member. -/
theorem commonDeriv_commonDiv_locField (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ}
    (hR : 1 ≤ R) (v : LocIdx d R) (X : Configuration d N) :
    commonDeriv (locField d j c ξ R v) (commonDiv (N := N) (locField d j c ξ R v)) X =
      ∑ i, lamK d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, torusRep d (X i)⟫) *
        (phiL d j c ξ v (torusRep d (X i)) *
          fderiv ℝ (fderiv ℝ (HL d j c)) (torusRep d (X i)) (wv v) (wv v)) := by
  rw [commonDeriv_oneBody _ ((contDiff_psiL j c ξ v).differentiable (by simp))
    (Φ := commonDiv (N := N) (locField d j c ξ R v)) (fun y => by
      unfold commonDiv
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [configLift_label, torusDiv_locField j c ξ hR v])]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← torusProj_torusRep d (X i), locField_lift]
  rw [torusProj_torusRep, fderiv_psiL_self j c ξ hR v]

/-! ### Generic bounds -/

lemma exists_box_bounds {H : (E d) → ℝ} (hH : ContDiff ℝ ∞ H) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ x : UnitAddTorus (Fin d),
      ‖fderiv ℝ H (torusRep d x)‖ ≤ C₁ ∧
      ∀ u u' : E d, |fderiv ℝ (fderiv ℝ H) (torusRep d x) u u'| ≤ C₂ * ‖u‖ * ‖u'‖ := by
  have h1 : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by simp)
  have h2 : Continuous (fun y => iteratedFDeriv ℝ 2 H y) :=
    hH.continuous_iteratedFDeriv
      (by exact_mod_cast RieszPoincare.Providers.TorusCrs.nat_le_inf 2)
  obtain ⟨C₁, hC₁⟩ := (unitBox_compact d).exists_bound_of_continuousOn h1.norm.continuousOn
  obtain ⟨C₂, hC₂⟩ := (unitBox_compact d).exists_bound_of_continuousOn h2.norm.continuousOn
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, fun x => ⟨?_, fun u u' => ?_⟩⟩
  · have := hC₁ _ (torusRep_mem_unitBox d x)
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  · have hb := hC₂ _ (torusRep_mem_unitBox d x)
    rw [norm_norm] at hb
    have e2 := iteratedFDeriv_two_apply (𝕜 := ℝ) H (torusRep d x) ![u, u']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e2
    rw [← e2, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 H (torusRep d x)).le_opNorm _).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.trans (le_max_left _ _)) (by positivity)

/-- Entrywise control of a bilinear form: `|B(u,u)| ≤ d² M |u|²`. -/
lemma abs_bilin_le_of_entries (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) {M : ℝ}
    (hB : ∀ a b, |B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M) (u : E d) :
    |B u u| ≤ (d : ℝ) ^ 2 * M * ‖u‖ ^ 2 := by
  have hu : ∀ a : Fin d, |⟪EuclideanSpace.single a (1 : ℝ), u⟫| ≤ ‖u‖ := fun a => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [EuclideanSpace.norm_single, norm_one, one_mul]
  rw [bilin_expand_left]
  have e : ∀ a : Fin d, B (EuclideanSpace.single a 1) u = ∑ b, ⟪EuclideanSpace.single b (1 : ℝ), u⟫ *
      B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a => bilin_expand_right B _ u
  simp_rw [e, Finset.mul_sum]
  calc |∑ a, ∑ b, ⟪EuclideanSpace.single a (1 : ℝ), u⟫ * (⟪EuclideanSpace.single b (1 : ℝ), u⟫ *
        B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))|
      ≤ ∑ a : Fin d, ∑ b : Fin d, ‖u‖ * (‖u‖ * M) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hu a) (mul_le_mul (hu b) (hB a b) (abs_nonneg _) (norm_nonneg _))
          (by positivity) (norm_nonneg _)
    _ = (d : ℝ) ^ 2 * M * ‖u‖ ^ 2 := by simp; ring

/-- `D_v² U` at a collision-free configuration for a smooth field with self-transport
(the computation of `TorusPair.commonDeriv_commonDeriv_potential`, without its hypothesis
`(v·∇)v = 0`). -/
theorem commonDeriv2_potential_general {s a β : ℝ} (hsd : s < (d : ℝ))
    (q b : UnitAddTorus (Fin d) → ℝ) (hqb : ∀ x, Real.log (q x) = b x)
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (v : UnitAddTorus (Fin d) → (E d)) (hv : ContDiff ℝ ∞ (fun z => v (torusProj d z)))
    {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    commonDeriv v (commonDeriv v (fun X => -∑ i, Real.log (q (X i)) +
        β * PairEnergy (RieszKernel d s a 0) X)) X =
      -∑ i, (fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i))
            (fderiv ℝ (fun z => v (torusProj d z)) (torusRep d (X i)) (v (X i))) +
          fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z))) (torusRep d (X i)) (v (X i))
            (v (X i))) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
          (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
              (torusRep d (X i) - torusRep d (X j))
              (fderiv ℝ (fun z => v (torusProj d z)) (torusRep d (X i)) (v (X i)) -
                fderiv ℝ (fun z => v (torusProj d z)) (torusRep d (X j)) (v (X j))) +
            fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
              (torusRep d (X i) - torusRep d (X j)) (v (X i) - v (X j)) (v (X i) - v (X j)))
          else 0) := by
  set B : (E d) → ℝ := fun z => b (torusProj d z)
  set φ : (E d) → ℝ := fun z => RieszKernel d s a 0 (torusProj d z)
  set vt : (E d) → (E d) := fun z => v (torusProj d z)
  set U : Configuration d N → ℝ := fun X => -∑ i, Real.log (q (X i)) +
    β * PairEnergy (RieszKernel d s a 0) X
  set Ut : LiftSpace d N → ℝ := fun y => U (ConfigurationLift d N y)
  set y₀ := configRep d N X
  set V₀ := commonField v X
  have hφ : ∀ z, torusProj d z ≠ 0 → ContDiffAt ℝ ∞ φ z := fun z hz => contDiffAt_kernelLift hsd hz
  have hvd : Differentiable ℝ vt := hv.differentiable (by simp)
  -- the open collision-free set
  set Ω : Set (LiftSpace d N) :=
    {y | ∀ i j : Fin N, i < j → torusProj d (pairProj d N i j y) ≠ 0}
  have hΩ : IsOpen Ω := by
    have : Ω = ⋂ i : Fin N, ⋂ j : Fin N, {y | i < j → torusProj d (pairProj d N i j y) ≠ 0} := by
      ext y; simp [Ω]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i < j
    · simp only [hij, true_implies]
      exact isOpen_ne_fun (continuous_torusProj'.comp (pairProj d N i j).continuous)
        continuous_const
    · simp [hij]
  have hy₀ : y₀ ∈ Ω := by
    intro i j hij h
    apply hX
    refine ⟨i, j, hij, ?_⟩
    rw [pairProj_apply, torusProj_sub, ← configLift_label, ← configLift_label, lift_configRep,
      sub_eq_zero] at h
    exact h
  have hUt : Ut = fun y => -∑ i, B (labelProj d N i y) +
      β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then φ (pairProj d N i j y) else 0) :=
    funext fun y => potential_lift _ q b hqb β y
  -- `D_v U` on the lift, near `y₀`
  set H : LiftSpace d N → ℝ := fun y =>
    -∑ i, fderiv ℝ B (labelProj d N i y) (vt (labelProj d N i y)) +
      β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
        fderiv ℝ φ (pairProj d N i j y) (vt (labelProj d N i y) - vt (labelProj d N j y)) else 0)
  have hHt : (fun y => commonDeriv v U (ConfigurationLift d N y)) =ᶠ[𝓝 y₀] H := by
    filter_upwards [hΩ.mem_nhds hy₀] with y hy
    have hinv : fderiv ℝ Ut (configRep d N (ConfigurationLift d N y)) = fderiv ℝ Ut y :=
      ((liftInv_comp_lift U).fderivInv.eq_rep y).symm
    unfold commonDeriv
    rw [inner_coordinateGradient]
    change fderiv ℝ Ut (configRep d N (ConfigurationLift d N y)) _ = H y
    rw [hinv, hUt, (hasFDerivAt_potLift (hb.differentiable (by simp))
      (fun z hz => (hφ z hz).differentiableAt (by simp)) hy).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, labelProj_commonField, pairProj_apply,
      map_sub, H]
    congr 2
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    split_ifs
    · rw [ContinuousLinearMap.comp_apply, pairProj_apply, map_sub, labelProj_commonField,
        labelProj_commonField]
      rfl
    · rfl
  -- derivative of `H` at `y₀`
  have hψi : ∀ i, HasFDerivAt (fun y => vt (labelProj d N i y))
      ((fderiv ℝ vt (labelProj d N i y₀)).comp (labelProj d N i)) y₀ := fun i =>
    (hvd _).hasFDerivAt.comp y₀ (labelProj d N i).hasFDerivAt
  have hBi : ∀ i, ContDiffAt ℝ ∞ B (labelProj d N i y₀) := fun i => hb.contDiffAt
  have hφij : ∀ i j : Fin N, i < j → ContDiffAt ℝ ∞ φ (pairProj d N i j y₀) := fun i j hij =>
    hφ _ (hy₀ i j hij)
  set D : LiftSpace d N →L[ℝ] ℝ :=
    -(∑ i, ((fderiv ℝ B (labelProj d N i y₀)).comp
        ((fderiv ℝ vt (labelProj d N i y₀)).comp (labelProj d N i)) +
        ((fderiv ℝ (fderiv ℝ B) (labelProj d N i y₀)).comp (labelProj d N i)).flip
          (vt (labelProj d N i y₀)))) +
    β • ((N : ℝ)⁻¹ • ∑ i, ∑ j, if i < j then
      ((fderiv ℝ φ (pairProj d N i j y₀)).comp
        ((fderiv ℝ vt (labelProj d N i y₀)).comp (labelProj d N i) -
          (fderiv ℝ vt (labelProj d N j y₀)).comp (labelProj d N j)) +
        ((fderiv ℝ (fderiv ℝ φ) (pairProj d N i j y₀)).comp (pairProj d N i j)).flip
          (vt (labelProj d N i y₀) - vt (labelProj d N j y₀))) else 0)
  have hH : HasFDerivAt H D y₀ := by
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      hasFDerivAt_fderiv_apply (labelProj d N i) (hBi i) (hψi i)
    have h2 : HasFDerivAt (fun y => ∑ i, ∑ j, if i < j then
          fderiv ℝ φ (pairProj d N i j y) (vt (labelProj d N i y) - vt (labelProj d N j y))
          else 0)
        (∑ i, ∑ j, if i < j then
          ((fderiv ℝ φ (pairProj d N i j y₀)).comp
            ((fderiv ℝ vt (labelProj d N i y₀)).comp (labelProj d N i) -
              (fderiv ℝ vt (labelProj d N j y₀)).comp (labelProj d N j)) +
            ((fderiv ℝ (fderiv ℝ φ) (pairProj d N i j y₀)).comp (pairProj d N i j)).flip
              (vt (labelProj d N i y₀) - vt (labelProj d N j y₀))) else 0) y₀ := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      by_cases h : i < j
      · simp only [h, if_true]
        exact hasFDerivAt_fderiv_apply (pairProj d N i j) (hφij i j h) ((hψi i).sub (hψi j))
      · simp only [h, if_false]
        exact hasFDerivAt_const 0 y₀
    exact h1.neg.add ((h2.const_mul _).const_mul _)
  have hfd := (hH.congr_of_eventuallyEq hHt).fderiv
  rw [commonDeriv, inner_coordinateGradient, hfd]
  have hvt : ∀ x, vt (torusRep d x) = v x := fun x => by simp only [vt, torusProj_torusRep]
  simp only [D, y₀, V₀, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ite_clm_apply, labelProj_commonField, labelProj_configRep, pairProj_apply, hvt]

end RieszPoincare.Providers.SmoothCase.MidFreq
