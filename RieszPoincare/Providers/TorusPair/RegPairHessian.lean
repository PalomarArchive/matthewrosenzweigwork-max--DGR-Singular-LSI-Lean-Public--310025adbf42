module

public import RieszPoincare.Providers.TorusPair.RegTorusDist
public import RieszPoincare.Providers.TorusPair.TContraction

@[expose] public section

/-!
# Configuration-level first and second common derivatives of the potential
(`sec:pair#pair-hessian-sum`, manuscript L420–L424; step 1 of the `eq:regularity-moment` route)

For `U = -∑_i log q(x_i) + β H_N` with `log q = b`, a collision-free configuration `X`
(representatives `y_i = torusRep (x_i)`) and a smooth field `v` with `(v·∇)v = 0`
(`D ṽ(y) v(y) = 0`, `ṽ = v ∘ torusProj`):

* `D_v U(X) = -∑_i Db̃(y_i) v_i + β N⁻¹ ∑_{i<j} DG(y_i - y_j)(v_i - v_j)`;
* `D_v² U(X) = -∑_i D²b̃(y_i)(v_i, v_i) + β N⁻¹ ∑_{i<j} D²G(y_i - y_j)(δ_{ij}, δ_{ij})`,
  `δ_{ij} = v_i - v_j`,

where `b̃ = b ∘ torusProj` and `G = g ∘ torusProj` is smooth off the lattice.  The derivative of
the inner `D_v U` is computed on the lift through `LiftInv.fderivInv`, and the chain rule
through `labelProj`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The pair difference `y ↦ y_i - y_j` on the lift space. -/
noncomputable def pairProj (d N : ℕ) (i j : Fin N) : LiftSpace d N →L[ℝ] E d :=
  labelProj d N i - labelProj d N j

lemma pairProj_apply (i j : Fin N) (y : LiftSpace d N) :
    pairProj d N i j y = labelProj d N i y - labelProj d N j y := rfl

lemma labelProj_commonField (v : UnitAddTorus (Fin d) → (E d)) (X : Configuration d N)
    (i : Fin N) : labelProj d N i (commonField v X) = v (X i) := by
  ext j; rfl

lemma configLift_label (y : LiftSpace d N) (i : Fin N) :
    ConfigurationLift d N y i = torusProj d (labelProj d N i y) := rfl

lemma continuous_torusProj' : Continuous (torusProj d) := by
  unfold torusProj
  fun_prop

/-- The lift of `U = -∑ log q(x_i) + β H_N` when `log q = b`. -/
lemma potential_lift (g q b : UnitAddTorus (Fin d) → ℝ) (hqb : ∀ x, Real.log (q x) = b x)
    (β : ℝ) (y : LiftSpace d N) :
    (fun X : Configuration d N => -∑ i, Real.log (q (X i)) + β * PairEnergy g X)
        (ConfigurationLift d N y) =
      -∑ i, b (torusProj d (labelProj d N i y)) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then g (torusProj d (pairProj d N i j y)) else 0) := by
  simp only [hqb, PairEnergy, configLift_label, pairProj_apply, torusProj_sub]

lemma torusProj_intVec (n : Fin d → ℤ) : torusProj d (WithLp.toLp 2 (fun j => (n j : ℝ))) = 0 := by
  funext j; simp [torusProj]

/-- A function of the torus, read on the lift, is invariant under integer translations. -/
lemma lift_periodic (g : UnitAddTorus (Fin d) → ℝ) (n : Fin d → ℤ) (z : E d) :
    g (torusProj d (z + WithLp.toLp 2 (fun j => (n j : ℝ)))) = g (torusProj d z) := by
  rw [torusProj_add, torusProj_intVec, add_zero]

/-- The lifted periodic Riesz kernel is smooth at every point off the lattice. -/
theorem contDiffAt_kernelLift {s a : ℝ} (hsd : s < (d : ℝ)) {z : E d}
    (hz : torusProj d z ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z := by
  set G : (E d) → ℝ := fun y => RieszKernel d s a 0 (torusProj d y)
  set p := shortLift d (torusProj d z)
  obtain ⟨n, hn⟩ := exists_int_of_torusProj_eq (torusProj_shortLift (torusProj d z)).symm
  set nv : E d := WithLp.toLp 2 (fun j => (n j : ℝ))
  have hzp : z - nv = p := by ext j; simp only [PiLp.sub_apply, nv, PiLp.toLp_apply]; linarith [hn j]
  have hp : p ∈ nearCell d := by
    refine ⟨norm_pos_iff.mpr (shortLift_ne_zero hz), fun j => ?_⟩
    linarith [abs_shortLift_le (torusProj d z) j]
  have hGp : ContDiffAt ℝ ∞ G p :=
    (contDiffOn_kernel_nearCell (d := d) (s := s) (a := a) hsd).contDiffAt
      (isOpen_nearCell.mem_nhds hp)
  have hper : G = fun w => G (w - nv) := funext fun w => by
    simp only [G]
    have := lift_periodic (RieszKernel d s a 0) (fun j => -n j) w
    rw [← this]
    congr 2
    ext j; simp [nv, sub_eq_add_neg]
  rw [hper]
  rw [← hzp] at hGp
  exact hGp.comp z (contDiffAt_id.sub contDiffAt_const)

/-- First derivative of the lifted potential on the collision-free set. -/
theorem hasFDerivAt_potLift {φ B : (E d) → ℝ} {β : ℝ} (hB : Differentiable ℝ B)
    (hφ : ∀ z, torusProj d z ≠ 0 → DifferentiableAt ℝ φ z) {y : LiftSpace d N}
    (hy : ∀ i j : Fin N, i < j → torusProj d (pairProj d N i j y) ≠ 0) :
    HasFDerivAt (fun y => -∑ i, B (labelProj d N i y) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then φ (pairProj d N i j y) else 0))
      (-(∑ i, (fderiv ℝ B (labelProj d N i y)).comp (labelProj d N i)) +
        β • ((N : ℝ)⁻¹ • ∑ i, ∑ j, if i < j then
          (fderiv ℝ φ (pairProj d N i j y)).comp (pairProj d N i j) else 0)) y := by
  have h1 : HasFDerivAt (fun y => ∑ i, B (labelProj d N i y))
      (∑ i, (fderiv ℝ B (labelProj d N i y)).comp (labelProj d N i)) y :=
    HasFDerivAt.fun_sum fun i _ => (hB _).hasFDerivAt.comp y (labelProj d N i).hasFDerivAt
  have h2 : HasFDerivAt (fun y => ∑ i, ∑ j, if i < j then φ (pairProj d N i j y) else 0)
      (∑ i, ∑ j, if i < j then
          (fderiv ℝ φ (pairProj d N i j y)).comp (pairProj d N i j) else 0) y := by
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    by_cases h : i < j
    · simp only [h, if_true]
      exact (hφ _ (hy i j h)).hasFDerivAt.comp y (pairProj d N i j).hasFDerivAt
    · simp only [h, if_false]
      exact hasFDerivAt_const 0 y
  exact h1.neg.add ((h2.const_mul _).const_mul _)

lemma ite_clm_apply {p : Prop} [Decidable p] (A : LiftSpace d N →L[ℝ] ℝ) (x : LiftSpace d N) :
    (if p then A else 0) x = if p then A x else 0 := by
  split_ifs <;> simp

/-- One term of the second derivative: `y ↦ Dφ(Ly)(ψ y)` at `y₀`, in direction `V` with
`Dψ(y₀) V = 0`. -/
lemma hasFDerivAt_fderiv_apply {φ : (E d) → ℝ} (L : LiftSpace d N →L[ℝ] E d)
    {ψ : LiftSpace d N → (E d)} {ψ' : LiftSpace d N →L[ℝ] E d} {y₀ : LiftSpace d N}
    (hφ : ContDiffAt ℝ ∞ φ (L y₀)) (hψ : HasFDerivAt ψ ψ' y₀) :
    HasFDerivAt (fun y => fderiv ℝ φ (L y) (ψ y))
      ((fderiv ℝ φ (L y₀)).comp ψ' + ((fderiv ℝ (fderiv ℝ φ) (L y₀)).comp L).flip (ψ y₀)) y₀ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) (L y₀) :=
    (hφ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp y₀ L.hasFDerivAt).clm_apply hψ

/-- **Configuration-level first derivative** `D_v U` at a collision-free configuration. -/
theorem commonDeriv_potential {s a β : ℝ} (hsd : s < (d : ℝ))
    (q b : UnitAddTorus (Fin d) → ℝ) (hqb : ∀ x, Real.log (q x) = b x)
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (v : UnitAddTorus (Fin d) → (E d)) {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    commonDeriv v (fun X => -∑ i, Real.log (q (X i)) +
        β * PairEnergy (RieszKernel d s a 0) X) X =
      -∑ i, fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (v (X i)) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
          fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
            (torusRep d (X i) - torusRep d (X j)) (v (X i) - v (X j)) else 0) := by
  set B : (E d) → ℝ := fun z => b (torusProj d z)
  set φ : (E d) → ℝ := fun z => RieszKernel d s a 0 (torusProj d z)
  have hφ : ∀ z, torusProj d z ≠ 0 → DifferentiableAt ℝ φ z := fun z hz =>
    (contDiffAt_kernelLift hsd hz).differentiableAt (by simp)
  have hy : ∀ i j : Fin N, i < j → torusProj d (pairProj d N i j (configRep d N X)) ≠ 0 := by
    intro i j hij h
    apply hX
    refine ⟨i, j, hij, ?_⟩
    rw [pairProj_apply, torusProj_sub, ← configLift_label, ← configLift_label, lift_configRep,
      sub_eq_zero] at h
    exact h
  have hU : (fun y => (fun X : Configuration d N => -∑ i, Real.log (q (X i)) +
      β * PairEnergy (RieszKernel d s a 0) X) (ConfigurationLift d N y)) =
      fun y => -∑ i, B (labelProj d N i y) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then φ (pairProj d N i j y) else 0) :=
    funext fun y => potential_lift _ q b hqb β y
  unfold commonDeriv
  rw [inner_coordinateGradient, hU,
    (hasFDerivAt_potLift (hb.differentiable (by simp)) hφ hy).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, labelProj_configRep, labelProj_commonField,
    pairProj_apply, map_sub]
  congr 2
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  split_ifs
  · rw [ContinuousLinearMap.comp_apply, pairProj_apply, labelProj_commonField,
      labelProj_commonField, map_sub]
  · rfl

/-- **sec:pair#pair-hessian-sum, configuration level** (`D_v² U`).  At a collision-free `X`, for
a smooth self-transport-free field (`D ṽ(y_i) v(x_i) = 0`):
`D_v(D_v U)(X) = -∑_i D²b̃(y_i)(v_i, v_i) + β N⁻¹ ∑_{i<j} D²G(y_i - y_j)(δ, δ)`,
`δ = v(x_i) - v(x_j)`, `y_i = torusRep (x_i)`. -/
theorem commonDeriv_commonDeriv_potential {s a β : ℝ} (hsd : s < (d : ℝ))
    (q b : UnitAddTorus (Fin d) → ℝ) (hqb : ∀ x, Real.log (q x) = b x)
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (v : UnitAddTorus (Fin d) → (E d)) (hv : ContDiff ℝ ∞ (fun z => v (torusProj d z)))
    (hst : ∀ x, fderiv ℝ (fun z => v (torusProj d z)) (torusRep d x) (v x) = 0)
    {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    commonDeriv v (commonDeriv v (fun X => -∑ i, Real.log (q (X i)) +
        β * PairEnergy (RieszKernel d s a 0) X)) X =
      -∑ i, fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z))) (torusRep d (X i)) (v (X i))
          (v (X i)) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
          fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
            (torusRep d (X i) - torusRep d (X j)) (v (X i) - v (X j)) (v (X i) - v (X j))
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
  have hψ0 : ∀ i, (fderiv ℝ vt (labelProj d N i y₀)).comp (labelProj d N i) V₀ = 0 := fun i => by
    rw [ContinuousLinearMap.comp_apply, labelProj_commonField, labelProj_configRep]
    exact hst (X i)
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
    ite_clm_apply, labelProj_commonField, labelProj_configRep, pairProj_apply, hst, hvt, map_zero,
    zero_add, sub_zero, sub_self]

end RieszPoincare.Providers.TorusPair
