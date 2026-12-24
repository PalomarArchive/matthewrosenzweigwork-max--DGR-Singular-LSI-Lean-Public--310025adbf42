module

public import RieszPoincare.Providers.TorusIBP.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# First-order integration by parts for the torus canonical law (`eq:first` on `𝕋^d`)

For `2 ≤ d`, `0 < s < d`, `a > 0`, `β ≥ 0`, `q > 0` with `C¹` lift, any configuration field `Y`
and test `f` with `C¹` lifts:

  `∫ ⟪∇f, Y⟫ dP = -∫ f (div Y - ⟪∇U, Y⟫) dP`,   `U = -Σ log q(x_i) + β PairEnergy`,

with `P = CanonicalLaw (RieszKernel d s a 0) q β`, `∇ = CoordinateGradient` (frozen convention:
gradient of the lift at the `[0,1)`-representative), `div Y = Σ_k ∂_k Y_k` in the same
convention.  All three integrands are proved `P`-integrable.

Proof route (deviation from the source collision cutoff): `P` has the density
`Z⁻¹ · flatWeight` a.e., whose lift `W̃` is `C¹` across collisions; off collisions
`D W̃ = -W̃ D Ũ`, collisions are Haar-null, and the identity is the torus weighted IBP.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace RieszPoincare.Providers.TorusIBP

variable {d N : ℕ}

/-! ### Transfer of the frozen `CoordinateGradient` convention -/

lemma inner_coordinateGradient (F : Configuration d N → ℝ) (X : Configuration d N)
    (v : LiftSpace d N) :
    inner ℝ (CoordinateGradient F X) v =
      fderiv ℝ (fun z => F (ConfigurationLift d N z)) (configRep d N X) v := by
  classical
  rw [clm_apply_eq_sum (fderiv ℝ _ _) v]
  simp only [CoordinateGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rfl

lemma coordinateGradient_apply (F : Configuration d N → ℝ) (X : Configuration d N)
    (k : Fin N × Fin d) :
    CoordinateGradient F X k =
      fderiv ℝ (fun z => F (ConfigurationLift d N z)) (configRep d N X)
        (EuclideanSpace.single k 1) := rfl

/-- Configuration divergence in lift coordinates. -/
noncomputable def cdiv (Y : LiftSpace d N → LiftSpace d N) (y : LiftSpace d N) : ℝ :=
  ∑ k, (fderiv ℝ Y y (EuclideanSpace.single k 1)) k

lemma divergence_eq_cdiv (Y : Configuration d N → LiftSpace d N)
    (hY : Differentiable ℝ (fun y => Y (ConfigurationLift d N y))) (X : Configuration d N) :
    ∑ k, CoordinateGradient (fun X => Y X k) X k =
      cdiv (fun y => Y (ConfigurationLift d N y)) (configRep d N X) := by
  unfold cdiv
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordinateGradient_apply]
  have h : HasFDerivAt (fun z => Y (ConfigurationLift d N z) k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
        (fderiv ℝ (fun y => Y (ConfigurationLift d N y)) (configRep d N X))) (configRep d N X) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp _ (hY _).hasFDerivAt
  rw [h.fderiv]
  rfl

lemma eq_lift_rep {α : Type*} (F : Configuration d N → α) (X : Configuration d N) :
    F X = F (ConfigurationLift d N (configRep d N X)) := by
  rw [lift_configRep]

/-! ### Densities -/

lemma integral_withDensity_ofReal {α : Type*} [MeasurableSpace α] {ν : Measure α} {ρ : α → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (g : α → ℝ) :
    ∫ x, g x ∂(ν.withDensity fun x => ENNReal.ofReal (ρ x)) = ∫ x, ρ x * g x ∂ν := by
  have := integral_withDensity_eq_integral_smul (μ := ν) (f := fun x => (ρ x).toNNReal)
    hρ.real_toNNReal g
  refine this.trans ?_
  congr 1; funext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h0 x), smul_eq_mul]

lemma integrable_withDensity_ofReal {α : Type*} [MeasurableSpace α] {ν : Measure α} {ρ : α → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) {g : α → ℝ} :
    Integrable g (ν.withDensity fun x => ENNReal.ofReal (ρ x)) ↔
      Integrable (fun x => ρ x * g x) ν := by
  have := integrable_withDensity_iff_integrable_smul (μ := ν) (f := fun x => (ρ x).toNNReal)
    hρ.real_toNNReal (g := g)
  refine this.trans ?_
  have : (fun x => (ρ x).toNNReal • g x) = fun x => ρ x * g x := by
    funext x; rw [NNReal.smul_def, Real.coe_toNNReal _ (h0 x), smul_eq_mul]
  rw [this]

/-- The canonical law has density `Z⁻¹ · flatWeight` (`Z = ∫ flatWeight`). -/
theorem canonicalLaw_eq_withDensity (hd : 1 ≤ d) (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) :
    CanonicalLaw (N := N) g q β = (volume : Measure (Configuration d N)).withDensity
      (fun X => ENNReal.ofReal ((∫ Y : Configuration d N, flatWeight g q β Y)⁻¹ *
        flatWeight g q β X)) := by
  have hI : ∫ X, GibbsWeight g q β X ∂(volume : Measure (Configuration d N)) =
      ∫ X, flatWeight g q β X ∂(volume : Measure (Configuration d N)) :=
    integral_congr_ae ((ae_not_collision hd).mono fun X hX =>
      (flatWeight_eq_gibbsWeight g q β hX).symm)
  unfold CanonicalLaw NormalizedTilt
  apply withDensity_congr_ae
  filter_upwards [ae_not_collision (N := N) hd] with X hX
  rw [hI, ← flatWeight_eq_gibbsWeight g q β hX, div_eq_inv_mul]

/-- Off collisions, `Ũ = -log W̃` near the point, hence `D Ũ = -W̃⁻¹ D W̃`. -/
lemma hasFDerivAt_potential_lift (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 < q x)
    (β : ℝ) {y : LiftSpace d N} (hy : ConfigurationLift d N y ∉ CollisionSet d N)
    (hW : DifferentiableAt ℝ (fun y => flatWeight g q β (ConfigurationLift d N y)) y) :
    HasFDerivAt (fun y => torusPotential g q β (ConfigurationLift d N y))
      (-((flatWeight g q β (ConfigurationLift d N y))⁻¹ •
        fderiv ℝ (fun y => flatWeight g q β (ConfigurationLift d N y)) y)) y := by
  have hopen : IsOpen {y : LiftSpace d N | ConfigurationLift d N y ∉ CollisionSet d N} :=
    isClosed_collisionSet.isOpen_compl.preimage continuous_configLift
  have hW' : ∀ y' : LiftSpace d N, ConfigurationLift d N y' ∉ CollisionSet d N →
      flatWeight g q β (ConfigurationLift d N y') =
        Real.exp (-torusPotential g q β (ConfigurationLift d N y')) := fun y' hy' => by
    rw [flatWeight_eq_gibbsWeight g q β hy', gibbsWeight_eq_exp g q hq0]
  have hne : flatWeight g q β (ConfigurationLift d N y) ≠ 0 := by
    rw [hW' y hy]; exact (Real.exp_pos _).ne'
  refine (hW.hasFDerivAt.log hne).neg.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  rw [Pi.neg_apply, hW' y' hy', Real.log_exp, neg_neg]

lemma flatWeight_mul_fderiv_potential (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 < q x)
    (β : ℝ) {y : LiftSpace d N} (hy : ConfigurationLift d N y ∉ CollisionSet d N)
    (hW : DifferentiableAt ℝ (fun y => flatWeight g q β (ConfigurationLift d N y)) y)
    (v : LiftSpace d N) :
    flatWeight g q β (ConfigurationLift d N y) *
      fderiv ℝ (fun y => torusPotential g q β (ConfigurationLift d N y)) y v =
      -fderiv ℝ (fun y => flatWeight g q β (ConfigurationLift d N y)) y v := by
  have hne : flatWeight g q β (ConfigurationLift d N y) ≠ 0 := by
    rw [flatWeight_eq_gibbsWeight g q β hy, gibbsWeight_eq_exp g q hq0]
    exact (Real.exp_pos _).ne'
  rw [(hasFDerivAt_potential_lift g q hq0 β hy hW).fderiv]
  simp only [neg_apply, _root_.smul_apply, smul_eq_mul]
  field_simp

/-- **eq:first on the torus** (general `C¹` field): first-order IBP for the canonical law of the
periodic Riesz kernel, with all integrands proved integrable. -/
theorem torus_ibp_first (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 1 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (f : Configuration d N → ℝ) (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)))
    (Y : Configuration d N → EuclideanSpace ℝ (Fin N × Fin d))
    (hY : ContDiff ℝ 1 (fun y => Y (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    let divY : Configuration d N → ℝ := fun X => ∑ k, CoordinateGradient (fun X => Y X k) X k
    Integrable (fun X => inner ℝ (CoordinateGradient f X) (Y X)) P ∧
    Integrable (fun X => f X * divY X) P ∧
    Integrable (fun X => f X * inner ℝ (CoordinateGradient U X) (Y X)) P ∧
    ∫ X, inner ℝ (CoordinateGradient f X) (Y X) ∂P =
      -∫ X, f X * (divY X - inner ℝ (CoordinateGradient U X) (Y X)) ∂P := by
  intro P U divY
  have hd1 : 1 ≤ d := by omega
  set g := RieszKernel d s a 0
  set ft : LiftSpace d N → ℝ := fun y => f (ConfigurationLift d N y) with hft
  set Yt : LiftSpace d N → LiftSpace d N := fun y => Y (ConfigurationLift d N y) with hYt
  set Ut : LiftSpace d N → ℝ := fun y => U (ConfigurationLift d N y) with hUt
  set Wt : LiftSpace d N → ℝ := fun y => flatWeight g q β (ConfigurationLift d N y) with hWt
  have hW : ContDiff ℝ 1 Wt := contDiff_flatWeight_lift hd hs hsd ha hβ hq
  have hWi : LiftInv Wt := liftInv_comp_lift _
  have hfi : LiftInv ft := liftInv_comp_lift _
  have hYi : LiftInv Yt := liftInv_comp_lift _
  have hW0 : ∀ X : Configuration d N, 0 ≤ flatWeight g q β X :=
    flatWeight_nonneg g q (fun x => (hq0 x).le) β
  set Z := ∫ X, flatWeight g q β X ∂(volume : Measure (Configuration d N)) with hZ
  have hZ0 : 0 ≤ Z⁻¹ := inv_nonneg.mpr (integral_nonneg hW0)
  set ρ : Configuration d N → ℝ := fun X => Z⁻¹ * flatWeight g q β X with hρ
  have hρrep : ∀ X, ρ X = Z⁻¹ * Wt (configRep d N X) := fun X => by
    simp only [hρ, hWt, lift_configRep]
  have hρm : Measurable ρ := by
    have : ρ = fun X => Z⁻¹ * Wt (configRep d N X) := funext hρrep
    rw [this]
    exact measurable_const.mul (hW.continuous.measurable.comp measurable_configRep)
  have hρ0 : ∀ X, 0 ≤ ρ X := fun X => mul_nonneg hZ0 (hW0 X)
  have hP : P = (volume : Measure (Configuration d N)).withDensity
      (fun X => ENNReal.ofReal (ρ X)) := canonicalLaw_eq_withDensity hd1 g q β
  -- pointwise transfer to lift coordinates
  have e1 : ∀ X, inner ℝ (CoordinateGradient f X) (Y X) =
      fderiv ℝ ft (configRep d N X) (Yt (configRep d N X)) := fun X => by
    rw [inner_coordinateGradient]; simp only [hYt, lift_configRep]; rfl
  have e2 : ∀ X, divY X = cdiv Yt (configRep d N X) := fun X =>
    divergence_eq_cdiv Y (hY.differentiable one_ne_zero) X
  have e3 : ∀ X, inner ℝ (CoordinateGradient U X) (Y X) =
      fderiv ℝ Ut (configRep d N X) (Yt (configRep d N X)) := fun X => by
    rw [inner_coordinateGradient]; simp only [hYt, lift_configRep]; rfl
  have ef : ∀ X, f X = ft (configRep d N X) := fun X => by simp only [hft, lift_configRep]
  have hUt : Ut = fun y => torusPotential g q β (ConfigurationLift d N y) := rfl
  -- the singular term, a.e.
  have e4 : ∀ᵐ X ∂(volume : Measure (Configuration d N)),
      Wt (configRep d N X) * fderiv ℝ Ut (configRep d N X) (Yt (configRep d N X)) =
        -fderiv ℝ Wt (configRep d N X) (Yt (configRep d N X)) := by
    filter_upwards [ae_not_collision (N := N) hd1] with X hX
    rw [hUt]
    exact flatWeight_mul_fderiv_potential g q hq0 β (by rwa [lift_configRep])
      (hW.differentiable one_ne_zero _) _
  have hcf : Continuous (fderiv ℝ ft) := hf.continuous_fderiv one_ne_zero
  have hcW : Continuous (fderiv ℝ Wt) := hW.continuous_fderiv one_ne_zero
  have hcY : Continuous (fderiv ℝ Yt) := hY.continuous_fderiv one_ne_zero
  have hcdiv : Continuous (cdiv Yt) := continuous_finsetSum _ fun k _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hcY.clm_apply continuous_const)
  have hfi' := hfi.fderivInv
  have hWi' := hWi.fderivInv
  have hYi' := hYi.fderivInv'
  have hdivi : LiftInv (cdiv Yt) := fun y v hv => by simp only [cdiv, hYi' y v hv]
  simp only [e1, e2, e3, ef]
  rw [hP, integrable_withDensity_ofReal hρm hρ0, integrable_withDensity_ofReal hρm hρ0,
    integrable_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0,
    integral_withDensity_ofReal hρm hρ0]
  simp only [hρrep]
  have I1 : Integrable (fun X => Z⁻¹ * Wt (configRep d N X) *
      fderiv ℝ ft (configRep d N X) (Yt (configRep d N X))) (volume : Measure _) :=
    LiftInv.integrable (F := fun y => Z⁻¹ * Wt y * fderiv ℝ ft y (Yt y))
      (fun y v hv => by simp only [hWi y v hv, hfi' y v hv, hYi y v hv])
      ((continuous_const.mul hW.continuous).mul (hcf.clm_apply hY.continuous))
  have I2 : Integrable (fun X => Z⁻¹ * Wt (configRep d N X) *
      (ft (configRep d N X) * cdiv Yt (configRep d N X))) (volume : Measure _) :=
    LiftInv.integrable (F := fun y => Z⁻¹ * Wt y * (ft y * cdiv Yt y))
      (fun y v hv => by simp only [hWi y v hv, hfi y v hv, hdivi y v hv])
      ((continuous_const.mul hW.continuous).mul (hf.continuous.mul hcdiv))
  have I3' : Integrable (fun X => -(Z⁻¹ * (ft (configRep d N X) *
      fderiv ℝ Wt (configRep d N X) (Yt (configRep d N X))))) (volume : Measure _) :=
    LiftInv.integrable (F := fun y => -(Z⁻¹ * (ft y * fderiv ℝ Wt y (Yt y))))
      (fun y v hv => by simp only [hWi' y v hv, hfi y v hv, hYi y v hv])
      ((continuous_const.mul (hf.continuous.mul (hcW.clm_apply hY.continuous))).neg)
  have e3' : (fun X => Z⁻¹ * Wt (configRep d N X) * (ft (configRep d N X) *
      fderiv ℝ Ut (configRep d N X) (Yt (configRep d N X)))) =ᵐ[volume]
      fun X => -(Z⁻¹ * (ft (configRep d N X) *
        fderiv ℝ Wt (configRep d N X) (Yt (configRep d N X)))) := by
    filter_upwards [e4] with X hX
    linear_combination (Z⁻¹ * ft (configRep d N X)) * hX
  refine ⟨I1, I2, I3'.congr e3'.symm, ?_⟩
  have hibp := torus_weighted_ibp hW hWi hf hfi hY hYi
  have hR : ∫ X, Z⁻¹ * Wt (configRep d N X) * (ft (configRep d N X) *
      (cdiv Yt (configRep d N X) - fderiv ℝ Ut (configRep d N X) (Yt (configRep d N X))))
      ∂(volume : Measure (Configuration d N)) =
      Z⁻¹ * ∫ X, ft (configRep d N X) * (Wt (configRep d N X) *
        ∑ k, (fderiv ℝ Yt (configRep d N X) (EuclideanSpace.single k 1)) k +
        fderiv ℝ Wt (configRep d N X) (Yt (configRep d N X))) ∂(volume : Measure _) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [e4] with X hX
    simp only [cdiv]
    linear_combination (-(Z⁻¹ * ft (configRep d N X))) * hX
  have hL : ∫ X, Z⁻¹ * Wt (configRep d N X) * fderiv ℝ ft (configRep d N X)
      (Yt (configRep d N X)) ∂(volume : Measure (Configuration d N)) =
      Z⁻¹ * ∫ X, Wt (configRep d N X) * fderiv ℝ ft (configRep d N X)
        (Yt (configRep d N X)) ∂(volume : Measure _) := by
    rw [← integral_const_mul]
    congr 1; funext X; ring
  rw [hL, hR, hibp]
  ring

end RieszPoincare.Providers.TorusIBP
