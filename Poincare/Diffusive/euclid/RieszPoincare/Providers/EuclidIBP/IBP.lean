import RieszPoincare.Providers.EuclidIBP.GibbsDensity

/-!
# General-field first-order integration by parts for the singular Euclidean Gibbs law

`gibbs_ibp_general_field`: for `s > 0`, `coupling ≥ 0`, `N > 0`, `V ∈ C¹`, a `C¹` compactly
supported test `f` and a `C¹` configuration vector field `Y`,

  `∫ ⟪∇f, Y⟫ dP = -∫ f (div Y - ⟪∇U, Y⟫) dP`,  `U = Σ_i V(x_i) + H_N`,

with all three integrands `P`-integrable (proved, not assumed).

Proof route (deviation from the source's collision cutoff, L369–L386): `P` has a `C¹` density
`ρ` against Haar measure, *including across collisions* (the pair factor `exp(-a|z|^{-s})` is
`C¹` and flat at `z = 0`), and `Dρ = -ρ DU` everywhere.  The singular term
`ρ ⟪∇U, Y⟫ f = -⟪∇ρ, Y⟫ f` is therefore continuous with compact support, and the identity is plain
Euclidean integration by parts against `ρ`.
-/

open MeasureTheory Measure Filter Topology

namespace RieszPoincare.EuclidIBP

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

lemma clm_apply_eq_sum (L : E →L[ℝ] ℝ) (v : E) :
    L v = ∑ k, v k * L (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  simp [_root_.map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

omit [DecidableEq ι] in
lemma integrable_of_vanish {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {f g : E → ℝ}
    (hfc : HasCompactSupport f) (hg : Continuous g)
    (hvan : ∀ X, X ∉ tsupport f → g X = 0) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport
    (hfc.mono' fun X hX => by_contra fun h => hX (hvan X h))

omit [Fintype ι] [DecidableEq ι] in
lemma fderiv_eq_zero_of_notMem_tsupport {f : E → ℝ} {X : E} (hX : X ∉ tsupport f) :
    fderiv ℝ f X = 0 := by
  by_contra h
  exact hX (support_fderiv_subset (𝕜 := ℝ) h)

/-- Weighted Euclidean integration by parts for a general `C¹` field. -/
theorem weighted_ibp {μ : Measure E} [μ.IsAddHaarMeasure] {ρ f : E → ℝ} {Y : E → E}
    (hρ : ContDiff ℝ 1 ρ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hY : ContDiff ℝ 1 Y) :
    ∫ X, ρ X * fderiv ℝ f X (Y X) ∂μ =
      -∫ X, f X * (ρ X * ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k +
        fderiv ℝ ρ X (Y X)) ∂μ := by
  set e : ι → E := fun k => EuclideanSpace.single k 1 with he
  have hYk : ∀ k, ContDiff ℝ 1 (fun X => Y X k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hY
  have hg : ∀ k, ContDiff ℝ 1 (fun X => ρ X * Y X k) := fun k => hρ.mul (hYk k)
  have hgder : ∀ k X, fderiv ℝ (fun X => ρ X * Y X k) X (e k) =
      fderiv ℝ ρ X (e k) * Y X k + ρ X * (fderiv ℝ Y X (e k)) k := by
    intro k X
    have hYX : HasFDerivAt (fun X => Y X k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ Y X)) X :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp X
        ((hY.differentiable one_ne_zero X).hasFDerivAt)
    have hm : HasFDerivAt (fun X => ρ X * Y X k)
        (ρ X • (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ Y X) +
          Y X k • fderiv ℝ ρ X) X :=
      ((hρ.differentiable one_ne_zero) X).hasFDerivAt.mul hYX
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    simp only [EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcρ : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  have hcY : Continuous (fderiv ℝ Y) := hY.continuous_fderiv one_ne_zero
  have hcg : ∀ k, Continuous (fderiv ℝ (fun X => ρ X * Y X k)) := fun k =>
    (hg k).continuous_fderiv one_ne_zero
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  -- per-coordinate integration by parts
  have hk : ∀ k, ∫ X, fderiv ℝ f X (e k) * (ρ X * Y X k) ∂μ =
      -∫ X, f X * (fderiv ℝ ρ X (e k) * Y X k + ρ X * (fderiv ℝ Y X (e k)) k) ∂μ := by
    intro k
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := f)
      (g := fun X => ρ X * Y X k) (v := e k)
      (integrable_of_vanish hfc ((hcf.clm_apply continuous_const).mul
        ((hg k).continuous)) fun X hX => by
          simp [fderiv_eq_zero_of_notMem_tsupport hX])
      (integrable_of_vanish hfc (hf.continuous.mul ((hcg k).clm_apply continuous_const))
        fun X hX => by simp [hfz X hX])
      (integrable_of_vanish hfc (hf.continuous.mul (hg k).continuous)
        fun X hX => by simp [hfz X hX])
      (fun X _ => hf.differentiable one_ne_zero X)
      (fun X _ => (hg k).differentiable one_ne_zero X)
    simp only [hgder] at h
    rw [h, neg_neg]
  have hint : ∀ k, Integrable (fun X => fderiv ℝ f X (e k) * (ρ X * Y X k)) μ := fun k =>
    integrable_of_vanish hfc ((hcf.clm_apply continuous_const).mul ((hg k).continuous))
      fun X hX => by simp [fderiv_eq_zero_of_notMem_tsupport hX]
  have hint' : ∀ k, Integrable (fun X =>
      f X * (fderiv ℝ ρ X (e k) * Y X k + ρ X * (fderiv ℝ Y X (e k)) k)) μ := fun k =>
    integrable_of_vanish hfc (hf.continuous.mul
      (((hcρ.clm_apply continuous_const).mul (hYk k).continuous).add
        (hρ.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
          (hcY.clm_apply continuous_const)))))
      fun X hX => by simp [hfz X hX]
  calc ∫ X, ρ X * fderiv ℝ f X (Y X) ∂μ
      = ∫ X, ∑ k, fderiv ℝ f X (e k) * (ρ X * Y X k) ∂μ := by
        congr 1; funext X
        rw [clm_apply_eq_sum (fderiv ℝ f X) (Y X), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∫ X, fderiv ℝ f X (e k) * (ρ X * Y X k) ∂μ :=
        integral_finsetSum _ fun k _ => hint k
    _ = ∑ k, -∫ X, f X * (fderiv ℝ ρ X (e k) * Y X k + ρ X * (fderiv ℝ Y X (e k)) k) ∂μ :=
        Finset.sum_congr rfl fun k _ => hk k
    _ = -∫ X, ∑ k, f X * (fderiv ℝ ρ X (e k) * Y X k + ρ X * (fderiv ℝ Y X (e k)) k) ∂μ := by
        rw [integral_finsetSum _ fun k _ => hint' k, Finset.sum_neg_distrib]
    _ = -∫ X, f X * (ρ X * ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k +
          fderiv ℝ ρ X (Y X)) ∂μ := by
        congr 2; funext X
        rw [clm_apply_eq_sum (fderiv ℝ ρ X) (Y X), Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [he]; ring

end Generic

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

lemma inner_gradient_eq_fderiv {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ)
    (X v : EuclideanSpace ℝ ι) : inner ℝ (gradient f X) v = fderiv ℝ f X v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- **General-field first-order IBP for the singular Euclidean Gibbs law.**
All three integrands are proved `P`-integrable. -/
theorem gibbs_ibp_general_field {d N : ℕ} (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 1 V)
    (f : ParticleConfig d N → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (Y : ParticleConfig d N → ParticleConfig d N) (hY : ContDiff ℝ 1 Y) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U : ParticleConfig d N → ℝ := fun X =>
      ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X
    let divY : ParticleConfig d N → ℝ := fun X =>
      ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k
    Integrable (fun X => inner ℝ (gradient f X) (Y X)) P ∧
    Integrable (fun X => f X * divY X) P ∧
    Integrable (fun X => f X * inner ℝ (gradient U X) (Y X)) P ∧
    ∫ X, inner ℝ (gradient f X) (Y X) ∂P =
      -∫ X, f X * (divY X - inner ℝ (gradient U X) (Y X)) ∂P := by
  intro P U divY
  set ρ := gibbsDensity d N V s coupling with hρdef
  have hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X) :=
    gibbsLaw_eq_withDensity V hV.continuous hs hc hN
  have hU : U = gibbsEnergy d N V s coupling := rfl
  have hρ : ContDiff ℝ 1 ρ := contDiff_gibbsDensity hV hs hc hN
  have hρ0 : ∀ X, 0 ≤ ρ X := gibbsDensity_nonneg V s coupling
  have hρm : Measurable ρ := hρ.continuous.measurable
  have hkey : ∀ X, fderiv ℝ ρ X (Y X) = -(ρ X * fderiv ℝ U X (Y X)) := by
    intro X
    rw [hρdef, fderiv_gibbsDensity hV s coupling X, hU]
    simp [neg_smul]
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcρ : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  have hcY : Continuous (fderiv ℝ Y) := hY.continuous_fderiv one_ne_zero
  have hcdiv : Continuous divY := continuous_finsetSum _ fun k _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hcY.clm_apply continuous_const)
  simp only [inner_gradient_eq_fderiv]
  rw [hP, integrable_withDensity_ofReal hρm hρ0, integrable_withDensity_ofReal hρm hρ0,
    integrable_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0,
    integral_withDensity_ofReal hρm hρ0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact integrable_of_vanish hfc (hρ.continuous.mul (hcf.clm_apply hY.continuous))
      fun X hX => by simp [fderiv_eq_zero_of_notMem_tsupport hX]
  · exact integrable_of_vanish hfc (hρ.continuous.mul (hf.continuous.mul hcdiv))
      fun X hX => by simp [hfz X hX]
  · have : (fun X => ρ X * (f X * fderiv ℝ U X (Y X))) = fun X => -(f X * fderiv ℝ ρ X (Y X)) := by
      funext X; rw [hkey]; ring
    rw [this]
    exact (integrable_of_vanish hfc (hf.continuous.mul (hcρ.clm_apply hY.continuous))
      fun X hX => by simp [hfz X hX]).neg
  · rw [weighted_ibp hρ hf hfc hY]
    congr 2; funext X
    rw [hkey]
    ring

end RieszPoincare.EuclidIBP
