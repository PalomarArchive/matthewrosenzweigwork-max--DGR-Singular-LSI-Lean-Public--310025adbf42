import RieszPoincare.Providers.EuclidIBP.Corollaries
import RieszPoincare.Providers.WholeTail.SoftmaxField

/-!
# `prop:whole-tail#outward-drift-ibp` — the integration-by-parts identity


*configuration* field against the singular Gibbs law).  Closed here from the audited
`RieszPoincare.EuclidIBP.gibbs_ibp_general_field` (any `C¹` configuration field).

For `P` the Euclidean Gibbs law, `U = ∑ᵢ V(xᵢ) + βH_N`, a `C¹` test `f` of compact support
and a `C¹` configuration field `Y`:
`E[f² ∑ᵢ Yᵢ·∇V(xᵢ)] = E[f² div Y] + 2 E[f D_Y f] − E[f² D_Y βH_N]`,
with `D_Y βH_N = ⟨∇(βH_N), Y⟩` (defined off the `P`-null collision set).
`outwardDriftIbp` specialises to the softmax field `Yᵢ = pᵢ ∇R(xᵢ)`.
-/

open MeasureTheory Measure Filter Topology
open RieszPoincare.EuclidIBP

namespace RieszPoincare.WholeTail

variable {d N : ℕ}

lemma fderiv_sum_V_apply {V : OneParticle d → ℝ} (hV : Differentiable ℝ V)
    (X v : ParticleConfig d N) :
    fderiv ℝ (fun X : ParticleConfig d N => ∑ i, V (ParticlePosition X i)) X v
      = ∑ i, inner ℝ (ParticlePosition v i) (gradient V (ParticlePosition X i)) := by
  have hd : ∀ i, DifferentiableAt ℝ (fun X : ParticleConfig d N => V (ParticlePosition X i)) X :=
    fun i => (hV _).comp X (posCLM d N i).differentiableAt
  rw [fderiv_fun_sum fun i _ => hd i, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp : (fun X : ParticleConfig d N => V (ParticlePosition X i)) = V ∘ posCLM d N i := rfl
  rw [hcomp, fderiv_comp X (hV _) (posCLM d N i).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, real_inner_comm, inner_gradient_eq_fderiv]
  rfl

/-- Off collisions (or at `coupling = 0`), `⟨∇U, Y⟩ = ∑ᵢ Yᵢ·∇V(xᵢ) + ⟨∇(βH_N), Y⟩`. -/
lemma inner_gradient_energy_split {V : OneParticle d → ℝ} (hV : Differentiable ℝ V)
    {s coupling : ℝ} {X : ParticleConfig d N} (hX : coupling = 0 ∨ X ∉ CollisionSet d N)
    (v : ParticleConfig d N) :
    inner ℝ (gradient (fun X : ParticleConfig d N =>
        ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X) X) v
      = ∑ i, inner ℝ (ParticlePosition v i) (gradient V (ParticlePosition X i))
        + inner ℝ (gradient (PairInteraction (N := N) s coupling 0) X) v := by
  have hVsum : DifferentiableAt ℝ
      (fun X : ParticleConfig d N => ∑ i, V (ParticlePosition X i)) X :=
    DifferentiableAt.fun_sum fun i _ => (hV _).comp X (posCLM d N i).differentiableAt
  have hU := differentiableAt_gibbsEnergy (d := d) (N := N) hV s coupling hX
  have hpair : DifferentiableAt ℝ (PairInteraction (N := N) s coupling 0) X := by
    have : PairInteraction (N := N) s coupling 0 = fun X =>
        gibbsEnergy d N V s coupling X - ∑ i, V (ParticlePosition X i) := by
      funext X; simp [gibbsEnergy]
    rw [this]; exact hU.sub hVsum
  rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, fderiv_fun_add hVsum hpair,
    ContinuousLinearMap.add_apply, fderiv_sum_V_apply hV]

/-- **Outward-drift integration by parts for a general `C¹` configuration field** (the
identity of `prop:whole-tail#outward-drift-ibp`, source L2180–L2183), with integrability of
the well and interaction terms. -/
theorem outwardDrift_ibp_general (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 1 V)
    (f : ParticleConfig d N → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (Y : ParticleConfig d N → ParticleConfig d N) (hY : ContDiff ℝ 1 Y) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let divY : ParticleConfig d N → ℝ := fun X =>
      ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k
    let wellY : ParticleConfig d N → ℝ := fun X =>
      ∑ i, inner ℝ (ParticlePosition (Y X) i) (gradient V (ParticlePosition X i))
    let pairY : ParticleConfig d N → ℝ := fun X =>
      inner ℝ (gradient (PairInteraction (N := N) s coupling 0) X) (Y X)
    Integrable (fun X => f X ^ 2 * wellY X) P ∧
    Integrable (fun X => f X ^ 2 * pairY X) P ∧
    ∫ X, f X ^ 2 * wellY X ∂P
      = ∫ X, f X ^ 2 * divY X ∂P + 2 * ∫ X, f X * inner ℝ (gradient f X) (Y X) ∂P
        - ∫ X, f X ^ 2 * pairY X ∂P := by
  intro P divY wellY pairY
  have hV1 : Differentiable ℝ V := hV.differentiable one_ne_zero
  -- the test `f²`
  have hf2 : ContDiff ℝ 1 (fun X => f X * f X) := hf.mul hf
  have hf2c : HasCompactSupport (fun X => f X * f X) := hfc.mul_left
  obtain ⟨hI1, hI2, hI3, hIBP⟩ :=
    gibbs_ibp_general_field hN hs hc V hV (fun X => f X * f X) hf2 hf2c Y hY
  simp only at hI1 hI2 hI3 hIBP
  -- gradient of `f²`
  have hgrad : ∀ X, inner ℝ (gradient (fun X => f X * f X) X) (Y X)
      = 2 * (f X * inner ℝ (gradient f X) (Y X)) := by
    intro X
    have hfd : DifferentiableAt ℝ f X := (hf.differentiable one_ne_zero) X
    rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, fderiv_fun_mul hfd hfd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  -- a.e. splitting of `⟨∇U, Y⟩`
  have hsplit : ∀ᵐ X ∂P, inner ℝ (gradient (fun X : ParticleConfig d N =>
        ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X) X) (Y X)
      = wellY X + pairY X := by
    rcases hc.eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun X => by
        rw [inner_gradient_energy_split hV1 (Or.inl h0.symm)]
    · have hnull : P (CollisionSet d N) = 0 :=
        gibbsLaw_collisionSet_eq_zero hN hs hpos V hV.continuous
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with X hX
      rw [inner_gradient_energy_split hV1 (Or.inr hX)]
  -- integrability of the well term
  have hwell : Integrable (fun X => f X ^ 2 * wellY X) P := by
    have hP : P = (configHaar d N).withDensity
        fun X => ENNReal.ofReal (gibbsDensity d N V s coupling X) :=
      gibbsLaw_eq_withDensity V hV.continuous hs hc hN
    have hρ : ContDiff ℝ 1 (gibbsDensity d N V s coupling) := contDiff_gibbsDensity hV hs hc hN
    have hρ0 := gibbsDensity_nonneg (d := d) (N := N) V s coupling
    rw [hP, integrable_withDensity_ofReal hρ.continuous.measurable hρ0]
    have hgV : Continuous (gradient V) := by
      have : gradient V = fun x => (InnerProductSpace.toDual ℝ (OneParticle d)).symm
          (fderiv ℝ V x) := rfl
      rw [this]
      exact (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.comp
        (hV.continuous_fderiv one_ne_zero)
    have hcw : Continuous wellY := continuous_finsetSum _ fun i _ =>
      ((posCLM d N i).continuous.comp hY.continuous).inner
        (hgV.comp (posCLM d N i).continuous)
    exact integrable_of_vanish hfc (hρ.continuous.mul ((hf.continuous.pow 2).mul hcw))
      fun X hX => by simp [image_eq_zero_of_notMem_tsupport hX]
  -- integrability of the pair term
  have hpairI : Integrable (fun X => f X ^ 2 * pairY X) P := by
    have h3 : Integrable (fun X => f X * f X * inner ℝ (gradient (fun X : ParticleConfig d N =>
        ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X) X) (Y X)
        - f X ^ 2 * wellY X) P := hI3.sub hwell
    refine h3.congr ?_
    filter_upwards [hsplit] with X hX
    rw [hX]; ring
  refine ⟨hwell, hpairI, ?_⟩
  -- assemble
  have hL : ∫ X, inner ℝ (gradient (fun X => f X * f X) X) (Y X) ∂P
      = 2 * ∫ X, f X * inner ℝ (gradient f X) (Y X) ∂P := by
    simp_rw [hgrad]; rw [integral_const_mul]
  have hR : ∫ X, f X * f X * (divY X - inner ℝ (gradient (fun X : ParticleConfig d N =>
        ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X) X) (Y X)) ∂P
      = ∫ X, f X ^ 2 * divY X ∂P - ∫ X, f X ^ 2 * wellY X ∂P
        - ∫ X, f X ^ 2 * pairY X ∂P := by
    have hI2' : Integrable (fun X => f X ^ 2 * divY X) P := by
      refine hI2.congr (Eventually.of_forall fun X => ?_)
      simp only [divY, sq]
    have hI4 : Integrable (fun X => f X ^ 2 * divY X - f X ^ 2 * wellY X) P := hI2'.sub hwell
    rw [← integral_sub hI2' hwell, ← integral_sub hI4 hpairI]
    refine integral_congr_ae ?_
    filter_upwards [hsplit] with X hX
    rw [hX]; ring
  rw [hL, hR] at hIBP
  linarith

/-- **`prop:whole-tail#outward-drift-ibp`** (identity part): the outward integration by parts
with the softmax field `Yᵢ = pᵢ ∇R(xᵢ)`, `0 ≤ coupling` (so `β = 0` is included). -/
theorem outwardDriftIbp (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 1 V)
    (f : ParticleConfig d N → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (a : ℝ) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let Y : ParticleConfig d N → ParticleConfig d N := softmaxField a
    let divY : ParticleConfig d N → ℝ := fun X =>
      ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k
    let wellY : ParticleConfig d N → ℝ := fun X =>
      ∑ i, inner ℝ (ParticlePosition (Y X) i) (gradient V (ParticlePosition X i))
    let pairY : ParticleConfig d N → ℝ := fun X =>
      inner ℝ (gradient (PairInteraction (N := N) s coupling 0) X) (Y X)
    Integrable (fun X => f X ^ 2 * wellY X) P ∧
    Integrable (fun X => f X ^ 2 * pairY X) P ∧
    ∫ X, f X ^ 2 * wellY X ∂P
      = ∫ X, f X ^ 2 * divY X ∂P + 2 * ∫ X, f X * inner ℝ (gradient f X) (Y X) ∂P
        - ∫ X, f X ^ 2 * pairY X ∂P :=
  outwardDrift_ibp_general hN hs hc V hV f hf hfc _
    ((contDiff_softmaxField hN a).of_le (by norm_cast))

end RieszPoincare.WholeTail
