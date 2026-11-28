import RieszPoincare.Providers.BPFixed.Steps
import RieszPoincare.Providers.WholeTail.OutwardDriftIbp

set_option autoImplicit false

/-!

`thm:boundedprofile#tagged-first-order-equation`) (E-46)

The source applies the first-order identity `eq:first` to the configuration-dependent field
`Yᵢ(X) = v(xᵢ − x₁)` and computes `div_X Y = ∑_{i≠1} div v(xᵢ − x₁) = N⟨μ̃_N, div v⟩ − div v(0)`
(L3889–L3894).  `eq:first` is stated in the source only for common-deformation fields; the gap is
closed here with the audited general-field integration by parts


`P ∝ e^{∑ b(xᵢ) − βH_N}` of `thm:boundedprofile` (`V = −b`), `b ∈ C¹`, `v ∈ C¹`, `f ∈ C¹` with
compact support,

`−E[f² ∑ᵢ v(xᵢ−x₁)·∇b(xᵢ)] = E[f² (∑ᵢ div v(xᵢ−x₁) − div v(0))] + 2E[f D_Y f] − E[f² D_Y βH_N]`,

with `D_Y βH_N = ⟨∇(βH_N), Y⟩` (defined off the `P`-null collision set), and both the well and the
interaction terms integrable.  The tag is label `0`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.BPFixed

open RieszPoincare.EuclidIBP

variable {d N : ℕ}

/-- The divergence `div v = ∑ₖ ∂ₖ vₖ` of a spatial vector field. -/
noncomputable def spatialDiv (v : OneParticle d → OneParticle d) (x : OneParticle d) : ℝ :=
  ∑ k : Fin d, (fderiv ℝ v x (EuclideanSpace.single k 1)) k

/-- The tagged field `Yᵢ(X) = v(xᵢ − x₁)` (tag = label `0`). -/
noncomputable def tagField (hN : 0 < N) (v : OneParticle d → OneParticle d)
    (X : ParticleConfig d N) : ParticleConfig d N :=
  WithLp.toLp 2 fun ik : Fin N × Fin d =>
    v (ParticlePosition X ik.1 - ParticlePosition X ⟨0, hN⟩) ik.2

theorem tagField_apply (hN : 0 < N) (v : OneParticle d → OneParticle d)
    (X : ParticleConfig d N) (ik : Fin N × Fin d) :
    tagField hN v X ik = v (ParticlePosition X ik.1 - ParticlePosition X ⟨0, hN⟩) ik.2 := rfl

theorem particlePosition_tagField (hN : 0 < N) (v : OneParticle d → OneParticle d)
    (X : ParticleConfig d N) (i : Fin N) :
    ParticlePosition (tagField hN v X) i =
      v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩) := by
  ext k; simp [ParticlePosition, tagField]

/-- The relative-position map `X ↦ xᵢ − x₁` as a continuous linear map. -/
noncomputable def relCLM (hN : 0 < N) (i : Fin N) : ParticleConfig d N →L[ℝ] OneParticle d :=
  posCLM d N i - posCLM d N ⟨0, hN⟩

theorem relCLM_apply (hN : 0 < N) (i : Fin N) (X : ParticleConfig d N) :
    relCLM hN i X = ParticlePosition X i - ParticlePosition X ⟨0, hN⟩ := rfl

theorem contDiff_tagField (hN : 0 < N) {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ 1 v) : ContDiff ℝ 1 (tagField hN v) := by
  unfold tagField
  refine contDiff_piLp' 2 fun ik => ?_
  have : ContDiff ℝ 1 fun X : ParticleConfig d N => v (relCLM hN ik.1 X) :=
    hv.comp (relCLM hN ik.1).contDiff
  exact (contDiff_piLp_apply 2 (i := ik.2)).comp this

/-- Component of the derivative of the tagged field. -/
theorem fderiv_tagField_apply (hN : 0 < N) {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ 1 v) (X w : ParticleConfig d N) (ik : Fin N × Fin d) :
    (fderiv ℝ (tagField hN v) X w) ik =
      (fderiv ℝ v (relCLM hN ik.1 X) (relCLM hN ik.1 w)) ik.2 := by
  have hY : Differentiable ℝ (tagField hN v) :=
    (contDiff_tagField hN hv).differentiable one_ne_zero
  have hv1 : Differentiable ℝ v := hv.differentiable one_ne_zero
  have h1 := ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N × Fin d => ℝ) ik).hasFDerivAt
    (x := tagField hN v X)).comp X (hY X).hasFDerivAt
  have h2 := ((EuclideanSpace.proj ik.2 : OneParticle d →L[ℝ] ℝ).hasFDerivAt
    (x := v (relCLM hN ik.1 X))).comp X
      ((hv1 (relCLM hN ik.1 X)).hasFDerivAt.comp X (relCLM hN ik.1).hasFDerivAt)
  have e : (⇑(PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N × Fin d => ℝ) ik) ∘ tagField hN v) =
      ⇑(EuclideanSpace.proj ik.2 : OneParticle d →L[ℝ] ℝ) ∘ v ∘ ⇑(relCLM hN ik.1) := rfl
  rw [e] at h1
  have := congrArg (fun L : ParticleConfig d N →L[ℝ] ℝ => L w) (h1.unique h2)
  simpa using this

theorem particlePosition_single (i l : Fin N) (k : Fin d) :
    ParticlePosition (EuclideanSpace.single (i, k) (1 : ℝ) : ParticleConfig d N) l =
      if l = i then EuclideanSpace.single k (1 : ℝ) else 0 := by
  ext m
  by_cases hl : l = i
  · subst hl; simp [ParticlePosition]
  · simp [ParticlePosition, hl]

/-- `div_X Y = ∑ᵢ div v(xᵢ − x₁) − div v(0)` (source L3889–L3894). -/
theorem div_tagField (hN : 0 < N) {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ 1 v)
    (X : ParticleConfig d N) :
    ∑ ik : Fin N × Fin d, (fderiv ℝ (tagField hN v) X (EuclideanSpace.single ik 1)) ik =
      ∑ i : Fin N, spatialDiv v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩) -
        spatialDiv v 0 := by
  have hterm : ∀ i : Fin N, ∑ k : Fin d,
      (fderiv ℝ (tagField hN v) X (EuclideanSpace.single (i, k) 1)) (i, k) =
      if i = ⟨0, hN⟩ then 0
      else spatialDiv v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩) := by
    intro i
    simp only [fderiv_tagField_apply hN hv, relCLM_apply, particlePosition_single]
    by_cases hi : i = ⟨0, hN⟩
    · subst hi; simp
    · simp [hi, Ne.symm hi, spatialDiv]
  rw [Fintype.sum_prod_type]
  simp only [hterm]
  set i₀ : Fin N := ⟨0, hN⟩
  set D : Fin N → ℝ := fun i => spatialDiv v (ParticlePosition X i - ParticlePosition X i₀)
  have hsplit : ∀ i, D i = (if i = i₀ then 0 else D i) + (if i = i₀ then D i₀ else 0) := by
    intro i; by_cases h : i = i₀ <;> simp [h]
  have hsum : ∑ i, D i = ∑ i, (if i = i₀ then 0 else D i) + D i₀ := by
    conv_lhs => rw [Finset.sum_congr rfl fun i _ => hsplit i]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ (fun _ => D i₀)]
    simp
  have hD0 : D i₀ = spatialDiv v 0 := by simp [D]
  show ∑ i, (if i = i₀ then 0 else D i) = ∑ i, D i - spatialDiv v 0
  rw [hsum, hD0]; ring

theorem gradient_neg_fun {b : OneParticle d → ℝ} (x : OneParticle d) :
    gradient (fun y => -b y) x = -gradient b x := by
  unfold gradient
  rw [show (fun y => -b y) = -b from rfl, fderiv_neg, map_neg]

/--
`thm:boundedprofile#tagged-first-order-equation` for the finite-`N` identity): general-field
integration by parts for `Yᵢ = v(xᵢ − x₁)` under the law `P ∝ e^{∑ b(xᵢ) − βH_N}`. -/
theorem taggedFirstOrderIdentity (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (b : OneParticle d → ℝ) (hb : ContDiff ℝ 1 b)
    (v : OneParticle d → OneParticle d) (hv : ContDiff ℝ 1 v)
    (f : ParticleConfig d N → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    let P := GibbsLaw (N := N) (ReferenceLaw (fun x => -b x) (fun _ => 1)) s coupling 0
    let wellY : ParticleConfig d N → ℝ := fun X =>
      ∑ i, inner ℝ (v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩))
        (gradient b (ParticlePosition X i))
    let pairY : ParticleConfig d N → ℝ := fun X =>
      inner ℝ (gradient (PairInteraction (N := N) s coupling 0) X) (tagField hN v X)
    Integrable (fun X => f X ^ 2 * wellY X) P ∧
    Integrable (fun X => f X ^ 2 * pairY X) P ∧
    -∫ X, f X ^ 2 * wellY X ∂P
      = ∫ X, f X ^ 2 * (∑ i, spatialDiv v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩)
            - spatialDiv v 0) ∂P
        + 2 * ∫ X, f X * inner ℝ (gradient f X) (tagField hN v X) ∂P
        - ∫ X, f X ^ 2 * pairY X ∂P := by
  intro P wellY pairY
  obtain ⟨h1, h2, h3⟩ := RieszPoincare.WholeTail.outwardDrift_ibp_general hN hs hc
    (fun x => -b x) hb.neg f hf hfc (tagField hN v) (contDiff_tagField hN hv)
  have hwell : ∀ X : ParticleConfig d N,
      ∑ i, inner ℝ (ParticlePosition (tagField hN v X) i)
        (gradient (fun x => -b x) (ParticlePosition X i)) = -wellY X := by
    intro X
    simp only [wellY, particlePosition_tagField, gradient_neg_fun, inner_neg_right,
      Finset.sum_neg_distrib]
  simp only [hwell, div_tagField hN hv] at h1 h3
  refine ⟨?_, h2, ?_⟩
  · simpa using h1.neg
  · rw [← h3]
    simp only [mul_neg, integral_neg]
    rfl

end RieszPoincare.Providers.BPFixed
