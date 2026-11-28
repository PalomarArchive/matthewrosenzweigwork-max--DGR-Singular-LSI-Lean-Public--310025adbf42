import RieszPoincare.Providers.BPFixed.FirstOrder
import RieszPoincare.Providers.Norm.Normalization

set_option autoImplicit false

/-!
# N1: the cylinder-weighted tagged first-order identity (E-64, LD-4)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3900–L3911

by parts with weight `f²G`).

`taggedCylIdentity`: for the BP law `P ∝ e^{∑ b(xᵢ) − βH_N}`, `Yᵢ = v(xᵢ − x₁)`, a `C¹` test `f`
with compact support and a `C¹` weight `G` with `G + c > 0` for some `c ≥ 0`,

`−E[f²G ∑ᵢ v(xᵢ−x₁)·∇b(xᵢ)] = E[f²G (∑ᵢ div v(xᵢ−x₁) − div v(0))] + 2E[fG D_Y f]
    + E[f² D_Y G] − E[f²G D_Y βH_N]`,


`BPFixed.taggedFirstOrderIdentity` to the test `f·√(G+c)` and subtract its instance at the test
`√c·f`; the extra term `E[f² D_Y G]` is the source's `O(1)` cylinder derivative (before division
by `N`).  No new integration by parts.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.LD4

open RieszPoincare.EuclidIBP RieszPoincare.Providers.BPFixed

variable {d N : ℕ}

/-- `X ↦ f X * g X` is integrable for `f` continuous with compact support and `g` continuous,
under a finite measure. -/
lemma integrable_mul_of_compact {P : Measure (ParticleConfig d N)} [IsFiniteMeasure P]
    {f g : ParticleConfig d N → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) : Integrable (fun X => f X * g X) P :=
  (hf.mul hg).integrable_of_hasCompactSupport hfc.mul_right

lemma continuous_inner_gradient_field {F : ParticleConfig d N → ℝ} (hF : ContDiff ℝ 1 F)
    {Y : ParticleConfig d N → ParticleConfig d N} (hY : Continuous Y) :
    Continuous fun X => inner ℝ (gradient F X) (Y X) := by
  simp only [inner_gradient_eq_fderiv]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply hY

lemma continuous_spatialDiv {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ 1 v) :
    Continuous (spatialDiv v) := by
  unfold spatialDiv
  refine continuous_finsetSum _ fun k _ => ?_
  exact (EuclideanSpace.proj k : OneParticle d →L[ℝ] ℝ).continuous.comp
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- **N1: the cylinder-weighted tagged first-order identity** (source L3900–L3911). -/
theorem taggedCylIdentity (hd : 0 < d) (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (b : OneParticle d → ℝ) (hb : ContDiff ℝ 1 b)
    (hb1 : ∫ x, Real.exp (b x) = 1)
    (v : OneParticle d → OneParticle d) (hv : ContDiff ℝ 1 v)
    (f : ParticleConfig d N → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (G : ParticleConfig d N → ℝ) (hG : ContDiff ℝ 1 G) {c : ℝ} (hc0 : 0 ≤ c)
    (hGc : ∀ X, 0 < G X + c) :
    let P := GibbsLaw (N := N) (ReferenceLaw (fun x => -b x) (fun _ => 1)) s coupling 0
    let wellY : ParticleConfig d N → ℝ := fun X =>
      ∑ i, inner ℝ (v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩))
        (gradient b (ParticlePosition X i))
    let pairY : ParticleConfig d N → ℝ := fun X =>
      inner ℝ (gradient (PairInteraction (N := N) s coupling 0) X) (tagField hN v X)
    let divY : ParticleConfig d N → ℝ := fun X =>
      ∑ i, spatialDiv v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩) - spatialDiv v 0
    Integrable (fun X => f X ^ 2 * G X * wellY X) P ∧
    Integrable (fun X => f X ^ 2 * G X * pairY X) P ∧
    -∫ X, f X ^ 2 * G X * wellY X ∂P
      = ∫ X, f X ^ 2 * G X * divY X ∂P
        + 2 * ∫ X, f X * G X * inner ℝ (gradient f X) (tagField hN v X) ∂P
        + ∫ X, f X ^ 2 * inner ℝ (gradient G X) (tagField hN v X) ∂P
        - ∫ X, f X ^ 2 * G X * pairY X ∂P := by
  intro P wellY pairY divY
  have : IsProbabilityMeasure P :=
    (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := N) hd hs hc b hb1).1
  -- the two tests
  set h : ParticleConfig d N → ℝ := fun X => Real.sqrt (G X + c) with hhdef
  have hGc' : ∀ X, G X + c ≠ 0 := fun X => (hGc X).ne'
  have hh : ContDiff ℝ 1 h := (hG.add contDiff_const).sqrt hGc'
  have hhsq : ∀ X, h X ^ 2 = G X + c := fun X => Real.sq_sqrt (hGc X).le
  have hhne : ∀ X, h X ≠ 0 := fun X => (Real.sqrt_pos.2 (hGc X)).ne'
  set f1 : ParticleConfig d N → ℝ := fun X => f X * h X with hf1def
  set f0 : ParticleConfig d N → ℝ := fun X => Real.sqrt c * f X with hf0def
  have hf1 : ContDiff ℝ 1 f1 := hf.mul hh
  have hf1c : HasCompactSupport f1 := hfc.mul_right
  have hf0 : ContDiff ℝ 1 f0 := contDiff_const.mul hf
  have hf0c : HasCompactSupport f0 := hfc.mul_left
  obtain ⟨A1, B1, E1⟩ := taggedFirstOrderIdentity hN hs hc b hb v hv f1 hf1 hf1c
  obtain ⟨A0, B0, E0⟩ := taggedFirstOrderIdentity hN hs hc b hb v hv f0 hf0 hf0c
  -- pointwise squares
  have hsq1 : ∀ X, f1 X ^ 2 = f X ^ 2 * G X + c * f X ^ 2 := by
    intro X; simp only [hf1def, mul_pow, hhsq]; ring
  have hsq0 : ∀ X, f0 X ^ 2 = c * f X ^ 2 := by
    intro X; simp only [hf0def, mul_pow, Real.sq_sqrt hc0]
  -- gradients
  set Y := tagField hN v with hYdef
  have hYc : Continuous Y := (contDiff_tagField hN hv).continuous
  have hgr1 : ∀ X, f1 X * inner ℝ (gradient f1 X) (Y X) =
      f X * G X * inner ℝ (gradient f X) (Y X) + c * (f X * inner ℝ (gradient f X) (Y X))
        + (1 / 2) * (f X ^ 2 * inner ℝ (gradient G X) (Y X)) := by
    intro X
    have hfd : DifferentiableAt ℝ f X := (hf.differentiable one_ne_zero) X
    have hGd : HasFDerivAt (fun y => G y + c) (fderiv ℝ G X) X :=
      ((hG.differentiable one_ne_zero) X).hasFDerivAt.add_const c
    have hhd : HasFDerivAt h ((1 / (2 * Real.sqrt (G X + c))) • fderiv ℝ G X) X :=
      hGd.sqrt (hGc' X)
    rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, inner_gradient_eq_fderiv,
      show f1 = fun y => f y * h y from rfl, fderiv_fun_mul hfd hhd.differentiableAt,
      hhd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have e1 : h X = Real.sqrt (G X + c) := rfl
    rw [← e1]
    have ea : h X * (1 / (2 * h X)) = 1 / 2 := by field_simp [hhne X]
    have eb : h X * h X = G X + c := by rw [← hhsq X]; ring
    linear_combination (f X ^ 2 * fderiv ℝ G X (Y X)) * ea + (f X * fderiv ℝ f X (Y X)) * eb
  have hgr0 : ∀ X, f0 X * inner ℝ (gradient f0 X) (Y X) =
      c * (f X * inner ℝ (gradient f X) (Y X)) := by
    intro X
    have hfd : DifferentiableAt ℝ f X := (hf.differentiable one_ne_zero) X
    rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv,
      show f0 = fun y => Real.sqrt c * f y from rfl, fderiv_const_mul hfd]
    simp only [smul_apply, smul_eq_mul]
    have := Real.mul_self_sqrt hc0
    calc Real.sqrt c * f X * (Real.sqrt c * fderiv ℝ f X (Y X))
        = (Real.sqrt c * Real.sqrt c) * (f X * fderiv ℝ f X (Y X)) := by ring
      _ = _ := by rw [this]
  -- integrability of the continuous compactly supported terms
  have hfC : Continuous f := hf.continuous
  have hGC : Continuous G := hG.continuous
  have hDC : Continuous divY := by
    refine (continuous_finsetSum _ fun i _ => (continuous_spatialDiv hv).comp ?_).sub
      continuous_const
    exact (RieszPoincare.WholeTail.contDiff_particlePosition i).continuous.sub
      (RieszPoincare.WholeTail.contDiff_particlePosition _).continuous
  have hIf : Continuous fun X => inner ℝ (gradient f X) (Y X) :=
    continuous_inner_gradient_field hf hYc
  have hIG : Continuous fun X => inner ℝ (gradient G X) (Y X) :=
    continuous_inner_gradient_field hG hYc
  have iD1 : Integrable (fun X => f X ^ 2 * G X * divY X) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hfC.mul (hGC.mul hDC))
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iD0 : Integrable (fun X => f X ^ 2 * divY X) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hfC.mul hDC)
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iG1 : Integrable (fun X => f X * G X * inner ℝ (gradient f X) (Y X)) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hGC.mul hIf)
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iG0 : Integrable (fun X => f X * inner ℝ (gradient f X) (Y X)) P :=
    integrable_mul_of_compact (P := P) hfC hfc hIf
  have iG2 : Integrable (fun X => f X ^ 2 * inner ℝ (gradient G X) (Y X)) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hfC.mul hIG)
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  -- the weighted well and pair terms as differences
  have ewell : ∀ X, f X ^ 2 * G X * wellY X = f1 X ^ 2 * wellY X - f0 X ^ 2 * wellY X := by
    intro X; rw [hsq1, hsq0]; ring
  have epair : ∀ X, f X ^ 2 * G X * pairY X = f1 X ^ 2 * pairY X - f0 X ^ 2 * pairY X := by
    intro X; rw [hsq1, hsq0]; ring
  have iW : Integrable (fun X => f X ^ 2 * G X * wellY X) P :=
    (A1.sub A0).congr (ae_of_all _ fun X => (ewell X).symm)
  have iP : Integrable (fun X => f X ^ 2 * G X * pairY X) P :=
    (B1.sub B0).congr (ae_of_all _ fun X => (epair X).symm)
  refine ⟨iW, iP, ?_⟩
  have IW : ∫ X, f X ^ 2 * G X * wellY X ∂P =
      ∫ X, f1 X ^ 2 * wellY X ∂P - ∫ X, f0 X ^ 2 * wellY X ∂P := by
    rw [← integral_sub A1 A0]; exact integral_congr_ae (ae_of_all _ ewell)
  have IP : ∫ X, f X ^ 2 * G X * pairY X ∂P =
      ∫ X, f1 X ^ 2 * pairY X ∂P - ∫ X, f0 X ^ 2 * pairY X ∂P := by
    rw [← integral_sub B1 B0]; exact integral_congr_ae (ae_of_all _ epair)
  have ID1 : ∫ X, f1 X ^ 2 * divY X ∂P =
      ∫ X, f X ^ 2 * G X * divY X ∂P + c * ∫ X, f X ^ 2 * divY X ∂P := by
    rw [← integral_const_mul, ← integral_add iD1 (iD0.const_mul c)]
    exact integral_congr_ae (ae_of_all _ fun X => by simp only [hsq1]; ring)
  have ID0 : ∫ X, f0 X ^ 2 * divY X ∂P = c * ∫ X, f X ^ 2 * divY X ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => by simp only [hsq0]; ring)
  have IG1 : ∫ X, f1 X * inner ℝ (gradient f1 X) (Y X) ∂P =
      ∫ X, f X * G X * inner ℝ (gradient f X) (Y X) ∂P
        + c * ∫ X, f X * inner ℝ (gradient f X) (Y X) ∂P
        + (1 / 2) * ∫ X, f X ^ 2 * inner ℝ (gradient G X) (Y X) ∂P := by
    calc ∫ X, f1 X * inner ℝ (gradient f1 X) (Y X) ∂P
        = ∫ X, ((f X * G X * inner ℝ (gradient f X) (Y X)
            + c * (f X * inner ℝ (gradient f X) (Y X)))
            + (1 / 2) * (f X ^ 2 * inner ℝ (gradient G X) (Y X))) ∂P :=
          integral_congr_ae (ae_of_all _ hgr1)
      _ = ∫ X, (f X * G X * inner ℝ (gradient f X) (Y X)
            + c * (f X * inner ℝ (gradient f X) (Y X))) ∂P
          + ∫ X, (1 / 2) * (f X ^ 2 * inner ℝ (gradient G X) (Y X)) ∂P :=
          integral_add (iG1.add (iG0.const_mul c)) (iG2.const_mul _)
      _ = _ := by
          rw [integral_add iG1 (iG0.const_mul c), integral_const_mul, integral_const_mul]
  have IG0 : ∫ X, f0 X * inner ℝ (gradient f0 X) (Y X) ∂P =
      c * ∫ X, f X * inner ℝ (gradient f X) (Y X) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hgr0)
  have E1' := E1
  have E0' := E0
  simp only [] at E1' E0'
  change -∫ X, f1 X ^ 2 * wellY X ∂P = ∫ X, f1 X ^ 2 * divY X ∂P
      + 2 * ∫ X, f1 X * inner ℝ (gradient f1 X) (Y X) ∂P - ∫ X, f1 X ^ 2 * pairY X ∂P at E1'
  change -∫ X, f0 X ^ 2 * wellY X ∂P = ∫ X, f0 X ^ 2 * divY X ∂P
      + 2 * ∫ X, f0 X * inner ℝ (gradient f0 X) (Y X) ∂P - ∫ X, f0 X ^ 2 * pairY X ∂P at E0'
  rw [IW, IP]
  linarith [E1', E0', ID1, IG1, ID0, IG0]

end RieszPoincare.Providers.LD4
