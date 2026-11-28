import RieszPoincare.Providers.PConfining.FiniteGen
import RieszPoincare.Providers.WholeTail.WholeTailReduction

set_option autoImplicit false

/-!
# Generic background integration by parts (`eq:eu-background-ibp`, source L3402–L3418)


**arbitrary** `C¹` scalar covariance `γ`, an arbitrary `C²` background `b` (written `w`), the
field `Z = γ∇b` and an arbitrary `C¹` compactly supported test `F`, integrated against the
Euclidean Gibbs law of `V = V₀ − b` (any `C¹` `V₀`):

`E[F² ∑ᵢ (γΔb + ½∇γ·∇b)(xᵢ)] = E[F² ∑ᵢ Zᵢ·∇(V₀ − b)(xᵢ)] − 2E[F ⟨∇F, Y⟩]
    + E[F² ⟨∇(βH), Y⟩] − ½ E[F² ∑ᵢ ∇γ·∇b(xᵢ)]`,  `Y = (Z(xᵢ))ᵢ`.

(`gbg_identity`.)  The left integrand `γΔb + ½∇γ·∇b` is the source's per-particle
`∑_v D_v² b` for a family with covariance `γI` and acceleration `½∇γ` (L3404–L3408).  No bound
on `D²b` is used: `D²b` enters only pointwise, through `odiv_gField`.

**Copy-adaptation.**  `odiv_gField`, `gField_eq_sum`, `contDiff_gField` are copy-adapted from
`odiv_bgField`, `bgField_eq_sum`, `contDiff_bgField` of the integrated
`Providers/PConfining/Background.lean` (sha256
cc04a34275366132b8e48ca50f91f0d4130e7e701b398fec39da05fc9db6a3f5), and `gbg_identity` from
`bg_identity` of `Providers/PConfining/Weighted.lean` (sha256
67826a33d3592a11a176091278bef3c778752e2130f9ea7f81d27f5be4042daa).  Substitutions:
`envH n a x ^ 2` ↦ `γ x` (`contDiff_envH`-power ↦ the hypothesis `ContDiff ℝ 1 γ`);
`2 * (envH n a x * fderiv (envH n a) x v)` ↦ `fderiv γ x v`; `bgField n a w` ↦ `gField γ w`;
`wellPt n a w` ↦ `gSecond γ w` (so the correction is `½∇γ·∇b` rather than `h∇h·∇b`);
`testF n N a f` (with `f` `C^∞`) ↦ an arbitrary `C¹` compactly supported `F`;
`SmoothBackground` ↦ `ContDiff ℝ 2 w`; `ContDiff ℝ ∞ V₀` ↦ `ContDiff ℝ 1 V₀`; integrability
side conditions are taken from the compact support of `F` instead of that of `f`.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.BgIbp

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.PConfining

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-! ### One-particle objects -/

/-- The background field `Z = γ∇b`. -/
noncomputable def gField (γ w : (E n) → ℝ) (x : E n) : E n := γ x • gradient w x

/-- The Laplacian `Δb = ∑ⱼ ∂ⱼ²b`. -/
noncomputable def lap (w : (E n) → ℝ) (x : E n) : ℝ :=
  ∑ j, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)

/-- The acceleration pairing `∇γ·∇b`. -/
noncomputable def gAccel (γ w : (E n) → ℝ) (x : E n) : ℝ := fderiv ℝ γ x (gradient w x)

/-- The per-particle second variation `γΔb + ½∇γ·∇b` (source L3404–L3408). -/
noncomputable def gSecond (γ w : (E n) → ℝ) (x : E n) : ℝ :=
  γ x * lap w x + 1 / 2 * gAccel γ w x

lemma gField_eq_sum (γ w : (E n) → ℝ) :
    gField γ w = fun x => ∑ j, (γ x * fderiv ℝ w x (EuclideanSpace.single j 1)) •
      (EuclideanSpace.single j (1 : ℝ) : E n) := by
  funext x
  rw [gField, gradient_eq_sum, Finset.smul_sum]
  simp_rw [smul_smul]

lemma gField_apply (γ w : (E n) → ℝ) (x : E n) (k : Fin (n + 1)) :
    (gField γ w x) k = γ x * fderiv ℝ w x (EuclideanSpace.single k 1) := by
  rw [gField, PiLp.smul_apply, gradient_apply_single, smul_eq_mul]

lemma contDiff_gField {γ w : (E n) → ℝ} (hγ : ContDiff ℝ 1 γ) (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (gField γ w) := by
  rw [gField_eq_sum]
  refine ContDiff.sum fun j _ => ?_
  have hc : ContDiff ℝ 1 (fun x => γ x * fderiv ℝ w x (EuclideanSpace.single j 1)) :=
    hγ.mul ((hw.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
  exact hc.smul contDiff_const

/-- `div(γ∇b) = γΔb + ∇γ·∇b`. -/
lemma odiv_gField {γ w : (E n) → ℝ} (hγ : ContDiff ℝ 1 γ) (hw : ContDiff ℝ 2 w) (x : E n) :
    odiv (gField γ w) x = γ x * lap w x + gAccel γ w x := by
  unfold odiv
  have hZ : DifferentiableAt ℝ (gField γ w) x :=
    (contDiff_gField hγ hw).differentiable one_ne_zero x
  have hcomp : ∀ (k : Fin (n + 1)) (v : E n), (fderiv ℝ (gField γ w) x v) k =
      fderiv ℝ (fun y => γ y * fderiv ℝ w y (EuclideanSpace.single k 1)) x v := by
    intro k v
    have h1 := (EuclideanSpace.proj k : (E n) →L[ℝ] ℝ).hasFDerivAt.comp x hZ.hasFDerivAt
    have e : (fun y => γ y * fderiv ℝ w y (EuclideanSpace.single k 1)) =
        (EuclideanSpace.proj k : (E n) →L[ℝ] ℝ) ∘ gField γ w := by
      funext y; simp [gField_apply]
    rw [e, h1.fderiv]; simp
  simp_rw [hcomp]
  have hh : HasFDerivAt γ (fderiv ℝ γ x) x :=
    (hγ.differentiable one_ne_zero x).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    ((hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hd : ∀ k : Fin (n + 1), fderiv ℝ (fun y => γ y *
      fderiv ℝ w y (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) =
      fderiv ℝ γ x (EuclideanSpace.single k 1) * fderiv ℝ w x (EuclideanSpace.single k 1) +
        γ x * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1) := by
    intro k
    have h : HasFDerivAt (fun y => γ y * fderiv ℝ w y (EuclideanSpace.single k 1)) _ x :=
      hh.mul (hD.clm_apply (hasFDerivAt_const (EuclideanSpace.single k 1) x))
    rw [h.fderiv]
    simp
    ring
  simp_rw [hd]
  unfold lap gAccel
  rw [clm_apply_eq_sum (fderiv ℝ γ x) (gradient w x), Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [gradient_apply_single]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `γΔb + ½∇γ·∇b = div Z − ½∇γ·∇b` (source L3406–L3408). -/
lemma gSecond_eq_odiv {γ w : (E n) → ℝ} (hγ : ContDiff ℝ 1 γ) (hw : ContDiff ℝ 2 w) (x : E n) :
    gSecond γ w x = odiv (gField γ w) x - 1 / 2 * gAccel γ w x := by
  rw [odiv_gField hγ hw]; unfold gSecond; ring

lemma continuous_lap {w : (E n) → ℝ} (hw : ContDiff ℝ 2 w) : Continuous (lap w) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ w)) :=
    (hw.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  unfold lap
  exact continuous_finsetSum _ fun j _ =>
    (hD2.clm_apply continuous_const).clm_apply continuous_const

lemma continuous_gAccel {γ w : (E n) → ℝ} (hγ : ContDiff ℝ 1 γ) (hw : ContDiff ℝ 2 w) :
    Continuous (gAccel γ w) :=
  (hγ.continuous_fderiv one_ne_zero).clm_apply
    (continuous_gradient_one (hw.of_le (by norm_cast)))

lemma continuous_gSecond {γ w : (E n) → ℝ} (hγ : ContDiff ℝ 1 γ) (hw : ContDiff ℝ 2 w) :
    Continuous (gSecond γ w) :=
  (hγ.continuous.mul (continuous_lap hw)).add (continuous_const.mul (continuous_gAccel hγ hw))

/-! ### The integrated identity -/

/-- **`eq:eu-background-ibp`** (source L3410–L3418) for a general `C¹` covariance `γ`, a `C²`
background `w`, any `C¹` well `V₀` and any `C¹` compactly supported test `F`, with
integrability of every term. -/
theorem gbg_identity (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {V₀ w γ : (E n) → ℝ} (hV₀ : ContDiff ℝ 1 V₀) (hw : ContDiff ℝ 2 w) (hγ : ContDiff ℝ 1 γ)
    {F : ParticleConfig (n + 1) N → ℝ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0
    let Y := commonField (N := N) (gField γ w)
    Integrable (fun X => F X ^ 2 * ∑ i, gSecond γ w (ParticlePosition X i)) P ∧
    Integrable (fun X => F X ^ 2 * ∑ i, ⟪ParticlePosition (Y X) i,
      gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫) P ∧
    Integrable (fun X => F X * ⟪gradient F X, Y X⟫) P ∧
    Integrable (fun X => F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X, Y X⟫) P ∧
    Integrable (fun X => F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)) P ∧
    ∫ X, F X ^ 2 * ∑ i, gSecond γ w (ParticlePosition X i) ∂P =
      ∫ X, F X ^ 2 * ∑ i, ⟪ParticlePosition (Y X) i,
        gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫ ∂P
      - 2 * ∫ X, F X * ⟪gradient F X, Y X⟫ ∂P
      + ∫ X, F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X, Y X⟫ ∂P
      - 1 / 2 * ∫ X, F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i) ∂P := by
  intro P Y
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := hV₀.sub (hw.of_le (by norm_cast))
  have hZ : ContDiff ℝ 1 (gField γ w) := contDiff_gField hγ hw
  have hY : ContDiff ℝ 1 Y := contDiff_commonField hZ
  have hFz : ∀ X, X ∉ tsupport F → F X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  obtain ⟨hWi, hPi, hid⟩ := outwardDrift_ibp_general hN hs hc _ hV1 F hF hFc Y hY
  simp only at hWi hPi hid
  have hIAw : Integrable (fun X => F X ^ 2 * ∑ i, gSecond γ w (ParticlePosition X i)) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hFc
      ((hF.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (continuous_gSecond hγ hw).comp (posCLM (n + 1) N i).continuous))
      fun X hX => by simp [hFz X hX]
  have hIT4 : Integrable (fun X => F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hFc
      ((hF.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (continuous_gAccel hγ hw).comp (posCLM (n + 1) N i).continuous))
      fun X hX => by simp [hFz X hX]
  have hgF := continuous_gradient_of_contDiff hF
  have hIJ : Integrable (fun X => F X * ⟪gradient F X, Y X⟫) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hFc
      (hF.continuous.mul (hgF.inner hY.continuous)) fun X hX => by simp [hFz X hX]
  have hdivpt : ∀ X, F X ^ 2 * ∑ i, gSecond γ w (ParticlePosition X i) =
      F X ^ 2 * ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k -
        1 / 2 * (F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)) := by
    intro X
    rw [div_commonField hZ X, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gSecond_eq_odiv hγ hw]; unfold odiv; ring
  have hIdiv : Integrable (fun X => F X ^ 2 *
      ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k) P :=
    (hIAw.add (hIT4.const_mul (1 / 2))).congr (Eventually.of_forall fun X => by
      simp only [Pi.add_apply]; rw [hdivpt]; ring)
  refine ⟨hIAw, hWi, hIJ, hPi, hIT4, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hdivpt), integral_sub hIdiv (hIT4.const_mul _),
    integral_const_mul]
  linarith [hid]

end RieszPoincare.Providers.BgIbp
