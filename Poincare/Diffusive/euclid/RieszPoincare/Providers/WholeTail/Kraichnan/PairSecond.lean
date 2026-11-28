import RieszPoincare.Providers.WholeTail.Kraichnan.WellSecond
import RieszPoincare.Providers.WholeTail.Kraichnan.IncrementSplit

/-!
# The pair part of `∑_w D_w² U` at a non-collision configuration

Step 2 of the `eq:weighted-force` route (source L2080–L2103): for `G` that is `C²` near
`z = x_i − x_j`,

  `D_w² G(x_i − x_j) = D²G(z)[w(x_i) − w(x_j)]² + ∇G(z)·((w·∇)w(x_i) − (w·∇)w(x_j))`,

and summed over the fields (`wSum_increment`, `wSum_field_accel'`):

  `∑_w D_w² G(x_i−x_j) = c_M (h(x_i)−h(x_j))² ΔG(z)
      + 2 h(x_i) h(x_j) ∑_{ab} ∂_a∂_b G(z) ∫_{1≤|k|≤M} incrIntegrand(z, e_a, e_b)
      + c_M (h(x_i) ∇h(x_i) − h(x_j) ∇h(x_j))·∇G(z)`.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The difference map `X ↦ x_i − x_j`. -/
noncomputable def diffCLM (n N : ℕ) (i j : Fin N) : ParticleConfig (n + 1) N →L[ℝ] E n :=
  posCLM (n + 1) N i - posCLM (n + 1) N j

@[simp] lemma diffCLM_apply (i j : Fin N) (X : ParticleConfig (n + 1) N) :
    diffCLM n N i j X = ParticlePosition X i - ParticlePosition X j := rfl

/-- Second directional derivative of a pair term along a common deformation. -/
lemma dD_dD_pair {G : (E n) → ℝ} {v : (E n) → E n} (hv : Differentiable ℝ v) (i j : Fin N)
    {X : ParticleConfig (n + 1) N}
    (hG : ContDiffAt ℝ 2 G (ParticlePosition X i - ParticlePosition X j)) :
    dD (dD (fun Y => G (ParticlePosition Y i - ParticlePosition Y j)) (commonField v))
        (commonField v) X =
      fderiv ℝ (fderiv ℝ G) (ParticlePosition X i - ParticlePosition X j)
          (v (ParticlePosition X i) - v (ParticlePosition X j))
          (v (ParticlePosition X i) - v (ParticlePosition X j)) +
        fderiv ℝ G (ParticlePosition X i - ParticlePosition X j)
          (fderiv ℝ v (ParticlePosition X i) (v (ParticlePosition X i)) -
            fderiv ℝ v (ParticlePosition X j) (v (ParticlePosition X j))) := by
  set L := diffCLM n N i j
  set ψ : ParticleConfig (n + 1) N → E n :=
    fun Y => v (ParticlePosition Y i) - v (ParticlePosition Y j)
  set Φ : ParticleConfig (n + 1) N → ℝ := fun Y => fderiv ℝ G (L Y) (ψ Y)
  -- `G` is differentiable near `L X`
  have hev : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ G (L Y) := by
    have h1 := hG.eventually (by simp)
    have h2 : ∀ᶠ y in 𝓝 (L X), DifferentiableAt ℝ G y :=
      h1.mono fun y hy => hy.differentiableAt two_ne_zero
    exact L.continuous.continuousAt.eventually h2
  have hloc : dD (fun Y => G (ParticlePosition Y i - ParticlePosition Y j)) (commonField v)
      =ᶠ[𝓝 X] Φ := by
    filter_upwards [hev] with Y hY
    have hc : HasFDerivAt (fun Y => G (L Y)) ((fderiv ℝ G (L Y)).comp L) Y :=
      hY.hasFDerivAt.comp Y L.hasFDerivAt
    show fderiv ℝ (fun Y => G (L Y)) Y (commonField v Y) = Φ Y
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Φ, ψ, L, diffCLM_apply,
      particlePosition_commonField]
  have hψ : HasFDerivAt ψ ((fderiv ℝ v (ParticlePosition X i)).comp (posCLM (n + 1) N i) -
      (fderiv ℝ v (ParticlePosition X j)).comp (posCLM (n + 1) N j)) X :=
    ((hv _).hasFDerivAt.comp X (posCLM (n + 1) N i).hasFDerivAt).sub
      ((hv _).hasFDerivAt.comp X (posCLM (n + 1) N j).hasFDerivAt)
  have hDG : DifferentiableAt ℝ (fderiv ℝ G) (L X) :=
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hDGL : HasFDerivAt (fun Y => fderiv ℝ G (L Y)) ((fderiv ℝ (fderiv ℝ G) (L X)).comp L) X :=
    hDG.hasFDerivAt.comp X L.hasFDerivAt
  have hΦ := hDGL.clm_apply hψ
  show fderiv ℝ (dD (fun Y => G (ParticlePosition Y i - ParticlePosition Y j)) (commonField v)) X
    (commonField v X) = _
  rw [hloc.fderiv_eq, hΦ.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.sub_apply, posCLM_apply,
    particlePosition_commonField, Φ, ψ, L, diffCLM_apply]
  ring

/-- Integrability of the increment covariance integrand. -/
lemma wInt_incr (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M : ℝ) (h : (E n) → ℝ)
    (x y u v : E n) :
    WInt n M (fun k m c => ⟪envField n ξ h k m c x - envField n ξ h k m c y, u⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, v⟫) := by
  unfold WInt
  simp_rw [incr_pointwise h x y u v]
  exact ((integrable_covTerm (n := n) hξ0.le M (fun _ => 1) x u v).const_mul _).add
    ((integrable_annInd_incr hn hξ0 hξ2 M _ u v).const_mul _)

/-- The truncated homogeneous increment tensor entry `∫_{1≤|k|≤M} incrIntegrand(z, e_a, e_b)`. -/
noncomputable def incrM (n : ℕ) (ξ M : ℝ) (z : E n) (a b : Fin (n + 1)) : ℝ :=
  ∫ k, annInd M ‖k‖ * incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k

/-- `∑_w D²G[Δw]²` via the increment split. -/
lemma wSum_hess_incr (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M : ℝ) (h : (E n) → ℝ)
    (x y : E n) (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    WInt n M (fun k m c => B (envField n ξ h k m c x - envField n ξ h k m c y)
        (envField n ξ h k m c x - envField n ξ h k m c y)) ∧
    wSum n M (fun k m c => B (envField n ξ h k m c x - envField n ξ h k m c y)
        (envField n ξ h k m c x - envField n ξ h k m c y)) =
      cM n ξ M * (h x - h y) ^ 2 * ∑ a, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) +
        2 * h x * h y * ∑ a, ∑ b, B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
          incrM n ξ M (x - y) a b := by
  have e : ∀ k m c, B (envField n ξ h k m c x - envField n ξ h k m c y)
      (envField n ξ h k m c x - envField n ξ h k m c y) =
      ∑ a, ∑ b, B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        (⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single a 1⟫ *
          ⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single b 1⟫) :=
    fun k m c => bilin_expand_inner _ _
  have hI : ∀ a b, WInt n M (fun k m c => B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
      (⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single a 1⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single b 1⟫)) :=
    fun a b => (wInt_incr hn hξ0 hξ2 M h x y _ _).const_mul _
  have hI' : ∀ a, WInt n M (fun k m c => ∑ b, B (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) *
      (⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single a 1⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single b 1⟫)) :=
    fun a => WInt.finsetSum _ fun b _ => hI a b
  refine ⟨(WInt.finsetSum _ fun a _ => hI' a).congr fun k m c => (e k m c).symm, ?_⟩
  rw [wSum_congr e, wSum_finsetSum _ fun a _ => hI' a]
  simp_rw [wSum_finsetSum _ fun b _ => hI _ b]
  simp_rw [← wSum_const_mul, wSum_increment hn hξ0 hξ2 M h x y]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, mul_add,
    Finset.sum_add_distrib, incrM]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h'; exact absurd (Finset.mem_univ a) h'
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- **Step 2: the summed pair second derivative** at a configuration where `G` is `C²` near
`z = x_i − x_j`. -/
theorem wSum_config_pair (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M : ℝ)
    {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h) (hpos : ∀ x, 0 < h x) {G : (E n) → ℝ} (i j : Fin N)
    {X : ParticleConfig (n + 1) N}
    (hG : ContDiffAt ℝ 2 G (ParticlePosition X i - ParticlePosition X j)) :
    wSum n M (fun k m c => dD (dD (fun Y => G (ParticlePosition Y i - ParticlePosition Y j))
        (commonField (envField n ξ h k m c))) (commonField (envField n ξ h k m c)) X) =
      cM n ξ M * (h (ParticlePosition X i) - h (ParticlePosition X j)) ^ 2 *
          ∑ a, fderiv ℝ (fderiv ℝ G) (ParticlePosition X i - ParticlePosition X j)
            (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) +
        2 * h (ParticlePosition X i) * h (ParticlePosition X j) *
          ∑ a, ∑ b, fderiv ℝ (fderiv ℝ G) (ParticlePosition X i - ParticlePosition X j)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
            incrM n ξ M (ParticlePosition X i - ParticlePosition X j) a b +
        cM n ξ M * (h (ParticlePosition X i) *
            fderiv ℝ h (ParticlePosition X i) (gradient G (ParticlePosition X i -
              ParticlePosition X j)) -
          h (ParticlePosition X j) *
            fderiv ℝ h (ParticlePosition X j) (gradient G (ParticlePosition X i -
              ParticlePosition X j))) := by
  set x := ParticlePosition X i
  set y := ParticlePosition X j
  set B := fderiv ℝ (fderiv ℝ G) (x - y)
  set g := gradient G (x - y)
  have hdiff : ∀ k m c, Differentiable ℝ (envField n ξ h k m c) := fun k m c =>
    (contDiff_envField hh k m c).differentiable two_ne_zero
  have hdh : Differentiable ℝ h := hh.differentiable two_ne_zero
  rw [wSum_congr fun k m c => dD_dD_pair (hdiff k m c) i j hG]
  have e2 : ∀ k m c, fderiv ℝ G (x - y)
      (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x) -
        fderiv ℝ (envField n ξ h k m c) y (envField n ξ h k m c y)) =
      ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), g⟫ -
        ⟪fderiv ℝ (envField n ξ h k m c) y (envField n ξ h k m c y), g⟫ := by
    intro k m c
    rw [real_inner_comm, inner_gradient_eq_fderiv, real_inner_comm, inner_gradient_eq_fderiv,
      map_sub]
  have ix := wInt_accel hξ0.le M (hdh x) (hpos x).ne' g
  have iy := wInt_accel hξ0.le M (hdh y) (hpos y).ne' g
  obtain ⟨i1, w1⟩ := wSum_hess_incr hn hξ0 hξ2 M h x y B
  have i2 : WInt n M (fun k m c => fderiv ℝ G (x - y)
      (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x) -
        fderiv ℝ (envField n ξ h k m c) y (envField n ξ h k m c y))) :=
    (ix.add ((iy.const_mul (-1)))).congr fun k m c => by rw [e2]; ring
  rw [wSum_add i1 i2, w1, wSum_congr e2, wSum_sub ix iy, wSum_field_accel' hξ0.le M (hdh x)
    (hpos x).ne', wSum_field_accel' hξ0.le M (hdh y) (hpos y).ne']
  ring

end RieszPoincare.WholeTail.Kraichnan
