module

public import RieszPoincare.Providers.PlanarCount.DirPair

@[expose] public section

/-!
# Integration by parts along one line (App. B.3, `lm:count#ibp-justification`)

For the oriented coordinate `(k₀, o)` and particle `i`, along a collision-free line on which the
background satisfies `o ∂_t log q ≥ -σ`, the weighted divergence identity gives
`∫₀¹ H_i(X(u)) du ≤ 0`, where (with `w` the Gibbs weight, `V_i = a₀(t_i) W_i`, `D_i` its a.e.
divergence, `σ_o(u) = σ(o u)`)
`H_i = w (2 f (o ∂_{i,k₀} f) V_i + f² (D_i - σ_o(t_i) V_i - β o (∂_{i,k₀} H) V_i))`.
The background term is bounded below by `-σ_o V_i` pointwise *on the line* (so no transverse
regularity of `q` is used), and the jumps of `B_i` are discarded with their positive sign.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology
open RieszPoincare.Providers.Planar (binRamp binCorr rankCorr binIndex delWeights roughVelocity
  softmaxWeight binCountDel integratingFactor arcCount)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

/-- `σ_o(u) = σ(o u)`. -/
def sigO (σ : ℝ → ℝ) (o : ℝ) : ℝ → ℝ := fun u => σ (o * u)

/-- Mass of `σ_o` on one period. -/
noncomputable def massO (σ : ℝ → ℝ) (o : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, sigO σ o u

/-- The integrating factor `a₀` for `σ_o`. -/
noncomputable def aO (σ : ℝ → ℝ) (o : ℝ) : ℝ → ℝ := integratingFactor (sigO σ o) (massO σ o)

/-- Its derivative `a₀' = a₀ (σ_o - L)`. -/
noncomputable def aO' (σ : ℝ → ℝ) (o : ℝ) : ℝ → ℝ := fun u => aO σ o u * (sigO σ o u - massO σ o)

/-- The line integrand `H_i`. -/
noncomputable def lineIntegrand (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ)
    (f : Configuration d N → ℝ) (σ : ℝ → ℝ) (o : ℝ) (k₀ : Fin d) (J : ℕ) [NeZero J] (lam : ℝ)
    (i : Fin N) (X : Configuration d N) : ℝ :=
  GibbsWeight g q β X *
    (2 * f X * (o * CoordinateGradient f X (i, k₀)) * velA (aO σ o) J lam (oCoord o k₀ X) i +
      f X ^ 2 * (divA (aO σ o) (aO' σ o) J lam (oCoord o k₀ X) i -
        sigO σ o (oCoord o k₀ X i) * velA (aO σ o) J lam (oCoord o k₀ X) i -
        β * o * pairDrift g k₀ X i * velA (aO σ o) J lam (oCoord o k₀ X) i))

section props

variable (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t) (hσp : Function.Periodic σ 1)
  {o : ℝ} (ho : o = 1 ∨ o = -1)

include hσc in
lemma continuous_sigO : Continuous (sigO σ o) := hσc.comp (continuous_const.mul continuous_id)

include hσp ho in
lemma periodic_sigO : Function.Periodic (sigO σ o) 1 := by
  intro u
  unfold sigO
  rcases ho with rfl | rfl
  · simp [hσp u]
  · rw [show -1 * (u + 1) = -1 * u - 1 by ring]
    have := hσp (-1 * u - 1); rw [sub_add_cancel] at this; exact this.symm

include hσ0 in
lemma sigO_nonneg (u : ℝ) : 0 ≤ sigO σ o u := hσ0 _

include hσc hσp ho in
lemma massO_eq : massO σ o = ∫ u in (0 : ℝ)..1, σ u := by
  unfold massO sigO
  rcases ho with rfl | rfl
  · simp
  · have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) σ
    simp only [neg_mul, one_mul]
    rw [this]
    have h2 := hσp.intervalIntegral_add_eq (-1) 0
    simp only [zero_add, neg_add_cancel] at h2
    simpa using h2

include hσc hσ0 hσp ho in
lemma aO_bounds (u : ℝ) : Real.exp (-massO σ o) ≤ aO σ o u ∧ aO σ o u ≤ Real.exp (massO σ o) :=
  RieszPoincare.Providers.Planar.integratingFactor_bounds (sigO σ o) (continuous_sigO σ hσc)
    (sigO_nonneg σ hσ0) (periodic_sigO σ hσp ho) u

include hσc in
lemma hasDerivAt_aO (u : ℝ) : HasDerivAt (aO σ o) (aO' σ o u) u :=
  RieszPoincare.Providers.Planar.integratingFactor_hasDerivAt (sigO σ o) (continuous_sigO σ hσc)
    _ u

include hσc in
lemma contDiff_aO : ContDiff ℝ 1 (aO σ o) := by
  rw [contDiff_one_iff_deriv]
  have hd : deriv (aO σ o) = aO' σ o := funext fun u => (hasDerivAt_aO σ hσc u).deriv
  refine ⟨fun u => (hasDerivAt_aO σ hσc u).differentiableAt, ?_⟩
  rw [hd]
  have hc : Continuous (aO σ o) := continuous_iff_continuousAt.2 fun u =>
    (hasDerivAt_aO σ hσc u).continuousAt
  exact hc.mul ((continuous_sigO σ hσc).sub continuous_const)

include hσc hσp ho in
lemma periodic_aO : Function.Periodic (aO σ o) 1 := by
  have := RieszPoincare.Providers.Planar.integratingFactor_periodic (sigO σ o)
    (continuous_sigO σ hσc) (periodic_sigO σ hσp ho)
  exact this

end props

/-- The Gibbs weight along the line of particle `i`. -/
lemma gibbsWeight_lineCfg (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (X : Configuration d N)
    (i : Fin N) (k : Fin d) (θ : UnitAddCircle) :
    GibbsWeight g q β (lineCfg X i k θ) =
      Real.exp (-β * PairEnergy g (lineCfg X i k θ)) *
        (q (Function.update (X i) k θ) * ∏ j ∈ univ.erase i, q (X j)) := by
  unfold GibbsWeight ProductDensity
  congr 1
  rw [← Finset.mul_prod_erase univ (fun j => q (lineCfg X i k θ j)) (Finset.mem_univ i)]
  rw [lineCfg_apply_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [lineCfg_apply_ne X k θ (Finset.ne_of_mem_erase hj)]

lemma lineCfg_periodic {o : ℝ} (ho : o = 1 ∨ o = -1) (X : Configuration d N) (i : Fin N)
    (k : Fin d) (u : ℝ) :
    lineCfg X i k ((o * (u + 1) : ℝ) : UnitAddCircle) = lineCfg X i k ((o * u : ℝ) : UnitAddCircle) := by
  congr 1
  rcases ho with rfl | rfl
  · rw [show (1 : ℝ) * (u + 1) = 1 * u + 1 by ring, AddCircle.coe_add_period]
  · rw [show (-1 : ℝ) * (u + 1) = -1 * u - 1 by ring, AddCircle.coe_sub, AddCircle.coe_period,
      sub_zero]

lemma coe_o_add_one {o : ℝ} (ho : o = 1 ∨ o = -1) (u : ℝ) :
    ((o * (u + 1) : ℝ) : UnitAddCircle) = ((o * u : ℝ) : UnitAddCircle) := by
  have := lineCfg_periodic (d := 1) (N := 1) ho (fun _ => 0) 0 0 u
  have h := congrFun (congrFun this 0) 0
  simpa [lineCfg] using h

lemma intervalIntegrable_binCorrDeriv (J : ℕ) (p : Fin J → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ)
    (hp1 : ∑ ℓ, p ℓ = 1) : IntervalIntegrable (binCorrDeriv J p) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := J + 1) (by simp)
    (measurable_binCorrDeriv J p).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact abs_binCorrDeriv_le J p hp0 hp1 u

/-- **Integration by parts along one line** (B.3): `∫₀¹ H_i(X(u)) du ≤ 0`. -/
theorem line_ibp (d : ℕ) {N : ℕ} (s A : ℝ) (hsd : s < (d : ℝ)) (β : ℝ)
    (q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 < q x) (k₀ : Fin d)
    (hqs : ∀ y : UnitAddTorus (Fin d),
      ContDiff ℝ ∞ (fun t : ℝ => q (Function.update y k₀ (t : UnitAddCircle))))
    (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t) (hσp : Function.Periodic σ 1)
    {o : ℝ} (ho : o = 1 ∨ o = -1) (J : ℕ) [NeZero J] (lam : ℝ)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) (X : Configuration d N) (i : Fin N)
    (hX : LineCollisionFree X i k₀)
    (hgood : ∀ t : ℝ, -σ t ≤
      o * deriv (fun t : ℝ => Real.log (q (Function.update (X i) k₀ (t : UnitAddCircle)))) t) :
    ∫ u in (0 : ℝ)..1, lineIntegrand (RieszKernel d s A 0) q β f σ o k₀ J lam i
      (lineCfg X i k₀ ((o * u : ℝ) : UnitAddCircle)) ≤ 0 := by
  set g := RieszKernel d s A 0 with hgdef
  set Z : ℝ → Configuration d N := fun u => lineCfg X i k₀ ((o * u : ℝ) : UnitAddCircle) with hZ
  set ψ : ℝ → ℝ := fun t => q (Function.update (X i) k₀ (t : UnitAddCircle)) with hψ
  set Q : ℝ → ℝ := fun u => ψ (o * u) with hQ
  set Pr := ∏ j ∈ univ.erase i, q (X j) with hPr
  set E : ℝ → ℝ := fun u => Real.exp (-β * PairEnergy g (Z u)) with hE
  set F : ℝ → ℝ := fun u => f (Z u) with hF
  set Φ : ℝ → ℝ := fun u => F u ^ 2 * (E u * (Q u * Pr)) with hΦ
  have hPr0 : 0 ≤ Pr := Finset.prod_nonneg fun j _ => (hq0 _).le
  have hw : ∀ u, GibbsWeight g q β (Z u) = E u * (Q u * Pr) := fun u =>
    gibbsWeight_lineCfg g q β X i k₀ _
  -- derivatives along the line
  have hψc : ContDiff ℝ ∞ ψ := hqs (X i)
  have hψd : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t =>
    ((hψc.differentiable (by simp)) t).hasDerivAt
  have hQd : ∀ u, HasDerivAt Q (o * deriv ψ (o * u)) u := fun u => by
    have h2 : HasDerivAt (fun x : ℝ => o * x) o u := by
      simpa using (hasDerivAt_id u).const_mul o
    exact ((hψd (o * u)).comp u h2).congr_deriv (mul_comm _ _)
  have hFd : ∀ u, HasDerivAt F (o * CoordinateGradient f (Z u) (i, k₀)) u := fun u =>
    hasDerivAt_line_smoothCore hf X i k₀ o u
  have hPd : ∀ u, HasDerivAt (fun u => PairEnergy g (Z u)) (o * pairDrift g k₀ (Z u) i) u :=
    fun u => hasDerivAt_pairEnergy_line g (riesz_differentiableAt d s A hsd) X i k₀ hX o u
  have hEd : ∀ u, HasDerivAt E (E u * (-β * (o * pairDrift g k₀ (Z u) i))) u := fun u =>
    ((hPd u).const_mul (-β)).exp
  have hΦd : ∀ u, HasDerivAt Φ (2 * F u * (o * CoordinateGradient f (Z u) (i, k₀)) *
      (E u * (Q u * Pr)) + F u ^ 2 * ((E u * (-β * (o * pairDrift g k₀ (Z u) i))) * (Q u * Pr) +
        E u * ((o * deriv ψ (o * u)) * Pr))) u := fun u => by
    have := ((hFd u).pow 2).mul ((hEd u).mul ((hQd u).mul_const Pr))
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.mul_apply, Pi.pow_apply]; ring
  -- smoothness and periodicity of `Φ`
  have hΦc : ContDiff ℝ 1 Φ := by
    have hFc : ContDiff ℝ 1 F := (contDiff_line_smoothCore hf X i k₀ o).of_le (by simp)
    have hEc : ContDiff ℝ 1 E := Real.contDiff_exp.comp (contDiff_const.mul
      ((contDiff_pairEnergy_line d s A hsd X i k₀ hX o).of_le (by simp)))
    have hQc : ContDiff ℝ 1 Q := (hψc.of_le (by simp)).comp (contDiff_const.mul contDiff_id)
    exact (hFc.pow 2).mul (hEc.mul (hQc.mul contDiff_const))
  have hZp : ∀ u, Z (u + 1) = Z u := fun u => lineCfg_periodic ho X i k₀ u
  have hΦp : Function.Periodic Φ 1 := fun u => by
    simp only [hΦ, hF, hE, hQ, hψ, hZp u, coe_o_add_one ho u]
  have hΦ0 : ∀ u, 0 ≤ Φ u := fun u => by
    have : 0 < Q u := hq0 _
    have : 0 < E u := Real.exp_pos _
    positivity
  -- the background bound on the line
  have hback : ∀ u, -(sigO σ o u) * Q u ≤ o * deriv ψ (o * u) := fun u => by
    have h := hgood (o * u)
    have hlog : deriv (fun t : ℝ => Real.log (ψ t)) (o * u) = deriv ψ (o * u) / ψ (o * u) :=
      ((hψd (o * u)).log (hq0 _).ne').deriv
    change -σ (o * u) ≤ o * deriv (fun t : ℝ => Real.log (ψ t)) (o * u) at h
    rw [hlog] at h
    have hQpos : 0 < ψ (o * u) := hq0 _
    have : -σ (o * u) * ψ (o * u) ≤ o * (deriv ψ (o * u) / ψ (o * u)) * ψ (o * u) :=
      mul_le_mul_of_nonneg_right h hQpos.le
    rw [mul_assoc, div_mul_cancel₀ _ hQpos.ne'] at this
    simpa [sigO, hQ] using this
  -- the one-dimensional integration by parts
  set t := oCoord o k₀ X with htdef
  set p := delWeights J lam t i with hpdef
  have hne : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  have hp0 : ∀ ℓ, 0 ≤ p ℓ := fun ℓ => RieszPoincare.Providers.Planar.softmaxWeight_nonneg _ _ _
  have hp1 : ∑ ℓ, p ℓ = 1 := RieszPoincare.Providers.Planar.sum_softmaxWeight _ _
  have ha0 : ∀ u, 0 ≤ aO σ o u := fun u => (Real.exp_pos _).le.trans (aO_bounds σ hσc hσ0 hσp ho u).1
  have hGc : Continuous (fun u => binCorr J p u + 3 / 2) := (continuous_binCorr J p).add continuous_const
  have hG01 : binCorr J p 0 + 3 / 2 = binCorr J p 1 + 3 / 2 := by
    rw [binCorr_zero, binCorr_one J p hp1]
  have hGd : ∀ x ∈ Ioo (0 : ℝ) 1 \ binGrid J,
      HasDerivAt (fun u => binCorr J p u + 3 / 2) (binCorrDeriv J p x) x := fun x hx =>
    hasDerivAt_binCorr (NeZero.pos J) p (3 / 2) hx.2
  have hG'i := intervalIntegrable_binCorrDeriv J p hp0 hp1
  have h1D := integral_velocity_add_nonpos hΦc hΦp (contDiff_aO σ hσc) (periodic_aO σ hσc hσp ho)
    hΦ0 ha0 hGc hG01 (binGrid_countable J) hGd hG'i (N : ℝ)⁻¹ (by positivity) (univ.erase i) t
  have hint1D := intervalIntegrable_velocity_integrand hΦc (contDiff_aO σ hσc (o := o)) hGc hG'i
    (N : ℝ)⁻¹ (univ.erase i) t
  have hdaO : ∀ u, deriv (aO σ o) u = aO' σ o u := fun u => (hasDerivAt_aO σ hσc u).deriv
  -- pointwise comparison on `[0, 1)`
  have hpt : ∀ u, 0 ≤ u → u < 1 →
      lineIntegrand g q β f σ o k₀ J lam i (Z u) ≤
        deriv Φ u * (aO σ o u * (binCorr J p u + 3 / 2 +
            (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (1 / 2 - Int.fract (u - t j)))) +
          Φ u * (deriv (aO σ o) u * (binCorr J p u + 3 / 2 +
            (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (1 / 2 - Int.fract (u - t j))) +
              aO σ o u * (binCorrDeriv J p u - (N : ℝ)⁻¹ * ((univ.erase i).card : ℝ))) := by
    intro u hu0 hu1
    have hoc : oCoord o k₀ (Z u) = Function.update t i u := oCoord_lineCfg ho k₀ X i hu0 hu1
    have hW := roughVelocity_update J lam t i u
    have hWb := (RieszPoincare.Providers.Planar.rough_velocity_bounds J lam
      (Function.update t i u) (fun k => by
        by_cases hk : k = i
        · subst hk; simp [hu0, hu1]
        · rw [Function.update_of_ne hk]; exact oCoord_mem o k₀ X k) i)
    have hWi : (Function.update t i u) i = u := Function.update_self _ _ _
    rw [(hΦd u).deriv, hdaO u]
    unfold lineIntegrand velA divA
    rw [hw u, hoc, hWi, delWeights_update, ← hpdef, ← hW]
    simp only [hΦ, hF, hE, hQ]
    set W := roughVelocity J lam (Function.update t i u) i
    have hEpos : 0 < Real.exp (-β * PairEnergy g (Z u)) := Real.exp_pos _
    have hapos : 0 ≤ aO σ o u := ha0 u
    have hpos : 0 ≤ f (Z u) ^ 2 * Real.exp (-β * PairEnergy g (Z u)) * Pr * aO σ o u * W := by
      have := hWb.2.2.1
      positivity
    have hb : 0 ≤ o * deriv ψ (o * u) + sigO σ o u * ψ (o * u) := by
      have := hback u; simp only [hQ] at this; linarith
    nlinarith [mul_nonneg hpos hb]
  have hnull : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), u ≠ 1 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  by_cases hI : IntervalIntegrable (fun u => lineIntegrand g q β f σ o k₀ J lam i (Z u)) volume 0 1
  · refine le_trans (intervalIntegral.integral_mono_ae_restrict zero_le_one hI hint1D ?_) h1D
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with u hu hu1
    exact hpt u hu.1 (lt_of_le_of_ne hu.2 hu1)
  · rw [intervalIntegral.integral_undef hI]

end RieszPoincare.Providers.PlanarCount
