import RieszPoincare.Providers.EuclidIBP.IBP

/-!
# Consequences of `gibbs_ibp_general_field`

* `gibbsLaw_collisionSet_eq_zero`: collisions are `P`-null for `coupling > 0`.
* `gibbs_eq_first_general_field`: the `h²` form of eq:first for a general `C¹` field.
* `commonField`, `div_commonField`: the common deformation `Y_i = v(x_i)` and
  `div_{X_N} Y = Σ_i div v(x_i)` (source L341–L344).
* `gibbs_eq_first_common`: eq:first exactly as in the source, for a `C¹` spatial field `v`.
-/

open MeasureTheory Measure Filter Topology

namespace RieszPoincare.EuclidIBP

variable {d N : ℕ}

theorem gibbsLaw_collisionSet_eq_zero (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 < coupling) (V : OneParticle d → ℝ) (hV : Continuous V) :
    GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0 (CollisionSet d N) = 0 := by
  rw [gibbsLaw_eq_withDensity V hV hs hc.le hN,
    withDensity_apply _ isClosed_collisionSet.measurableSet]
  rw [setLIntegral_congr_fun isClosed_collisionSet.measurableSet
    (g := fun _ => 0) fun X hX => by
      simp [gibbsDensity, InteractionWeight, hc.ne', hX]]
  simp

/-- eq:first (`h²` form) for a general `C¹` configuration field `Y`. -/
theorem gibbs_eq_first_general_field (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 1 V)
    (h : ParticleConfig d N → ℝ) (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (Y : ParticleConfig d N → ParticleConfig d N) (hY : ContDiff ℝ 1 Y) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U : ParticleConfig d N → ℝ := fun X =>
      ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X
    let divY : ParticleConfig d N → ℝ := fun X =>
      ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k
    Integrable (fun X => h X ^ 2 * (divY X - inner ℝ (gradient U X) (Y X))) P ∧
    Integrable (fun X => h X * inner ℝ (gradient h X) (Y X)) P ∧
    ∫ X, h X ^ 2 * (divY X - inner ℝ (gradient U X) (Y X)) ∂P =
      -2 * ∫ X, h X * inner ℝ (gradient h X) (Y X) ∂P := by
  intro P U divY
  have hf : ContDiff ℝ 1 (fun X => h X ^ 2) := hh.pow 2
  have hfc : HasCompactSupport (fun X => h X ^ 2) :=
    hhc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  obtain ⟨h1, h2, h3, h4⟩ := gibbs_ibp_general_field hN hs hc V hV _ hf hfc Y hY
  have hgr : (fun X => inner ℝ (gradient (fun X => h X ^ 2) X) (Y X)) =
      fun X => 2 * (h X * inner ℝ (gradient h X) (Y X)) := by
    funext X
    simp only [inner_gradient_eq_fderiv]
    have hd := ((hh.differentiable one_ne_zero) X).hasFDerivAt.pow 2
    rw [hd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hgr] at h1 h4
  refine ⟨?_, ?_, ?_⟩
  · have : (fun X => h X ^ 2 * (divY X - inner ℝ (gradient U X) (Y X))) =
        fun X => h X ^ 2 * divY X - h X ^ 2 * inner ℝ (gradient U X) (Y X) := by
      funext X; ring
    rw [this]; exact h2.sub h3
  · have := h1.const_mul (1 / 2)
    refine this.congr (Eventually.of_forall fun X => ?_)
    simp only; ring
  · rw [integral_const_mul] at h4
    linarith

/-- The common deformation `Y_i = v(x_i)` (source L341). -/
noncomputable def commonField (v : OneParticle d → OneParticle d) (X : ParticleConfig d N) :
    ParticleConfig d N :=
  configEquiv d N (fun i => v (ParticlePosition X i))

theorem contDiff_commonField {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (commonField (N := N) v) :=
  (configEquiv d N).contDiff.comp (contDiff_pi.mpr fun i => hv.comp (posCLM d N i).contDiff)

lemma particlePosition_single (i : Fin N) (k : Fin d) (i' : Fin N) :
    ParticlePosition (EuclideanSpace.single (i, k) (1 : ℝ) : ParticleConfig d N) i' =
      if i' = i then EuclideanSpace.single k 1 else 0 := by
  ext k'
  by_cases hi : i' = i
  · subst hi
    by_cases hk : k' = k
    · subst hk; simp [ParticlePosition]
    · simp [ParticlePosition, hk]
  · simp [ParticlePosition, hi]

/-- `div_{X_N} D_v = Σ_i div v(x_i)` (source L342–L344). -/
theorem div_commonField {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ 1 v)
    (X : ParticleConfig d N) :
    ∑ k, (fderiv ℝ (commonField (N := N) v) X (EuclideanSpace.single k 1)) k =
      ∑ i, ∑ k, (fderiv ℝ v (ParticlePosition X i) (EuclideanSpace.single k 1)) k := by
  have hG : HasFDerivAt (fun X : ParticleConfig d N => fun i => v (ParticlePosition X i))
      (ContinuousLinearMap.pi fun i => (fderiv ℝ v (ParticlePosition X i)).comp (posCLM d N i))
      X := by
    refine hasFDerivAt_pi'.mpr fun i => ?_
    exact ((hv.differentiable one_ne_zero) _).hasFDerivAt.comp X (posCLM d N i).hasFDerivAt
  have hY := (configEquiv d N).hasFDerivAt.comp X hG
  have hYeq : (⇑(configEquiv d N) ∘ fun X : ParticleConfig d N => fun i =>
      v (ParticlePosition X i)) = commonField (N := N) v := rfl
  rw [hYeq] at hY
  rw [hY.fderiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hpos : posCLM d N i (EuclideanSpace.single (i, k) 1) = EuclideanSpace.single k 1 := by
    rw [posCLM_apply, particlePosition_single]; simp
  show ((fderiv ℝ v (ParticlePosition X i)) (posCLM d N i (EuclideanSpace.single (i, k) 1))) k = _
  rw [hpos]

/-- **eq:first** exactly as in the source (L341–L347), for a `C¹` spatial field `v`:
`E[h² (Σ_i div v(x_i) - D_v U)] = -2 E[h D_v h]`. -/
theorem gibbs_eq_first_common (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 1 V)
    (h : ParticleConfig d N → ℝ) (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (v : OneParticle d → OneParticle d) (hv : ContDiff ℝ 1 v) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U : ParticleConfig d N → ℝ := fun X =>
      ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X
    ∫ X, h X ^ 2 * (∑ i, ∑ k, (fderiv ℝ v (ParticlePosition X i) (EuclideanSpace.single k 1)) k
        - inner ℝ (gradient U X) (commonField v X)) ∂P =
      -2 * ∫ X, h X * inner ℝ (gradient h X) (commonField v X) ∂P := by
  intro P U
  obtain ⟨-, -, h3⟩ := gibbs_eq_first_general_field hN hs hc V hV h hh hhc _
    (contDiff_commonField (N := N) hv)
  simp only [div_commonField hv] at h3
  exact h3

end RieszPoincare.EuclidIBP
