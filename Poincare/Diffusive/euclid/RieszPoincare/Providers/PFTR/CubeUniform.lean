import RieszPoincare.Providers.PFTR.RefBounds
import RieszPoincare.Providers.WholeFTR.CubeUniform

set_option autoImplicit false

/-!
# `pr:euclidean-bulk#uniform-cube-poincare` for the quadratic-bounds family (L2269–L2312)

Bounded-ratio Poincaré on `Q_r` from `−A₁ ≤ V ≤ G|x| + Λ|x|²/2` (`qb_neg_wellA1_le`, class field) and
the moment bound `eq:eu-cube-moment` from the radial field (source S3, L3653–L3654).


same root. Blocks and their ONLY substitutions:

* `WholeFTR/CubeUniform.lean` L200–L320 (file sha256 `bd60907bcd42c0c56bfa94752341029ca2d3923c2d26b82c091ebfc422db2db7`):
  * `theorem class_cube_poincare` ↦ `theorem qb_cube_poincare`
  * `{V : OneParticle d → ℝ} (hV : WholeMain.SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0)` ↦ `{V : OneParticle d → ℝ} (hV : QuadBoundsWell d lam Lam C₀ V)`
  * `obtain ⟨hV1, hV2, hV3⟩ := hV` ↦ `have hV1 := hV.1`
  * `le_quadratic hV1 hlam hLam hC₀ hV2 hV3 h0 x` ↦ `hV.2.2.2.1 x`
  * `neg_wellA1_le hV1 hlam hLam.le hC₀ hV2 hV3 h0 x` ↦ `qb_neg_wellA1_le hlam hV x`
  * `theorem class_uniform_cube_poincare` ↦ `theorem qb_uniform_cube_poincare`
  * `∀ V : OneParticle d → ℝ, WholeMain.SmoothWellClass d lam Lam C₀ V →⏎ V 0 = 0 → ∀ R : ℝ` ↦ `∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →⏎ ∀ R : ℝ`
  * `fun V hV h0 R hR h hh` ↦ `fun V hV R hR h hh`
  * `class_cube_poincare hlam hLam hC₀ hV h0 hh` ↦ `qb_cube_poincare hlam hLam hC₀ hV hh`
  * `cube_moment hV.1 hu hlam hC₀ hV.2.2 hR0` ↦ `cube_moment hV.1 hu hlam hC₀ hV.2.2.2.2.1 hR0`
* `WholeFTR/CubeUniform.lean` L342–L383 (file sha256 `bd60907bcd42c0c56bfa94752341029ca2d3923c2d26b82c091ebfc422db2db7`):
  * `theorem uniformCubePoincare : UniformCubePoincareStmt` ↦ `theorem qbUniformCubePoincare : QBUniformCubePoincareStmt`
  * `class_uniform_cube_poincare (d := d)` ↦ `qb_uniform_cube_poincare (d := d)`
  * `referenceDensityBounds d lam Lam C₀` ↦ `qbReferenceDensityBounds d lam Lam C₀`
  * `obtain ⟨V, hV, h0, rfl⟩ := hq` ↦ `obtain ⟨V, hV, rfl⟩ := hq`
  * `integrable_exp_neg_of_class hlam hLam hC₀ hV h0` ↦ `integrable_exp_neg_of_qb hlam hV`
  * `hCP V hV h0 R hR h hh` ↦ `hCP V hV R hR h hh`
-/

open MeasureTheory Filter Topology Metric Set ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFTR

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeFTR
open RieszPoincare.EuclidMacro (refDensity wellA1)

variable {d : ℕ}

/-- The weighted Poincaré inequality on `Q_r` for the centred class with constant `K(r)`. -/
theorem qb_cube_poincare {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    {V : OneParticle d → ℝ} (hV : QuadBoundsWell d lam Lam C₀ V)
    {h : OneParticle d → ℝ} (hh : ContDiff ℝ ∞ h) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, ∫ x in openCube d r, (h x - c) ^ 2 * Real.exp (-V x) ≤
      cubeRatioConst d lam Lam C₀ r *
        ∫ x in openCube d r, ‖gradient h x‖ ^ 2 * Real.exp (-V x) := by
  have hV1 := hV.1
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hwc : Continuous fun x => Real.exp (-V x) := hV1.continuous.neg.rexp
  refine weighted_cube_poincare (w := fun x => Real.exp (-V x)) hh hwc hr (Real.exp_pos _)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [Real.exp_le_exp, neg_le_neg_iff]
    have hn := norm_le_of_mem_openCube hr.le hx
    have hup := hV.2.2.2.1 x
    have := pow_le_pow_left₀ (norm_nonneg x) hn 2
    nlinarith
  · rw [Real.exp_le_exp]
    have := qb_neg_wellA1_le hlam hV x
    linarith

/-- The uniform weighted Poincaré inequality on every `Q_R`, `R ≥ 1` (L2294–L2312). -/
theorem qb_uniform_cube_poincare {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →
      ∀ R : ℝ, 1 ≤ R → ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h →
      ∃ c : ℝ, ∫ x in openCube d R, (h x - c) ^ 2 * Real.exp (-V x) ≤
        CP * ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x) := by
  set C' := momConst d lam C₀
  have hC' : 0 ≤ C' := by unfold C' momConst; positivity
  set R₀ := max 1 (Real.sqrt (2 * C'))
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀0 : 0 < R₀ := by linarith
  have hR₀2 : C' / R₀ ^ 2 ≤ 1 / 2 := by
    have h1 : Real.sqrt (2 * C') ≤ R₀ := le_max_right _ _
    have h2 : 2 * C' ≤ R₀ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  set K₀ := cubeRatioConst d lam Lam C₀ R₀
  have hK₀ : 0 ≤ K₀ := by unfold K₀ cubeRatioConst; positivity
  refine ⟨2 * K₀ + 1, by positivity, fun V hV R hR h hh => ?_⟩
  have hVc : Continuous V := hV.1.continuous
  have hw : Continuous fun x => Real.exp (-V x) := hVc.neg.rexp
  rcases le_or_gt R R₀ with hRR | hRR
  · obtain ⟨c, hc⟩ := qb_cube_poincare hlam hLam hC₀ hV hh (by linarith : (0 : ℝ) < R)
    refine ⟨c, hc.trans (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg
      (measurableSet_openCube R) fun x _ => by positivity))⟩
    have := cubeRatioConst_mono (d := d) (lam := lam) (C₀ := C₀) hLam (by linarith) hRR
    linarith
  · obtain ⟨c, hc⟩ := qb_cube_poincare hlam hLam hC₀ hV hh hR₀0
    refine ⟨c, ?_⟩
    have hR0 : 0 < R := by linarith
    set u : OneParticle d → ℝ := fun x => h x - c
    have hu : ContDiff ℝ ∞ u := hh.sub contDiff_const
    have hgu : ∀ x, gradient u x = gradient h x := fun x => by
      simp only [gradient, u, fderiv_sub_const]
    have hcU : Continuous fun x => u x ^ 2 * Real.exp (-V x) := (hu.continuous.pow 2).mul hw
    have hcE : Continuous fun x => ‖gradient h x‖ ^ 2 * Real.exp (-V x) :=
      ((continuous_gradient_of_contDiff hh).norm.pow 2).mul hw
    have hcM : Continuous fun x => ‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x) :=
      ((continuous_norm.pow 2).mul (hu.continuous.pow 2)).mul hw
    set T := ∫ x in openCube d R, u x ^ 2 * Real.exp (-V x)
    set E := ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x)
    have hsub : openCube d R₀ ⊆ openCube d R := openCube_mono hRR.le
    have hsplit := integral_diff (μ := volume) (measurableSet_openCube R₀)
      (integrableOn_openCube hcU hR0.le) hsub
    -- inner cube
    have hin : ∫ x in openCube d R₀, u x ^ 2 * Real.exp (-V x) ≤ K₀ * E := by
      refine hc.trans (mul_le_mul_of_nonneg_left ?_ hK₀)
      exact setIntegral_mono_set (integrableOn_openCube hcE hR0.le)
        (ae_of_all _ fun x => by positivity) (Eventually.of_forall hsub)
    -- outer shell, via the moment bound
    have hmom := cube_moment hV.1 hu hlam hC₀ hV.2.2.2.2.1 hR0
    simp_rw [hgu] at hmom
    have hout : ∫ x in openCube d R \ openCube d R₀, u x ^ 2 * Real.exp (-V x) ≤
        (T + E) / 2 := by
      have hmeas := (measurableSet_openCube (d := d) R).diff (measurableSet_openCube R₀)
      calc ∫ x in openCube d R \ openCube d R₀, u x ^ 2 * Real.exp (-V x)
          ≤ ∫ x in openCube d R \ openCube d R₀,
              (R₀ ^ 2)⁻¹ * (‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x)) := by
            refine setIntegral_mono_on ((integrableOn_openCube hcU hR0.le).mono_set diff_subset)
              (((integrableOn_openCube hcM hR0.le).mono_set diff_subset).const_mul _) hmeas
              fun x hx => ?_
            have hn := le_norm_of_notMem_openCube hx.2
            have hn2 : R₀ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR₀0.le hn 2
            have h1 : 1 ≤ (R₀ ^ 2)⁻¹ * ‖x‖ ^ 2 := (one_le_inv_mul₀ (by positivity)).2 hn2
            have hpos : 0 ≤ u x ^ 2 * Real.exp (-V x) := by positivity
            calc u x ^ 2 * Real.exp (-V x) = 1 * (u x ^ 2 * Real.exp (-V x)) := (one_mul _).symm
              _ ≤ ((R₀ ^ 2)⁻¹ * ‖x‖ ^ 2) * (u x ^ 2 * Real.exp (-V x)) :=
                  mul_le_mul_of_nonneg_right h1 hpos
              _ = (R₀ ^ 2)⁻¹ * (‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x)) := by ring
        _ ≤ ∫ x in openCube d R, (R₀ ^ 2)⁻¹ * (‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x)) :=
            setIntegral_mono_set ((integrableOn_openCube hcM hR0.le).const_mul _)
              (ae_of_all _ fun x => by positivity) (Eventually.of_forall diff_subset)
        _ = (R₀ ^ 2)⁻¹ * ∫ x in openCube d R, ‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x) :=
            integral_const_mul _ _
        _ ≤ (R₀ ^ 2)⁻¹ * (C' * ∫ x in openCube d R,
              (u x ^ 2 + ‖gradient h x‖ ^ 2) * Real.exp (-V x)) :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
        _ = C' / R₀ ^ 2 * (T + E) := by
            have hsum : ∫ x in openCube d R, (u x ^ 2 + ‖gradient h x‖ ^ 2) * Real.exp (-V x) =
                T + E := by
              simp_rw [add_mul]
              exact integral_add (integrableOn_openCube hcU hR0.le)
                (integrableOn_openCube hcE hR0.le)
            rw [hsum]
            ring
        _ ≤ 1 / 2 * (T + E) := by
            refine mul_le_mul_of_nonneg_right hR₀2 ?_
            have : 0 ≤ T := setIntegral_nonneg (measurableSet_openCube R) fun x _ => by positivity
            have : 0 ≤ E := setIntegral_nonneg (measurableSet_openCube R) fun x _ => by positivity
            linarith
        _ = (T + E) / 2 := by ring
    have hT : T = (∫ x in openCube d R₀, u x ^ 2 * Real.exp (-V x)) +
        ∫ x in openCube d R \ openCube d R₀, u x ^ 2 * Real.exp (-V x) := by
      rw [hsplit]; ring
    show T ≤ (2 * K₀ + 1) * E
    linarith

/-- **`pr:euclidean-bulk#uniform-cube-poincare`** (L2269–L2312). -/
theorem qbUniformCubePoincare : QBUniformCubePoincareStmt := by
  intro d lam Lam C₀ hd hlam hLam hC₀
  obtain ⟨CP, hCP0, hCP⟩ := qb_uniform_cube_poincare (d := d) hlam hLam hC₀
  obtain ⟨qh, Cg, m, hm, -, -, -, -, hmass⟩ := qbReferenceDensityBounds d lam Lam C₀ hd hlam hLam hC₀
  refine ⟨CP, fun q hq R hR h hh => ?_⟩
  have hmq := hmass q hq
  obtain ⟨V, hV, rfl⟩ := hq
  have hint := integrable_exp_neg_of_qb hlam hV
  have hprob : IsProbabilityMeasure (refLaw (refDensity V)) := by
    rw [refLaw_refDensity]
    exact (Norm.gibbsLaw_isProbability (N := 2) (by omega) one_pos le_rfl V hint).2.2.2.1
  have hQm : MeasurableSet (openCube d R) := measurableSet_openCube R
  have hμQ : refLaw (refDensity V) (openCube d R) ≠ 0 := by
    intro h0'
    have h1 : (refLaw (refDensity V)).real (openCube d 1) ≤
        (refLaw (refDensity V)).real (openCube d R) := measureReal_mono (openCube_mono hR)
    have h2 : (refLaw (refDensity V)).real (openCube d R) = 0 := by
      rw [measureReal_def, h0', ENNReal.toReal_zero]
    linarith
  have : IsProbabilityMeasure (cond (refLaw (refDensity V)) (openCube d R)) :=
    cond_isProbabilityMeasure hμQ
  obtain ⟨c, hc⟩ := hCP V hV R hR h hh
  set κ := (refLaw (refDensity V) (openCube d R))⁻¹.toReal *
    (ReferencePartition V (fun _ => 1))⁻¹
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.2 (integral_nonneg fun x => by positivity))
  have hhm : AEStronglyMeasurable h (cond (refLaw (refDensity V)) (openCube d R)) :=
    hh.continuous.aestronglyMeasurable
  rw [← variance_sub_const hhm c]
  refine (variance_le_expectation_sq
    (hh.continuous.sub continuous_const).aestronglyMeasurable).trans ?_
  have e1 := integral_cond_refLaw hV.1.continuous hQm (fun x => (h x - c) ^ 2)
  have e2 := integral_cond_refLaw hV.1.continuous hQm (fun x => ‖gradient h x‖ ^ 2)
  show ∫ x, (h x - c) ^ 2 ∂(cond (refLaw (refDensity V)) (openCube d R)) ≤
    CP * ∫ x, ‖gradient h x‖ ^ 2 ∂(cond (refLaw (refDensity V)) (openCube d R))
  rw [e1, e2]
  calc κ * ∫ x in openCube d R, (h x - c) ^ 2 * Real.exp (-V x)
      ≤ κ * (CP * ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x)) :=
        mul_le_mul_of_nonneg_left hc hκ
    _ = CP * (κ * ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x)) := by ring

end RieszPoincare.Providers.PFTR
