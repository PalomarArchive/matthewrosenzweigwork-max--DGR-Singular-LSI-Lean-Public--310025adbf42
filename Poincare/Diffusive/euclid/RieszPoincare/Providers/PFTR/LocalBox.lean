import RieszPoincare.Providers.PFTR.CubeUniform
import RieszPoincare.Providers.WholeFTR.LocalBox

set_option autoImplicit false

/-!
# Fixed-number Poincaré on `D_R` for the quadratic-bounds class (L2514–L2515)

The one-body ratio on `[-R,R]^d` uses only `−A₁ ≤ V ≤ G|x| + Λ|x|²/2`.


same root. Blocks and their ONLY substitutions:

* `WholeFTR/LocalBox.lean` L135–L248 (file sha256 `568112f9beacfa9e56115e448eb169613108290291db0afcc5f721c4948780c3`):
  * `theorem refDensity_ratio` ↦ `theorem qb_refDensity_ratio`
  * `{V : OneParticle d → ℝ} (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) {R : ℝ}` ↦ `{V : OneParticle d → ℝ} (hV : QuadBoundsWell d lam Lam C₀ V) {R : ℝ}`
  * ` obtain ⟨hV1, hV2, hV3⟩ := hV⏎` ↦ ``
  * `neg_wellA1_le hV1 hlam hLam.le hC₀ hV2 hV3 h0 x` ↦ `qb_neg_wellA1_le hlam hV x`
  * `le_quadratic hV1 hlam hLam hC₀ hV2 hV3 h0 y` ↦ `hV.2.2.2.1 y`
  * `theorem local_box_poincare` ↦ `theorem qb_local_box_poincare`
  * `∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →` ↦ `∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →`
  * `referenceDensityBounds d lam Lam C₀` ↦ `qbReferenceDensityBounds d lam Lam C₀`
  * `fun β hβ hβB V hV h0 f hf hfc` ↦ `fun β hβ hβB V hV f hf hfc`
  * `q ∈ wellFamily d lam Lam C₀ := ⟨V, hV, h0, rfl⟩` ↦ `q ∈ qbFamily d lam Lam C₀ := ⟨V, hV, rfl⟩`
  * `refDensity_ratio hlam hLam hC₀ hV h0 hR.le` ↦ `qb_refDensity_ratio hlam hLam hC₀ hV hR.le`
-/

open MeasureTheory Filter Topology Metric Set ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.WholeFTR
open RieszPoincare.Providers.EuclidBulkCore (boxDensity bulkLaw_eq_volume volume_coord_eq_null
  volume_collision_null interactionWeight_eq_exp boxDensity_pos measurable_boxDensity)
open RieszPoincare.EuclidMacro (refDensity wellA1)

variable {d N : ℕ}

/-- One-body ratio of `q_V` on the closed cube `[-R,R]^d`. -/
theorem qb_refDensity_ratio {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    {V : OneParticle d → ℝ} (hV : QuadBoundsWell d lam Lam C₀ V) {R : ℝ}
    (hR : 0 ≤ R) {x y : OneParticle d} (hx : x ∈ closedCube d R) (hy : y ∈ closedCube d R) :
    refDensity V x ≤ Real.exp (wellA1 lam Lam C₀ +
      (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
        Lam / 2 * (R * Real.sqrt d) ^ 2)) * refDensity V y := by
  have hxl := qb_neg_wellA1_le hlam hV x
  have hyu := hV.2.2.2.1 y
  have hyn : ‖y‖ ≤ R * Real.sqrt d := by
    have := closedCube_subset_closedBall hR hy
    rwa [mem_closedBall, dist_zero_right] at this
  have hG : 0 ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) := Real.sqrt_nonneg _
  have hy2 : ‖y‖ ^ 2 ≤ (R * Real.sqrt d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
  have hVy : V y ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
      Lam / 2 * (R * Real.sqrt d) ^ 2 := by nlinarith
  unfold refDensity
  have hZ0 : 0 ≤ (∫ z, Real.exp (-V z))⁻¹ := inv_nonneg.2 (integral_nonneg fun _ => (Real.exp_pos _).le)
  calc (∫ z, Real.exp (-V z))⁻¹ * Real.exp (-V x)
      ≤ (∫ z, Real.exp (-V z))⁻¹ * (Real.exp (wellA1 lam Lam C₀ +
          (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
            Lam / 2 * (R * Real.sqrt d) ^ 2)) * Real.exp (-V y)) := by
        refine mul_le_mul_of_nonneg_left ?_ hZ0
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    _ = _ := by ring

/-- **Fixed-number Poincaré on `D_R`**, uniform in `β ∈ [0,B]` and the centred class. -/
theorem qb_local_box_poincare (hd : 2 ≤ d) {s b B lam Lam C₀ : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀) (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ X in cfgR d N R, (f X - (∫ Y in cfgR d N R, f Y ∂wholeLaw d N s b β V) /
          (wholeLaw d N s b β V).real (cfgR d N R)) ^ 2 ∂wholeLaw d N s b β V ≤
        C * PhysicalEnergy (wholeLaw d N s b β V) f := by
  have hd1 : 1 ≤ d := by omega
  set l : ℝ := 2 * R with hldef
  have hl : 0 < l := by positivity
  set Δ : ℝ := wellA1 lam Lam C₀ + (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
      Lam / 2 * (R * Real.sqrt d) ^ 2) with hΔ
  set D : ℝ := max (Real.exp Δ ^ N) (b * max B 0 / N * l ^ (-s)) with hDdef
  obtain ⟨C, hC0, hC⟩ := RieszPoincare.Providers.BulkCube.periodic_bulk_cube hd hs N D
  obtain ⟨qh, Cg, m, hm, hF1, -, -, -, -⟩ := qbReferenceDensityBounds d lam Lam C₀ hd hlam hLam hC₀
  refine ⟨C * l ^ 2, by positivity, fun β hβ hβB V hV f hf hfc => ?_⟩
  set q := refDensity V with hqdef
  have hqmem : q ∈ qbFamily d lam Lam C₀ := ⟨V, hV, rfl⟩
  obtain ⟨hq0, hq1, hqL⟩ := hF1 q hqmem
  have hqc : Continuous q := by
    simp only [hqdef, refDensity]; exact continuous_const.mul hV.1.continuous.neg.rexp
  have hP : wholeLaw d N s b β V = bulkLaw d N s b β q := (bulkLaw_refDensity N s b β V).symm
  rw [hP]
  obtain ⟨κ, hκ, hA⟩ := setIntegral_cfgR_eq (N := N) hd1 hs hb.le hβ hq0 hqc hq1 R
  set ρ := boxDensity d N s b β q
  have hρ0 : ∀ X, 0 < ρ X := boxDensity_pos hq0
  -- box data for the cube lemma
  set A : ℝ := b * β / N with hAdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg hb.le hβ) hNpos.le
  have hAD : A * l ^ (-s) ≤ D := by
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hl _).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hβB.trans (le_max_left _ _))
      hb.le) hNpos.le
  set mq : ParticleConfig d N → ℝ := fun X => ∏ i, q (ParticlePosition X i) with hmqdef
  have hmq_m : Measurable mq := Finset.measurable_prod _ fun i _ =>
    hqc.measurable.comp (TagEuclid.measurable_particlePosition i)
  have hmq_pos : ∀ X ∈ boxR d N R, 0 < mq X := fun X _ => Finset.prod_pos fun i _ => hq0 _
  have hmq_rat : ∀ X ∈ boxR d N R, ∀ Y ∈ boxR d N R, mq X ≤ D * mq Y := by
    intro X hX Y hY
    calc mq X ≤ ∏ i, (Real.exp Δ * q (ParticlePosition Y i)) :=
          Finset.prod_le_prod (fun i _ => (hq0 _).le) fun i _ =>
            qb_refDensity_ratio hlam hLam hC₀ hV hR.le (mem_boxR_coord hX i) (mem_boxR_coord hY i)
      _ = Real.exp Δ ^ N * mq Y := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ D * mq Y := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun i _ => (hq0 _).le)
  have hcube := hC N le_rfl l hl (fun _ => -R) A hA0 hAD mq hmq_m hmq_pos hmq_rat f
    (hf.of_le (by simp))
  change ∫ X in boxR d N R, (f X - (∫ Y in boxR d N R, f Y * ρ Y) / ∫ Y in boxR d N R, ρ Y) ^ 2 *
      ρ X ≤ C * l ^ 2 * ∫ X in boxR d N R, ‖gradient f X‖ ^ 2 * ρ X at hcube
  -- the mean
  set mρ := (∫ Y in boxR d N R, f Y * ρ Y) / ∫ Y in boxR d N R, ρ Y
  have hreal : (bulkLaw d N s b β q).real (cfgR d N R) = κ * ∫ X in boxR d N R, ρ X := by
    have := hA fun _ => 1
    simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul] at this
    exact this
  have hmean : (∫ Y in cfgR d N R, f Y ∂bulkLaw d N s b β q) /
      (bulkLaw d N s b β q).real (cfgR d N R) = mρ := by
    rw [hA f, hreal, mul_div_mul_left _ _ hκ.ne']
  rw [hmean, hA (fun X => (f X - mρ) ^ 2)]
  have hgrad : ∫ X in cfgR d N R, ‖gradient f X‖ ^ 2 ∂bulkLaw d N s b β q ≤
      PhysicalEnergy (bulkLaw d N s b β q) f := by
    have : IsProbabilityMeasure (bulkLaw d N s b β q) :=
      (RieszPoincare.Providers.Norm.gibbsLaw_density_isProbability (N := N)
        (by omega) hs (by positivity) q (fun x => (hq0 x).le) hq1).1
    have hgc : HasCompactSupport (gradient f) :=
      (hfc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ _).symm) (by simp)
    obtain ⟨Cf, hCf⟩ := (continuous_gradient_of_contDiff hf).bounded_above_of_compact_support hgc
    refine setIntegral_le_integral ?_ (ae_of_all _ fun X => sq_nonneg _)
    refine Integrable.of_bound ((continuous_gradient_of_contDiff hf).norm.pow 2).aestronglyMeasurable
      (Cf ^ 2) (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCf X) 2
  have hgrad' := hA (fun X => ‖gradient f X‖ ^ 2)
  calc κ * ∫ X in boxR d N R, (f X - mρ) ^ 2 * ρ X
      ≤ κ * (C * l ^ 2 * ∫ X in boxR d N R, ‖gradient f X‖ ^ 2 * ρ X) :=
        mul_le_mul_of_nonneg_left hcube hκ.le
    _ = C * l ^ 2 * ∫ X in cfgR d N R, ‖gradient f X‖ ^ 2 ∂bulkLaw d N s b β q := by
        rw [hgrad']; ring
    _ ≤ C * l ^ 2 * PhysicalEnergy (bulkLaw d N s b β q) f :=
        mul_le_mul_of_nonneg_left hgrad (by positivity)

end RieszPoincare.Providers.PFTR
