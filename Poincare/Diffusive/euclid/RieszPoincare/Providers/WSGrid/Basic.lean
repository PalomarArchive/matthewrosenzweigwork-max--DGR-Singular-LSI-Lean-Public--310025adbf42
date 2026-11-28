import RieszPoincare.Providers.WSGrid.Steps
import RieszPoincare.Providers.WSLarge.ReplGap
import RieszPoincare.Providers.EuclidCondVar.GridIncrements

/-!
# Elementary facts for lane L3 on `ℝ^d` (E-44)

One-body carrier `σ = bpRef b = e^b dx`, the one-label law `ν_{X,i}` (`wsTagLaw`), the infinite
dyadic grid of `ℝ^d` (Tonelli partition, neighbourhood symmetry) and the finite cell support of a
compactly supported test.


* `ball_subset_cell` from `ball_subset_inter_cell` in
  `RieszPoincare/Providers/EuclidCondVar/GridIncrements.lean`
  (sha256 `c6367f4c3fec8482cb276c2dfe0331a54bfc806e5adb2be16f0bc547dc6a377b`): only the cell half
  is kept (no box `cellBox`/`openCube` membership);
* `bpRef_cell_pos` from `bulkSigma_cell_pos` (same file): `bulkSigma d N q ↦ bpRef b`,
  `q ↦ e^b`, no conditioning on `Ω_N`;
* `norm_sq_config'` / `norm_particlePosition_le'` from `norm_sq_config`
  (`RieszPoincare/Providers/WholeTail/OutwardDriftBounds.lean`, sha256
  `089d076dea2cd7753a1c473f4ce7673e1d1b11fa018d28de41132822bd64740d`) and `norm_particlePosition_le`
  (`RieszPoincare/Providers/EuclidLimFirst/FiniteN.lean`, sha256
  `bea2c3aee22e49c2643316221fe12e50dae8c09aaf1decfd4a20a900edc8e0d7`): verbatim up to names.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSGrid

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (side cellCenter euG cfgOf ofCfg continuous_cfgOf)

variable {d : ℕ}

/-! ### The one-label law -/

lemma wsTagPot_nonneg' {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β) (i : Fin N)
    (X : ParticleConfig d N) (z : OneParticle d) : 0 ≤ wsTagPot s bds β i X z :=
  mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg hbds (Real.rpow_nonneg (norm_nonneg _) _))

lemma measurable_wsTagPot {N : ℕ} (s bds β : ℝ) (i : Fin N) (X : ParticleConfig d N) :
    Measurable (wsTagPot s bds β i X) := by
  unfold wsTagPot euG
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul ((measurable_id.sub_const _).norm.pow_const _))

lemma exp_neg_wsTagPot_le_one {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β) (i : Fin N)
    (X : ParticleConfig d N) (z : OneParticle d) : Real.exp (-wsTagPot s bds β i X z) ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith [wsTagPot_nonneg' (s := s) hbds hβ i X z])

lemma integrable_exp_neg_wsTagPot {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β)
    (σ : Measure (OneParticle d)) [IsFiniteMeasure σ] (i : Fin N) (X : ParticleConfig d N) :
    Integrable (fun z => Real.exp (-wsTagPot s bds β i X z)) σ :=
  Integrable.of_bound (measurable_wsTagPot s bds β i X).neg.exp.aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_wsTagPot_le_one hbds hβ i X z)

/-- `ν_{X,i}` is a probability measure once `Z_{X,i} > 0`. -/
lemma isProb_wsTagLaw {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β)
    {b : OneParticle d → ℝ} [IsProbabilityMeasure (bpRef b)] (i : Fin N) (X : ParticleConfig d N)
    (hZ : 0 < wsTagZ s bds β b i X) : IsProbabilityMeasure (wsTagLaw s bds β b i X) := by
  constructor
  unfold wsTagLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_wsTagPot hbds hβ (bpRef b) i X).div_const _)
      (ae_of_all _ fun z => div_nonneg (Real.exp_pos _).le hZ.le), integral_div]
  show ENNReal.ofReal (wsTagZ s bds β b i X / wsTagZ s bds β b i X) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- `ν_{X,i} ≤ c₀⁻¹ σ` when `Z_{X,i} ≥ c₀ > 0` (the density `e^{-U}/Z` is `≤ Z⁻¹`). -/
lemma wsTagLaw_le_smul {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β)
    (b : OneParticle d → ℝ) (i : Fin N) (X : ParticleConfig d N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hZ : c₀ ≤ wsTagZ s bds β b i X) :
    wsTagLaw s bds β b i X ≤ ENNReal.ofReal c₀⁻¹ • bpRef b := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [wsTagLaw, withDensity_apply _ hS, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_mono' hS fun z _ => ENNReal.ofReal_le_ofReal ?_
  have hZ0 : 0 < wsTagZ s bds β b i X := hc₀.trans_le hZ
  rw [div_le_iff₀ hZ0]
  calc Real.exp (-wsTagPot s bds β i X z) ≤ 1 := exp_neg_wsTagPot_le_one hbds hβ i X z
    _ ≤ c₀⁻¹ * wsTagZ s bds β b i X := by
        rw [inv_mul_eq_div, le_div_iff₀ hc₀]; linarith

/-! ### Cells of the whole grid -/

lemma measurable_dyadicIndex_ws (j : ℕ) : Measurable fun x : OneParticle d => dyadicIndex j x := by
  refine measurable_pi_lambda _ fun k => ?_
  exact Int.measurable_floor.comp (measurable_const.mul
    ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable))

/-- Tonelli over the countable partition of `ℝ^d` into level-`L` cells. -/
lemma lintegral_eq_tsum_cells (L : ℕ) (μ : Measure (OneParticle d)) (f : OneParticle d → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑' γ : Fin d → ℤ, ∫⁻ x in dyadicCell d L γ, f x ∂μ := by
  rw [← lintegral_iUnion (measurableSet_dyadicCell d L) ?_]
  · have : (⋃ γ, dyadicCell d L γ) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨dyadicIndex L x, rfl⟩
    rw [this, Measure.restrict_univ]
  · intro γ γ' h
    exact Set.disjoint_left.2 fun x hx hx' => h ((show dyadicIndex L x = γ from hx).symm.trans hx')

lemma self_mem_cellNbhd (γ : Fin d → ℤ) : γ ∈ cellNbhd γ := by
  simp only [cellNbhd, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k; constructor <;> omega

lemma mem_cellNbhd_comm (γ γ' : Fin d → ℤ) : γ' ∈ cellNbhd γ ↔ γ ∈ cellNbhd γ' := by
  simp only [cellNbhd, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor <;> intro h k <;> have := h k <;> constructor <;> omega

/-- Symmetry of the neighbour relation in `∑_C ∑_{C' ∈ cellNbhd C}`. -/
lemma tsum_cellNbhd_swap (f : (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞) :
    ∑' γ, ∑ γ' ∈ cellNbhd γ, f γ' γ = ∑' γ, ∑ γ' ∈ cellNbhd γ, f γ γ' := by
  have e : ∀ (g : (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞) (γ : Fin d → ℤ),
      ∑ γ' ∈ cellNbhd γ, g γ γ' = ∑' γ', if γ' ∈ cellNbhd γ then g γ γ' else 0 := by
    intro g γ
    rw [tsum_eq_sum (s := cellNbhd γ) (fun γ' h => if_neg h)]
    exact Finset.sum_congr rfl fun γ' h => (if_pos h).symm
  rw [tsum_congr fun γ => e (fun γ γ' => f γ' γ) γ, tsum_congr fun γ => e f γ, ENNReal.tsum_comm]
  refine tsum_congr fun γ => tsum_congr fun γ' => ?_
  exact if_congr (mem_cellNbhd_comm γ' γ) rfl rfl

/-- The ball of radius `l/2` around the center of a cell lies in the cell. -/
lemma ball_subset_cell (L : ℕ) (κ : Fin d → ℤ) :
    Metric.ball (cellCenter L κ) (side L / 2) ⊆ dyadicCell d L κ := by
  set l := side L
  have h2 : (2 : ℝ) ^ L * l = 1 := by unfold l side; exact mul_inv_cancel₀ (by positivity)
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hk : ∀ k, (κ k : ℝ) * l < y k ∧ y k < ((κ k : ℝ) + 1) * l := by
    intro k
    have := PiLp.norm_apply_le (y - cellCenter L κ) k
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.sub_apply, cellCenter] at this
    have h3 := abs_lt.1 (this.trans_lt hy)
    constructor <;> nlinarith [h3.1, h3.2]
  show dyadicIndex L y = κ
  funext k
  obtain ⟨k1, k2⟩ := hk k
  simp only [dyadicIndex]
  rw [Int.floor_eq_iff]
  have e1 : (κ k : ℝ) = (κ k : ℝ) * l * 2 ^ L := by rw [mul_assoc, mul_comm l, h2, mul_one]
  have e2 : (κ k : ℝ) + 1 = ((κ k : ℝ) + 1) * l * 2 ^ L := by
    rw [mul_assoc, mul_comm l, h2, mul_one]
  constructor
  · have : (κ k : ℝ) * l * 2 ^ L ≤ y k * 2 ^ L := by nlinarith
    linarith
  · have : y k * 2 ^ L < ((κ k : ℝ) + 1) * l * 2 ^ L := by nlinarith
    linarith

/-- Every cell has positive `σ`-mass. -/
lemma bpRef_cell_pos {b : OneParticle d → ℝ} (hbm : Measurable b)
    (hint : ∫ x, Real.exp (b x) = 1) (L : ℕ) (κ : Fin d → ℤ) :
    0 < (bpRef b).real (dyadicCell d L κ) := by
  have hσ := bpRef_isProb hint
  have hl : 0 < side L := by unfold side; positivity
  have hpos : 0 < bpRef b (dyadicCell d L κ) := by
    refine lt_of_lt_of_le ?_ (measure_mono (ball_subset_cell L κ))
    rw [bpRef_eq_dens hint, withDensity_apply _ measurableSet_ball,
      lintegral_pos_iff_support (f := fun x => ENNReal.ofReal (Real.exp (b x)))
        (ENNReal.measurable_ofReal.comp hbm.exp)]
    have : Function.support (fun x => ENNReal.ofReal (Real.exp (b x))) = Set.univ :=
      Set.eq_univ_of_forall fun x => by simp [Real.exp_pos (b x)]
    rw [this, Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos _ _ (by positivity)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-! ### Finite cell support of a compactly supported test -/

lemma norm_sq_config' {N : ℕ} (X : ParticleConfig d N) :
    ‖X‖ ^ 2 = ∑ i, ‖ParticlePosition X i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma norm_particlePosition_le' {N : ℕ} (X : ParticleConfig d N) (i : Fin N) :
    ‖ParticlePosition X i‖ ≤ ‖X‖ := by
  have h := norm_sq_config' X
  have : ‖ParticlePosition X i‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [h]
    exact Finset.single_le_sum (f := fun j => ‖ParticlePosition X j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma norm_le_norm_cfgUpdate {N : ℕ} (X : ParticleConfig d N) (i : Fin N) (z : OneParticle d) :
    ‖z‖ ≤ ‖cfgUpdate X i z‖ := by
  have h := norm_particlePosition_le' (cfgUpdate X i z) i
  have e : ParticlePosition (cfgUpdate X i z) i = z := by
    show (Function.update (ofCfg X) i z) i = z
    simp
  rwa [e] at h

lemma continuous_cfgUpdate {N : ℕ} (X : ParticleConfig d N) (i : Fin N) :
    Continuous (cfgUpdate X i) :=
  continuous_cfgOf.comp (continuous_const.update i continuous_id)

/-- A function vanishing outside `B̄(0,R)` vanishes on all but finitely many cells. -/
lemma exists_finset_cells (L : ℕ) {g : OneParticle d → ℝ} {R : ℝ}
    (hR : ∀ x, g x ≠ 0 → ‖x‖ ≤ R) :
    ∃ E : Finset (Fin d → ℤ), ∀ γ ∉ E, ∀ x ∈ dyadicCell d L γ, g x = 0 := by
  set n : ℤ := ⌈(2 : ℝ) ^ L * R⌉
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-n) n, fun γ hγ x hx => ?_⟩
  by_contra hne
  have hxR := hR x hne
  apply hγ
  rw [Fintype.mem_piFinset]
  intro k
  have hk : ⌊(2 : ℝ) ^ L * x k⌋ = γ k := congrFun hx k
  have hxk : |x k| ≤ R := by
    have := PiLp.norm_apply_le x k
    rw [Real.norm_eq_abs] at this
    linarith
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  rw [abs_le] at hxk
  have hn : (2 : ℝ) ^ L * R ≤ (n : ℝ) := Int.le_ceil _
  rw [Finset.mem_Icc, ← hk]
  constructor
  · rw [Int.le_floor]; push_cast; nlinarith
  · have h3 := Int.floor_le ((2 : ℝ) ^ L * x k)
    have : ((⌊(2 : ℝ) ^ L * x k⌋ : ℤ) : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this

end RieszPoincare.Providers.WSGrid
