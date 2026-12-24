module

public import RieszPoincare.Providers.TorusPair.LatticeTools

@[expose] public section

/-!
# Lattice Riemann sums of continuous compactly supported functions

`∫ G(r⌊p/r⌋) dp = r^d ∑_k G(rk)` and the resulting error bound
`|r^d ∑_k G(rk) - ∫ G| ≤ η · vol(B(0, R+√d))` when `G` vanishes outside `B(0,R)` and has
oscillation `≤ η` at scale `δ ≥ r√d`.
-/

open MeasureTheory Real Finset

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- The lattice cell `{p : ⌊p_j / r⌋ = k_j ∀ j}`. -/
def cell (r : ℝ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ j, ⌊p j / r⌋ = k j}

/-- The lower-left lattice point `r⌊p/r⌋`. -/
noncomputable def stepPt (r : ℝ) (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  r • freqVec (fun j => ⌊p j / r⌋)

lemma cell_eq_preimage {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    cell r k = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ (fun j => Set.Ico (r * k j) (r * k j + r)) := by
  ext p
  simp only [cell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ico]
  refine forall_congr' fun j => ?_
  rw [Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

lemma measurableSet_cell {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) : MeasurableSet (cell r k) := by
  rw [cell_eq_preimage hr]
  exact (MeasurableSet.univ_pi fun j => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (ι := Fin d)).measurable

lemma volume_cell {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (cell r k) = r ^ d := by
  rw [Measure.real, cell_eq_preimage hr, (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun j => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp [ENNReal.toReal_prod, hr.le]

lemma mem_cell_iff {r : ℝ} (p : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    p ∈ cell r k ↔ (fun j => ⌊p j / r⌋) = k := by
  simp [cell, funext_iff]

lemma dist_stepPt_le {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin d)) :
    ‖p - stepPt r p‖ ≤ √d * r := by
  have hsq : ‖p - stepPt r p‖ ^ 2 ≤ d * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖(p - stepPt r p) j‖ ^ 2 ≤ ∑ _j : Fin d, r ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          simp only [stepPt, freqVec, PiLp.sub_apply, PiLp.smul_apply, PiLp.toLp_apply,
            smul_eq_mul, Real.norm_eq_abs, sq_abs]
          have h1 := Int.floor_le (p j / r)
          have h2 := Int.lt_floor_add_one (p j / r)
          rw [le_div_iff₀ hr] at h1
          rw [div_lt_iff₀ hr] at h2
          have : 0 ≤ p j - r * ⌊p j / r⌋ := by nlinarith
          have : p j - r * ⌊p j / r⌋ ≤ r := by nlinarith
          nlinarith
      _ = d * r ^ 2 := by simp
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ √d * r), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Step-function identity: for `G` vanishing outside `B(0,R)` and `M` large,
`G(r⌊p/r⌋) = ∑_{k ∈ box M} 1_{cell k}(p) G(rk)`. -/
lemma step_eq_sum {r : ℝ} (hr : 0 < r) {R : ℝ} (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : ∀ p, R < ‖p‖ → G p = 0) {M : ℕ} (hM : R < r * (M + 1)) (p : EuclideanSpace ℝ (Fin d)) :
    G (stepPt r p) = ∑ k ∈ intBox d M, (cell r k).indicator (fun _ => G (r • freqVec k)) p := by
  classical
  set k₀ : Fin d → ℤ := fun j => ⌊p j / r⌋
  have hcell : ∀ k, p ∈ cell r k ↔ k₀ = k := fun k => mem_cell_iff p k
  by_cases hk : k₀ ∈ intBox d M
  · rw [sum_eq_single_of_mem k₀ hk]
    · rw [Set.indicator_of_mem ((hcell k₀).2 rfl)]; rfl
    · intro k _ hne
      rw [Set.indicator_of_notMem]
      rw [hcell]; exact fun h => hne h.symm
  · have hz : G (stepPt r p) = 0 := by
      apply hG
      have := le_norm_freqVec_of_not_mem hk
      simp only [stepPt]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc R < r * (M + 1) := hM
        _ ≤ r * ‖freqVec k₀‖ := mul_le_mul_of_nonneg_left this hr.le
    rw [hz]
    symm
    refine sum_eq_zero fun k hk' => ?_
    rw [Set.indicator_of_notMem]
    rw [hcell]; rintro rfl; exact hk hk'

theorem integral_step {r : ℝ} (hr : 0 < r) {R : ℝ} (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : ∀ p, R < ‖p‖ → G p = 0) {M : ℕ} (hM : R < r * (M + 1)) :
    Integrable (fun p => G (stepPt r p)) ∧
    ∫ p, G (stepPt r p) = r ^ d * ∑ k ∈ intBox d M, G (r • freqVec k) := by
  have hfun : (fun p => G (stepPt r p)) = fun p =>
      ∑ k ∈ intBox d M, (cell r k).indicator (fun _ => G (r • freqVec k)) p :=
    funext (step_eq_sum hr G hG hM)
  have hint : ∀ k, Integrable ((cell r k).indicator (fun _ => G (r • freqVec k)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k => by
    refine (integrable_indicator_iff (measurableSet_cell hr k)).2 ?_
    refine integrableOn_const ?_
    have := volume_cell (d := d) hr k
    rw [Measure.real] at this
    intro htop
    rw [htop] at this
    simp at this
    exact absurd this.symm (pow_ne_zero _ hr.ne')
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun k _ => hint k, ?_⟩
  rw [integral_finset_sum _ fun k _ => hint k, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (measurableSet_cell hr k), volume_cell hr, smul_eq_mul]

/-- **Riemann-sum error bound.** -/
theorem riemann_error {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {R η δ : ℝ} (hη : 0 ≤ η)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (hGc : Continuous G) (hG : ∀ p, R < ‖p‖ → G p = 0)
    (hosc : ∀ p q : EuclideanSpace ℝ (Fin d), ‖p - q‖ ≤ δ → |G p - G q| ≤ η)
    (hrδ : √d * r ≤ δ) {M : ℕ} (hM : R < r * (M + 1)) :
    |r ^ d * ∑ k ∈ intBox d M, G (r • freqVec k) - ∫ p, G p| ≤
      η * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 (R + √d)) := by
  obtain ⟨hsi, hs⟩ := integral_step hr G hG hM
  have hGi : Integrable G := by
    refine hGc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ?_
    intro p hp
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    exact hG p hp
  rw [← hs, ← integral_sub hsi hGi]
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + √d)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) B ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hbi : Integrable (B.indicator fun _ => η) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_indicator_iff hB).2 (integrableOn_const hBfin)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbi (Filter.Eventually.of_forall fun p => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    have hd := dist_stepPt_le hr p
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp]
      rw [abs_sub_comm]
      exact hosc _ _ (hd.trans hrδ)
    · rw [Set.indicator_of_notMem hp]
      simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at hp
      have h1 : G p = 0 := hG p (by
        have : (0 : ℝ) ≤ √d := Real.sqrt_nonneg _
        linarith)
      have h2 : G (stepPt r p) = 0 := hG _ (by
        have := norm_sub_norm_le p (p - stepPt r p)
        rw [sub_sub_cancel] at this
        have : √(d : ℝ) * r ≤ √d := mul_le_of_le_one_right (Real.sqrt_nonneg _) hr1
        linarith)
      simp [h1, h2]
  · rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]

end RieszPoincare.Providers.TorusPair
