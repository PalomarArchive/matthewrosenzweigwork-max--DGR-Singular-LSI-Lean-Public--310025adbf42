import RieszPoincare.Providers.EuclidFourier.ShearAnnulus

/-!
# Physical properties of the annular shear kernel `negT` and its diagonal cutoff

* `abs_negT_le`: `|negT s R z| ≤ c_K (2R)² |z|^{-s}` (`O_R(|z|^{-s})`, source L2595);
* `continuousAt_negT`: continuity off the origin;
* `cutK δ`: `negT · φ_δ`, `φ_δ = 0` on `|z| ≤ δ`, `1` on `|z| ≥ 2δ`; continuous and bounded,
  with `|negT − cutK δ| ≤ c_K(2R)²(2δ)^{t−s}|z|^{-t}` (the uniform diagonal error, L2671–L2678).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RieszPoincare.EuclidFourier

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimReg

variable {d : ℕ}

/-- `c_K = s(d−1) + s(s+2)`. -/
noncomputable def cK (d : ℕ) (s : ℝ) : ℝ := s * ((d : ℝ) - 1) + s * (s + 2)

lemma cK_nonneg {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) : 0 ≤ cK d s := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold cK; have : 0 ≤ (d : ℝ) - 1 := by linarith
  positivity

lemma abs_negT_le {s R : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (z : OneParticle d) :
    |negT s R z| ≤ cK d s * (2 * R) ^ 2 * ‖z‖ ^ (-s) := by
  have hC : 0 ≤ cK d s * (2 * R) ^ 2 * ‖z‖ ^ (-s) :=
    mul_nonneg (mul_nonneg (cK_nonneg hs hd) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hb : ‖∫ k in freqAnnulus R, shearK s k z‖ ≤
      cK d s * (2 * R) ^ 2 * ‖z‖ ^ (-s) * volume.real (freqAnnulus (d := d) R) := by
    refine norm_setIntegral_le_of_norm_le_const (volume_freqAnnulus_lt_top R) fun k hk => ?_
    rw [Real.norm_eq_abs]
    refine (abs_shearK_le hs hd k z).trans ?_
    have : ‖k‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.2 2
    have := Real.rpow_nonneg (norm_nonneg z) (-s)
    have := cK_nonneg (d := d) hs hd
    unfold cK at *
    gcongr
  unfold negT
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg), ← Real.norm_eq_abs]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := freqAnnulus (d := d) R)) with h | h
  · rw [← h, inv_zero, zero_mul]; exact hC
  · calc (volume.real (freqAnnulus (d := d) R))⁻¹ * ‖∫ k in freqAnnulus R, shearK s k z‖
        ≤ (volume.real (freqAnnulus (d := d) R))⁻¹ *
          (cK d s * (2 * R) ^ 2 * ‖z‖ ^ (-s) * volume.real (freqAnnulus (d := d) R)) := by gcongr
      _ = _ := by field_simp

lemma shearK_zero (s : ℝ) (k : OneParticle d) : shearK s k 0 = 0 := by simp [shearK]

lemma negT_zero (s R : ℝ) : negT (d := d) s R 0 = 0 := by simp [negT, shearK_zero]

lemma proj_neg (k z : OneParticle d) : proj k (-z) = proj k z := by simp [proj]

lemma negT_neg (s R : ℝ) (z : OneParticle d) : negT s R (-z) = negT s R z := by
  unfold negT
  congr 2; funext k
  simp [shearK, proj_neg, inner_neg_right, Real.cos_neg]

lemma continuousAt_shearK {s : ℝ} (k : OneParticle d) {z₀ : OneParticle d} (hz : z₀ ≠ 0) :
    ContinuousAt (shearK s k) z₀ := by
  have hn : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.2 hz
  unfold shearK proj
  have h1 : ContinuousAt (fun z : OneParticle d => ‖z‖ ^ (-s - 2)) z₀ :=
    continuous_norm.continuousAt.rpow_const (Or.inl hn)
  have h2 : ContinuousAt (fun z : OneParticle d => ‖z‖ ^ (-s - 4)) z₀ :=
    continuous_norm.continuousAt.rpow_const (Or.inl hn)
  have h3 : Continuous fun z : OneParticle d => 2 * (1 - Real.cos ⟪k, z⟫) := by fun_prop
  have h4 : Continuous fun z : OneParticle d => ‖z‖ ^ 2 - ⟪k, z⟫ ^ 2 / ‖k‖ ^ 2 := by fun_prop
  exact h3.continuousAt.mul ((continuousAt_const.mul h1).sub
    ((continuousAt_const.mul h4.continuousAt).mul h2))

lemma continuousAt_negT {s R : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) {z₀ : OneParticle d}
    (hz : z₀ ≠ 0) : ContinuousAt (negT s R) z₀ := by
  have hz0 : 0 < ‖z₀‖ := norm_pos_iff.2 hz
  unfold negT
  refine continuousAt_const.mul ?_
  haveI : IsFiniteMeasure (volume.restrict (freqAnnulus (d := d) R)) :=
    isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
  refine continuousAt_of_dominated (bound := fun _ => cK d s * (2 * R) ^ 2 * (‖z₀‖ / 2) ^ (-s))
    ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun z =>
      ((measurable_shearK_uncurry (d := d) s).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · have hev : ∀ᶠ z in 𝓝 z₀, ‖z₀‖ / 2 < ‖z‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hev] with z hzz
    filter_upwards [ae_restrict_mem (measurableSet_freqAnnulus R)] with k hk
    rw [Real.norm_eq_abs]
    refine (abs_shearK_le hs hd k z).trans ?_
    have hk2 : ‖k‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.2 2
    have hzs : ‖z‖ ^ (-s) ≤ (‖z₀‖ / 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hzz.le (by linarith)
    have := cK_nonneg (d := d) hs hd
    have := Real.rpow_nonneg (norm_nonneg z) (-s)
    unfold cK at *
    calc (s * ((d : ℝ) - 1) + s * (s + 2)) * ‖k‖ ^ 2 * ‖z‖ ^ (-s)
        ≤ (s * ((d : ℝ) - 1) + s * (s + 2)) * (2 * R) ^ 2 * ‖z‖ ^ (-s) := by gcongr
      _ ≤ _ := by gcongr
  · exact Eventually.of_forall fun k => continuousAt_shearK k hz

/-- Cutoff `φ_δ(z) = min(1, max(0, |z|/δ − 1))`. -/
noncomputable def cutφ (δ : ℝ) (z : OneParticle d) : ℝ := min 1 (max 0 (‖z‖ / δ - 1))

lemma cutφ_nonneg (δ : ℝ) (z : OneParticle d) : 0 ≤ cutφ δ z :=
  le_min zero_le_one (le_max_left _ _)

lemma cutφ_le_one (δ : ℝ) (z : OneParticle d) : cutφ δ z ≤ 1 := min_le_left _ _

lemma cutφ_eq_zero {δ : ℝ} (hδ : 0 < δ) {z : OneParticle d} (hz : ‖z‖ ≤ δ) : cutφ δ z = 0 := by
  unfold cutφ
  have : ‖z‖ / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hδ]; exact hz
  rw [max_eq_left this, min_eq_right zero_le_one]

lemma cutφ_eq_one {δ : ℝ} (hδ : 0 < δ) {z : OneParticle d} (hz : 2 * δ ≤ ‖z‖) : cutφ δ z = 1 := by
  unfold cutφ
  have : 1 ≤ ‖z‖ / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

lemma continuous_cutφ (δ : ℝ) : Continuous (cutφ (d := d) δ) := by unfold cutφ; fun_prop

/-- The cut-off annular kernel `negT · φ_δ`. -/
noncomputable def cutK (s R δ : ℝ) (z : OneParticle d) : ℝ := negT s R z * cutφ δ z

lemma continuous_cutK {s R δ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ) :
    Continuous (cutK (d := d) s R δ) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hev : ∀ᶠ y in 𝓝 (0 : OneParticle d), ‖y‖ < δ :=
      continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(0 : OneParticle d)‖ < δ by rw [norm_zero]; exact hδ))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hev] with y hy
    simp [cutK, cutφ_eq_zero hδ hy.le]
  · exact (continuousAt_negT hs hd hR hz).mul (continuous_cutφ δ).continuousAt

lemma abs_cutK_le {s R δ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ)
    (z : OneParticle d) : |cutK s R δ z| ≤ cK d s * (2 * R) ^ 2 * δ ^ (-s) := by
  have hC := cK_nonneg (d := d) hs hd
  unfold cutK
  rw [abs_mul, abs_of_nonneg (cutφ_nonneg δ z)]
  by_cases hz : ‖z‖ ≤ δ
  · rw [cutφ_eq_zero hδ hz, mul_zero]; positivity
  · push Not at hz
    have hz0 : 0 < ‖z‖ := lt_trans hδ hz
    calc |negT s R z| * cutφ δ z ≤ (cK d s * (2 * R) ^ 2 * ‖z‖ ^ (-s)) * 1 :=
          mul_le_mul (abs_negT_le hs hd hR z) (cutφ_le_one δ z) (cutφ_nonneg δ z)
            (by positivity)
      _ ≤ cK d s * (2 * R) ^ 2 * δ ^ (-s) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hz.le (by linarith))
            (by positivity)

/-- **Uniform diagonal error.** -/
lemma abs_negT_sub_cutK_le {s R δ t : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ)
    (hst : s ≤ t) (z : OneParticle d) :
    |negT s R z - cutK s R δ z| ≤ cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t - s) * ‖z‖ ^ (-t) := by
  have hC := cK_nonneg (d := d) hs hd
  have e : negT s R z - cutK s R δ z = negT s R z * (1 - cutφ δ z) := by unfold cutK; ring
  rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 1 - cutφ δ z by linarith [cutφ_le_one δ z])]
  by_cases hfar : 2 * δ ≤ ‖z‖
  · rw [cutφ_eq_one hδ hfar, sub_self, mul_zero]
    have := Real.rpow_nonneg (norm_nonneg z) (-t)
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ) (t - s)
    positivity
  · push Not at hfar
    by_cases hz : z = 0
    · subst hz; simp [negT_zero]
      have := Real.rpow_nonneg (norm_nonneg (0 : OneParticle d)) (-t)
      have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ) (t - s)
      positivity
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : ‖z‖ ^ (-s) ≤ (2 * δ) ^ (t - s) * ‖z‖ ^ (-t) := by
      have : ‖z‖ ^ (-s) = ‖z‖ ^ (t - s) * ‖z‖ ^ (-t) := by
        rw [← Real.rpow_add hz0]; congr 1; ring
      rw [this]
      gcongr
    calc |negT s R z| * (1 - cutφ δ z) ≤ (cK d s * (2 * R) ^ 2 * ‖z‖ ^ (-s)) * 1 :=
          mul_le_mul (abs_negT_le hs hd hR z) (by linarith [cutφ_nonneg δ z])
            (by linarith [cutφ_le_one δ z]) (by positivity)
      _ ≤ cK d s * (2 * R) ^ 2 * ((2 * δ) ^ (t - s) * ‖z‖ ^ (-t)) := by
          rw [mul_one]; gcongr
      _ = _ := by ring

lemma cutK_zero (s R δ : ℝ) : cutK (d := d) s R δ 0 = 0 := by simp [cutK, negT_zero]

end RieszPoincare.EuclidFourier
