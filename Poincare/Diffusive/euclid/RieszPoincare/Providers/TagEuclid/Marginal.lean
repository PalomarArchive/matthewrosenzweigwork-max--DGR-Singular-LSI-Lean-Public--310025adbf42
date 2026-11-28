import RieszPoincare.Providers.TagEuclid.Model
import RieszPoincare.Providers.TagEuclid.Kernel

/-!
# Two-sided one-label marginal bounds (`pr:tag#marginal-lower`, `eq:conditional-tag-upper`)
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.TagEuclid

theorem referenceLaw_isProbability {d : ℕ} (q : OneParticle d → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∫ x, q x = 1) : IsProbabilityMeasure (ReferenceLaw (fun _ => 0) q) := by
  have hqi : Integrable q := Integrable.of_integral_ne_zero (by rw [hq1]; norm_num)
  constructor
  rw [referenceLaw_eq q hq1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hqi (Filter.Eventually.of_forall hq0), hq1,
    ENNReal.ofReal_one]

theorem referenceLaw_nullSingleton {d : ℕ} (hd : 1 ≤ d) (q : OneParticle d → ℝ)
    (hq1 : ∫ x, q x = 1) : NullSingletonClass (ReferenceLaw (fun _ => 0) q) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  constructor
  intro x
  rw [referenceLaw_eq q hq1]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- The hypothesis `K` is nonnegative. -/
theorem K_nonneg {d : ℕ} (s bds K : ℝ) (hb : 0 ≤ bds) (q : OneParticle d → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hK : ∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K) : 0 ≤ K := by
  obtain ⟨x, hx⟩ := hK.exists
  exact (integral_nonneg fun y => mul_nonneg (mul_nonneg hb
    (Real.rpow_nonneg (norm_nonneg _) _)) (hq0 y)).trans hx

theorem measurable_rieszG_left {d : ℕ} (s bds : ℝ) (y : OneParticle d) :
    Measurable fun x => rieszG s bds x y := by
  unfold rieszG
  exact measurable_const.mul ((measurable_id.sub measurable_const).norm.pow_const _)

/-- The convolution bound in the Lebesgue form used by the abstract gas. -/
theorem kernel_bound_ae {d : ℕ} (hd : 1 ≤ d) {s bds K : ℝ} (hb : 0 ≤ bds) (hs : 0 ≤ s) (hsd : s < d)
    (q : OneParticle d → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hK : ∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K) :
    ∀ᵐ y ∂(ReferenceLaw (fun _ => 0) q),
      ∫⁻ x, ENNReal.ofReal (rieszG s bds x y) ∂(ReferenceLaw (fun _ => 0) q) ≤
        ENNReal.ofReal K := by
  have hqi : Integrable q := Integrable.of_integral_ne_zero (by rw [hq1]; norm_num)
  have hint := ae_integrable_rpow_neg_mul hd hs hsd q hqm hq0 hqi
  rw [referenceLaw_eq q hq1]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [hK, hint] with y hy hiy
  have hiy' : Integrable (fun x => bds * ‖y - x‖ ^ (-s) * q x) := by
    simpa [mul_assoc] using hiy.const_mul bds
  rw [lintegral_withDensity_eq_lintegral_mul _ hqm.ennreal_ofReal
    (measurable_rieszG_left s bds y).ennreal_ofReal]
  calc ∫⁻ x, ((fun x => ENNReal.ofReal (q x)) * fun x => ENNReal.ofReal (rieszG s bds x y)) x
      = ∫⁻ x, ENNReal.ofReal (bds * ‖y - x‖ ^ (-s) * q x) := by
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (hq0 x), rieszG, norm_sub_rev]
        ring_nf
    _ = ENNReal.ofReal (∫ x, bds * ‖y - x‖ ^ (-s) * q x) := by
        rw [ofReal_integral_eq_lintegral_ofReal hiy' (Filter.Eventually.of_forall fun x =>
          mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)) (hq0 x))]
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hy

/-- `pr:tag#marginal-lower` together with `eq:conditional-tag-upper` for the frozen Euclidean law. -/
theorem marginal_bounds (d : ℕ) (hd : 2 ≤ d) (s bds B K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    (q : OneParticle d → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hK : ∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K) (i : Fin N) :
    ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) • ReferenceLaw (fun _ => 0) q ≤
        (GibbsLaw (N := N) (ReferenceLaw (fun _ => 0) q) s (s * bds * β) 0).map
          (fun X => ParticlePosition X i) ∧
      (GibbsLaw (N := N) (ReferenceLaw (fun _ => 0) q) s (s * bds * β) 0).map
          (fun X => ParticlePosition X i) ≤
        ENNReal.ofReal (Real.exp (B * K)) • ReferenceLaw (fun _ => 0) q := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : 1 ≤ d := by omega
  set ν := ReferenceLaw (fun _ => 0) q with hν
  have := referenceLaw_isProbability q hq0 hq1
  have := referenceLaw_nullSingleton hd1 q hq1
  have hK0 := K_nonneg s bds K hb.le q hq0 hK
  have hKae := kernel_bound_ae hd1 hb.le hs0.le hsd q hqm hq0 hq1 hK
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  set θ := β / ((m + 2 : ℕ) : ℝ) with hθdef
  have hθ : 0 ≤ θ := by positivity
  have hN' : (((m + 2 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
  have hθ1 : θ * ((m : ℝ) + 1) ≤ B := by
    rw [hθdef, hN', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hθ2 : θ * (m : ℝ) ≤ B := le_trans (by nlinarith) hθ1
  have hg := measurable_rieszG (d := d) s bds
  have hgs := rieszG_symm (d := d) s bds
  have hg0 := rieszG_nonneg (d := d) (s := s) hb.le
  have hZ0 := gasZ_ne_zero ν (rieszG s bds) hg hgs hg0 hθ hK0 hKae (m + 2)
  have hZtop : gasZ ν (rieszG s bds) θ (m + 2) ≠ ⊤ :=
    ((gasZ_le_one ν _ hg0 hθ _).trans_lt ENNReal.one_lt_top).ne
  have hZle : gasZ ν (rieszG s bds) θ (m + 2) ≤ gasZ ν (rieszG s bds) θ (m + 1) := by
    have := insert_upper ν (rieszG s bds) hg hgs hg0 hθ (0 : Fin (m + 2)) (fun _ => 1)
      measurable_const
    simpa [gasZ] using this
  set Z := gasZ ν (rieszG s bds) θ (m + 2) with hZdef
  constructor
  · rw [Measure.le_iff]
    intro A hA
    rw [gibbsLaw_map_apply hs0 hb hβ0 ν hZ0 i hA, Measure.smul_apply, smul_eq_mul]
    have hlow := marginal_lower ν (rieszG s bds) hg hgs hg0 hθ hK0 hKae (m := m) i
      (A.indicator 1) (measurable_one.indicator hA)
    rw [lintegral_indicator_one hA] at hlow
    set c := ENNReal.ofReal (Real.exp (-(θ * (m + 1) * K * Real.exp (θ * m * K))))
    have hexp : ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) ≤ c := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h1 : Real.exp (θ * m * K) ≤ Real.exp (B * K) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : θ * (m + 1) * K ≤ B * K := by nlinarith
      have := mul_le_mul h2 h1 (Real.exp_pos _).le (by nlinarith)
      nlinarith
    calc ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) * ν A
        ≤ Z⁻¹ * Z * (c * ν A) := by
          rw [ENNReal.inv_mul_cancel hZ0 hZtop, one_mul]; gcongr
      _ ≤ Z⁻¹ * gasZ ν (rieszG s bds) θ (m + 1) * (c * ν A) := by gcongr
      _ = Z⁻¹ * (c * gasZ ν (rieszG s bds) θ (m + 1) * ν A) := by ring
      _ ≤ _ := by gcongr
  · rw [Measure.le_iff]
    intro A hA
    rw [gibbsLaw_map_apply hs0 hb hβ0 ν hZ0 i hA, Measure.smul_apply, smul_eq_mul]
    have hup := marginal_upper ν (rieszG s bds) hg hgs hg0 hθ hK0 hKae (m := m + 1) i
      (A.indicator 1) (measurable_one.indicator hA)
    rw [lintegral_indicator_one hA] at hup
    have hexp : ENNReal.ofReal (Real.exp (θ * ((m + 1 : ℕ) : ℝ) * K)) ≤
        ENNReal.ofReal (Real.exp (B * K)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    calc Z⁻¹ * ∫⁻ Y, A.indicator 1 (Y i) * gasW (rieszG s bds) θ Y
          ∂(Measure.pi fun _ : Fin (m + 2) => ν)
        ≤ Z⁻¹ * (ENNReal.ofReal (Real.exp (θ * ((m + 1 : ℕ) : ℝ) * K)) * Z * ν A) := by
          gcongr
      _ = Z⁻¹ * Z * (ENNReal.ofReal (Real.exp (θ * ((m + 1 : ℕ) : ℝ) * K)) * ν A) := by ring
      _ ≤ _ := by rw [ENNReal.inv_mul_cancel hZ0 hZtop, one_mul]; gcongr

end RieszPoincare.Providers.TagEuclid
