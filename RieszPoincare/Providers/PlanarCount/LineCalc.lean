module

public import RieszPoincare.Providers.PlanarCount.KernelBounds
public import RieszPoincare.Providers.PlanarMain.Count.ARank

@[expose] public section

/-!
# One-dimensional calculus for the counting velocity (App. B, `eq:div`)

* `integral_velocity_add_nonpos`: the 1D IBP of `Common` in the form `∫₀¹ (Φ' V + Φ D) ≤ 0`;
* `hasDerivAt_binRamp`, `hasDerivAt_binCorr`: the ramps `F_ℓ` and `A = ∑ p_ℓ F_ℓ - t` off the
  grid `ℤ/J`, with a.e. derivative `binCorrDeriv`;
* `binCorrDeriv_eq`: off the grid, `A' = J p_{ℓ(t)} - 1` (`∂_{t_i} A_i = r⁻¹ p^{-i}_{ℓ(i)} - 1`);
* `contDiff_kernel_path`, `contDiff_pairEnergy_line`: smoothness along collision-free lines.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
open RieszPoincareDraft (torusProj)
open RieszPoincare.Providers.Planar (binRamp binCorr binIndex)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma rep_coe (x : ℝ) : (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ) = Int.fract x := by
  rw [AddCircle.coe_equivIco_mk_apply]; simp

/-- Integrability of the combined 1D integrand. -/
theorem intervalIntegrable_velocity_integrand {ι : Type*} {Φ a G G' : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (ha : ContDiff ℝ 1 a) (hG : Continuous G)
    (hG'i : IntervalIntegrable G' volume 0 1) (w : ℝ) (s : Finset ι) (c : ι → ℝ) :
    IntervalIntegrable (fun u => deriv Φ u *
        (a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j)))) +
      Φ u * (deriv a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))) +
          a u * (G' u - w * s.card))) volume 0 1 := by
  have hcΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hca' : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hW : IntervalIntegrable (fun u => G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j)))
      volume 0 1 := by
    refine (hG.intervalIntegrable _ _).add ?_
    refine ((IntervalIntegrable.sum s fun j _ => intervalIntegrable_sawtooth (c j)).const_mul
      w).congr fun u _ => by simp [Finset.sum_apply]
  have i1 : IntervalIntegrable (fun u => deriv Φ u *
      (a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))))) volume 0 1 :=
    (hW.continuousOn_mul (hcΦ'.mul ha.continuous).continuousOn).congr fun u _ => by
      simp only [Pi.mul_apply]; ring
  have i2 : IntervalIntegrable (fun u => Φ u * (deriv a u *
      (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))) + a u * (G' u - w * s.card)))
      volume 0 1 := by
    have h1 := hW.continuousOn_mul (hΦ.continuous.mul hca').continuousOn
    have h2 := (hG'i.sub (intervalIntegrable_const (c := w * (s.card : ℝ)))).continuousOn_mul
      (hΦ.continuous.mul ha.continuous).continuousOn
    refine (h1.add h2).congr fun u _ => ?_
    simp only [Pi.mul_apply]; ring
  exact i1.add i2

/-- **1D IBP, combined form**: `∫₀¹ (Φ' V + Φ D) ≤ 0`. -/
theorem integral_velocity_add_nonpos {ι : Type*} {Φ a G G' : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦp : Function.Periodic Φ 1) (ha : ContDiff ℝ 1 a) (hap : Function.Periodic a 1)
    (hΦ0 : ∀ u, 0 ≤ Φ u) (ha0 : ∀ u, 0 ≤ a u)
    (hG : Continuous G) (hG01 : G 0 = G 1) {S : Set ℝ} (hS : S.Countable)
    (hGd : ∀ x ∈ Ioo (0 : ℝ) 1 \ S, HasDerivAt G (G' x) x)
    (hG'i : IntervalIntegrable G' volume 0 1) (w : ℝ) (hw : 0 ≤ w) (s : Finset ι)
    (c : ι → ℝ) :
    ∫ u in (0 : ℝ)..1, (deriv Φ u *
        (a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j)))) +
      Φ u * (deriv a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))) +
          a u * (G' u - w * s.card))) ≤ 0 := by
  have hcΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hca' : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hW : IntervalIntegrable (fun u => G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j)))
      volume 0 1 := by
    refine (hG.intervalIntegrable _ _).add ?_
    refine ((IntervalIntegrable.sum s fun j _ => intervalIntegrable_sawtooth (c j)).const_mul
      w).congr fun u _ => by simp [Finset.sum_apply]
  have i1 : IntervalIntegrable (fun u => deriv Φ u *
      (a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))))) volume 0 1 :=
    (hW.continuousOn_mul (hcΦ'.mul ha.continuous).continuousOn).congr fun u _ => by
      simp only [Pi.mul_apply]; ring
  have i2 : IntervalIntegrable (fun u => Φ u * (deriv a u *
      (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))) + a u * (G' u - w * s.card)))
      volume 0 1 := by
    have h1 := hW.continuousOn_mul (hΦ.continuous.mul hca').continuousOn
    have h2 := (hG'i.sub (intervalIntegrable_const (c := w * (s.card : ℝ)))).continuousOn_mul
      (hΦ.continuous.mul ha.continuous).continuousOn
    refine (h1.add h2).congr fun u _ => ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring
  rw [intervalIntegral.integral_add i1 i2]
  have := integral_deriv_mul_velocity_le hΦ hΦp ha hap hΦ0 ha0 hG hG01 hS hGd hG'i w hw s c
  linarith

/-! ### The ramps off the grid -/

/-- A.e. derivative of the ramp `F_ℓ`. -/
noncomputable def rampDeriv (J : ℕ) (ℓ : Fin J) (u : ℝ) : ℝ :=
  if (ℓ : ℝ) < J * u ∧ J * u < ℓ + 1 then J else 0

/-- A.e. derivative of `A = ∑ p_ℓ F_ℓ - t`. -/
noncomputable def binCorrDeriv (J : ℕ) (p : Fin J → ℝ) (u : ℝ) : ℝ :=
  ∑ ℓ, p ℓ * rampDeriv J ℓ u - 1

lemma measurable_rampDeriv (J : ℕ) (ℓ : Fin J) : Measurable (rampDeriv J ℓ) := by
  unfold rampDeriv
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const (measurable_const.mul measurable_id)).inter
    (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)

lemma measurable_binCorrDeriv (J : ℕ) (p : Fin J → ℝ) : Measurable (binCorrDeriv J p) := by
  unfold binCorrDeriv
  exact (Finset.measurable_sum _ fun ℓ _ => measurable_const.mul (measurable_rampDeriv J ℓ)).sub
    measurable_const

lemma abs_binCorrDeriv_le (J : ℕ) (p : Fin J → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    (u : ℝ) : |binCorrDeriv J p u| ≤ J + 1 := by
  unfold binCorrDeriv
  have h0 : 0 ≤ ∑ ℓ, p ℓ * rampDeriv J ℓ u := Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (hp0 ℓ) (by unfold rampDeriv; split_ifs <;> positivity)
  have h1 : ∑ ℓ, p ℓ * rampDeriv J ℓ u ≤ J := by
    calc ∑ ℓ, p ℓ * rampDeriv J ℓ u ≤ ∑ ℓ, p ℓ * J := Finset.sum_le_sum fun ℓ _ =>
          mul_le_mul_of_nonneg_left (by unfold rampDeriv; split_ifs <;> simp) (hp0 ℓ)
      _ = J := by rw [← Finset.sum_mul, hp1, one_mul]
  rw [abs_le]; constructor <;> linarith

lemma continuous_binRamp (J : ℕ) (ℓ : Fin J) : Continuous (binRamp J ℓ) := by
  unfold binRamp; fun_prop

lemma continuous_binCorr (J : ℕ) (p : Fin J → ℝ) : Continuous (binCorr J p) := by
  unfold binCorr
  exact (continuous_finset_sum _ fun ℓ _ => continuous_const.mul (continuous_binRamp J ℓ)).sub
    continuous_id

theorem hasDerivAt_binRamp (J : ℕ) (ℓ : Fin J) (u : ℝ) (h1 : (J : ℝ) * u ≠ ℓ)
    (h2 : (J : ℝ) * u ≠ ℓ + 1) : HasDerivAt (binRamp J ℓ) (rampDeriv J ℓ u) u := by
  have hc : Continuous fun t : ℝ => (J : ℝ) * t := continuous_const.mul continuous_id
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · -- left of the ramp: locally `0`
    have hev : binRamp J ℓ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hlt] with t ht
      unfold binRamp; rw [max_eq_right (by linarith)]; simp
    have hd : rampDeriv J ℓ u = 0 := by unfold rampDeriv; rw [if_neg]; rintro ⟨h, -⟩; linarith
    rw [hd]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · -- on the ramp: locally `J t - ℓ`
      have hev : binRamp J ℓ =ᶠ[𝓝 u] fun t => (J : ℝ) * t - ℓ := by
        filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hgt,
          (isOpen_lt hc continuous_const).mem_nhds hlt2] with t ht1 ht2
        unfold binRamp; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have hd : rampDeriv J ℓ u = J := by unfold rampDeriv; rw [if_pos ⟨hgt, hlt2⟩]
      rw [hd]
      have := ((hasDerivAt_id u).const_mul (J : ℝ)).sub_const (ℓ : ℝ)
      simp only [mul_one] at this
      exact this.congr_of_eventuallyEq hev
    · -- right of the ramp: locally `1`
      have hev : binRamp J ℓ =ᶠ[𝓝 u] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hgt2] with t ht
        unfold binRamp; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      have hd : rampDeriv J ℓ u = 0 := by unfold rampDeriv; rw [if_neg]; rintro ⟨-, h⟩; linarith
      rw [hd]; exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

/-- The grid `ℤ / J`. -/
def binGrid (J : ℕ) : Set ℝ := Set.range fun m : ℤ => (m : ℝ) / J

lemma binGrid_countable (J : ℕ) : (binGrid J).Countable := Set.countable_range _

lemma mul_ne_int_of_not_mem_binGrid {J : ℕ} (hJ : 0 < J) {u : ℝ} (hu : u ∉ binGrid J) (m : ℤ) :
    (J : ℝ) * u ≠ m := by
  intro h
  apply hu
  refine ⟨m, ?_⟩
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp only
  rw [← h]; field_simp

theorem hasDerivAt_binCorr {J : ℕ} (hJ : 0 < J) (p : Fin J → ℝ) (κ : ℝ) {u : ℝ}
    (hu : u ∉ binGrid J) :
    HasDerivAt (fun t => binCorr J p t + κ) (binCorrDeriv J p u) u := by
  unfold binCorr binCorrDeriv
  have h := HasDerivAt.sum (u := Finset.univ) fun ℓ _ =>
    (hasDerivAt_binRamp J ℓ u (by exact_mod_cast mul_ne_int_of_not_mem_binGrid hJ hu ℓ)
      (by exact_mod_cast mul_ne_int_of_not_mem_binGrid hJ hu ((ℓ : ℤ) + 1))).const_mul (p ℓ)
  have := ((h.sub (hasDerivAt_id u)).add_const κ)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [Finset.sum_apply]

lemma binCorr_zero (J : ℕ) (p : Fin J → ℝ) : binCorr J p 0 = 0 := by
  unfold binCorr binRamp
  simp only [mul_zero, zero_sub, sub_zero]
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  rw [max_eq_right (by simp)]; simp

lemma binCorr_one (J : ℕ) (p : Fin J → ℝ) (hp1 : ∑ ℓ, p ℓ = 1) : binCorr J p 1 = 0 := by
  unfold binCorr binRamp
  have : ∀ ℓ : Fin J, min (max ((J : ℝ) - ℓ) 0) 1 = 1 := by
    intro ℓ
    have : (ℓ : ℝ) + 1 ≤ J := by exact_mod_cast ℓ.isLt
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  simp only [mul_one, this, hp1, sub_self]

/-- Off the grid, `A' = J p_{ℓ(u)} - 1`. -/
theorem binCorrDeriv_eq (J : ℕ) [NeZero J] (p : Fin J → ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hu : u ∉ binGrid J) : binCorrDeriv J p u = J * p (binIndex J u) - 1 := by
  have hJ : 0 < J := NeZero.pos J
  obtain ⟨hlo, hhi⟩ := RieszPoincare.Providers.Planar.binIndex_spec J u hu0 hu1
  have hne := mul_ne_int_of_not_mem_binGrid hJ hu (binIndex J u : ℕ)
  have hlo' : ((binIndex J u : ℕ) : ℝ) < J * u := lt_of_le_of_ne hlo (by exact_mod_cast hne.symm)
  unfold binCorrDeriv
  rw [Finset.sum_eq_single (binIndex J u)]
  · unfold rampDeriv; rw [if_pos ⟨hlo', hhi⟩]; ring
  · intro ℓ _ hℓ
    unfold rampDeriv
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    apply hℓ
    have a1 : (ℓ : ℕ) < (binIndex J u : ℕ) + 1 := by
      have : (ℓ : ℝ) < (binIndex J u : ℕ) + 1 := by linarith
      exact_mod_cast this
    have a2 : (binIndex J u : ℕ) < (ℓ : ℕ) + 1 := by
      have : ((binIndex J u : ℕ) : ℝ) < (ℓ : ℕ) + 1 := by linarith
      exact_mod_cast this
    exact Fin.ext (by omega)
  · simp

/-! ### Smoothness along collision-free lines -/

theorem contDiff_riesz_path (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) (y₀ : E d) (k : Fin d) (κ : ℝ)
    (hne : ∀ u : ℝ, torusProj d (y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ)) ≠ 0) :
    ContDiff ℝ ∞ (fun u : ℝ =>
      RieszKernel d s a 0 (torusProj d (y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ)))) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hpath : ContDiff ℝ ∞ (fun u : ℝ => y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ)) :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  exact ((riesz_contDiffOn d s a hsd).contDiffAt
    ((isOpen_torusProj_ne_zero d).mem_nhds (hne u))).comp u hpath.contDiffAt

theorem contDiff_riesz_line (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) (x₀ c : UnitAddTorus (Fin d))
    (k : Fin d) (o : ℝ) (hne : ∀ u : ℝ, Function.update x₀ k ((o * u : ℝ) : UnitAddCircle) - c ≠ 0) :
    ContDiff ℝ ∞ (fun u : ℝ =>
      RieszKernel d s a 0 (Function.update x₀ k ((o * u : ℝ) : UnitAddCircle) - c)) := by
  have h := contDiff_riesz_path d s a hsd
    (RieszPoincare.Providers.TorusPair.shortLift d x₀ - RieszPoincare.Providers.TorusPair.shortLift d c -
      (RieszPoincare.Providers.TorusPair.shortLift d x₀ k) • EuclideanSpace.single k 1) k o
    (fun u => by rw [torusProj_line]; exact hne u)
  simpa only [torusProj_line] using h

theorem contDiff_riesz_line' (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) (x₀ c : UnitAddTorus (Fin d))
    (k : Fin d) (o : ℝ) (hne : ∀ u : ℝ, c - Function.update x₀ k ((o * u : ℝ) : UnitAddCircle) ≠ 0) :
    ContDiff ℝ ∞ (fun u : ℝ =>
      RieszKernel d s a 0 (c - Function.update x₀ k ((o * u : ℝ) : UnitAddCircle))) := by
  have h := contDiff_riesz_path d s a hsd
    (RieszPoincare.Providers.TorusPair.shortLift d c - RieszPoincare.Providers.TorusPair.shortLift d x₀ +
      (RieszPoincare.Providers.TorusPair.shortLift d x₀ k) • EuclideanSpace.single k 1) k (-o)
    (fun u => by rw [show -o * u = -1 * (o * u) by ring, torusProj_line']; exact hne u)
  have hfun : (fun u : ℝ => RieszKernel d s a 0 (torusProj d
      ((RieszPoincare.Providers.TorusPair.shortLift d c - RieszPoincare.Providers.TorusPair.shortLift d x₀ +
      (RieszPoincare.Providers.TorusPair.shortLift d x₀ k) • EuclideanSpace.single k 1) +
        (-o * u) • EuclideanSpace.single k 1))) =
      fun u : ℝ => RieszKernel d s a 0 (c - Function.update x₀ k ((o * u : ℝ) : UnitAddCircle)) := by
    funext u; rw [show -o * u = -1 * (o * u) by ring, torusProj_line']
  rwa [hfun] at h

theorem contDiff_pairEnergy_line (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) (X : Configuration d N)
    (i : Fin N) (k : Fin d) (hX : LineCollisionFree X i k) (o : ℝ) :
    ContDiff ℝ ∞ (fun u : ℝ =>
      PairEnergy (RieszKernel d s a 0) (lineCfg X i k ((o * u : ℝ) : UnitAddCircle))) := by
  unfold PairEnergy
  refine contDiff_const.mul (ContDiff.sum fun a' _ => ContDiff.sum fun b _ => ?_)
  by_cases hab : a' < b
  · simp only [hab, if_true]
    by_cases ha : a' = i
    · subst ha
      have hb : b ≠ a' := ne_of_gt hab
      simp only [lineCfg_apply_self, lineCfg_apply_ne X k _ hb]
      exact contDiff_riesz_line d s a hsd (X a') (X b) k o fun u => sub_ne_zero.2 (hX b hb _)
    · by_cases hb : b = i
      · subst hb
        simp only [lineCfg_apply_self, lineCfg_apply_ne X k _ ha]
        exact contDiff_riesz_line' d s a hsd (X b) (X a') k o fun u =>
          sub_ne_zero.2 (hX a' ha _).symm
      · simp only [lineCfg_apply_ne X k _ ha, lineCfg_apply_ne X k _ hb]
        exact contDiff_const
  · simp only [hab, if_false]; exact contDiff_const

end RieszPoincare.Providers.PlanarCount
