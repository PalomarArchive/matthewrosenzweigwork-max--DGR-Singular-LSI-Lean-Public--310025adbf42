module

public import Mathlib
public import UniformLSI.Lib.Mobile.ChartCmp
public import UniformLSI.Lib.Mobile.HeatSmoothC2
public import UniformLSI.Lib.Kernel.Continuity

/-!
# The profile bound for `G_ε = g_ε + w_ε`
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit
open UniformLSI.Lib.CondPI (heatSmooth)

noncomputable section

theorem newtonHeat_le_pot (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {e : ℝ} (he : 0 ≤ e)
    {y : Eucl d} (hy : y ≠ 0) : newtonHeat d a e y ≤ newtonPot d a y := by
  obtain ⟨hI, hP⟩ := newtonPot_eq_integral d hd a hy
  by_cases he0 : 0 < e
  · have h1 : newtonHeat d a e y = a * ∫ τ in Ioi e, gaussE d τ y := by simp [newtonHeat, he0]
    rw [h1, hP]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    refine setIntegral_mono_set hI ?_ ((Ioi_subset_Ioi he).eventuallyLE)
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => gaussE_nonneg d hτ y
  · have h0 : e = 0 := le_antisymm (not_lt.mp he0) he
    subst h0
    simp [newtonHeat]

theorem newtonHeat_le_scale (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {e : ℝ} (he : 0 < e)
    (y : Eucl d) :
    newtonHeat d a e y ≤ a * gC d * (e ^ (1 - (d : ℝ) / 2) / ((d : ℝ) / 2 - 1)) := by
  obtain ⟨hI, hN⟩ := gauss_integrable_newton d hd a he.le (Or.inl he)
  rw [hN]
  have hα : -((d : ℝ) / 2) < -1 := by have := one_lt_half hd; linarith
  have hJ : IntegrableOn (fun τ : ℝ => gC d * τ ^ (-((d : ℝ) / 2))) (Ioi e) :=
    (integrableOn_Ioi_rpow_of_lt hα he).const_mul _
  have h1 : ∫ τ in Ioi e, gaussE d τ y ≤ ∫ τ in Ioi e, gC d * τ ^ (-((d : ℝ) / 2)) :=
    setIntegral_mono_on hI hJ measurableSet_Ioi fun τ hτ => gaussE_le_rpow (he.trans hτ) y
  have h2 : ∫ τ in Ioi e, gC d * τ ^ (-((d : ℝ) / 2)) =
      gC d * (e ^ (1 - (d : ℝ) / 2) / ((d : ℝ) / 2 - 1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hα he]
    have hne : (d : ℝ) / 2 - 1 ≠ 0 := by have := one_lt_half hd; linarith
    have e2 : -((d : ℝ) / 2) + 1 = 1 - (d : ℝ) / 2 := by ring
    have hden : -(1 - (d : ℝ) / 2) = (d : ℝ) / 2 - 1 := by ring
    rw [e2, neg_div, ← div_neg, hden]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) ha.le

theorem newtonHeat_le (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ e : ℝ, 0 ≤ e → ∀ y : Eucl d, (0 < e ∨ y ≠ 0) →
      newtonHeat d a e y ≤ Cn * (max ‖y‖ (Real.sqrt e)) ^ (-((d : ℝ) - 2)) := by
  have hγ : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos (by have := one_lt_half hd; linarith)
  have hc0 : 0 ≤ newtonConst d a := by
    unfold newtonConst; positivity
  have hg0 : 0 ≤ gC d := by unfold gC; positivity
  have hh : 0 < (d : ℝ) / 2 - 1 := by have := one_lt_half hd; linarith
  refine ⟨max (newtonConst d a) (a * gC d / ((d : ℝ) / 2 - 1)), le_max_of_le_left hc0, ?_⟩
  intro e he y hy
  by_cases hcase : Real.sqrt e ≤ ‖y‖
  · have hy0 : y ≠ 0 := by
      rcases hy with h | h
      · intro h0
        subst h0
        simp only [norm_zero] at hcase
        have := Real.sqrt_pos.mpr h
        linarith
      · exact h
    rw [max_eq_left hcase]
    refine (newtonHeat_le_pot d hd a ha he hy0).trans ?_
    unfold newtonPot
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hcase := not_le.mp hcase
    have he0 : 0 < e := by
      have : 0 < Real.sqrt e := lt_of_le_of_lt (norm_nonneg _) hcase
      exact Real.sqrt_pos.mp this
    rw [max_eq_right hcase.le]
    refine (newtonHeat_le_scale d hd a ha he0 y).trans ?_
    have hsq : (Real.sqrt e) ^ (-((d : ℝ) - 2)) = e ^ (1 - (d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul he]
      congr 1
      ring
    rw [hsq]
    calc a * gC d * (e ^ (1 - (d : ℝ) / 2) / ((d : ℝ) / 2 - 1))
        = (a * gC d / ((d : ℝ) / 2 - 1)) * e ^ (1 - (d : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg he _)

theorem torusDist_zero_m {d : ℕ} : torusDist (0 : Torus d) = 0 := by simp [torusDist]

theorem eq_zero_of_torusDist_eq_zero {d : ℕ} {x : Torus d} (h : torusDist x = 0) : x = 0 := by
  unfold torusDist at h
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖x j‖)).mp h j (Finset.mem_univ j)
  have h2 : ‖x j‖ = 0 := by simpa using this
  simpa using h2

theorem exists_coord_far {d : ℕ} {x : Torus d} (hx : 1 / 4 ≤ torusDist x) :
    ∃ i, 1 / (4 * ((d : ℝ) + 1)) ≤ ‖x i‖ := by
  by_contra hcon
  push Not at hcon
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1 : ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : Fin d, (1 / (4 * ((d : ℝ) + 1))) ^ 2 :=
    Finset.sum_le_sum fun j _ => by
      have := hcon j
      nlinarith [norm_nonneg (x j)]
  have h2 : ∑ _j : Fin d, (1 / (4 * ((d : ℝ) + 1))) ^ 2 < (1 / 4) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_pow, one_pow, mul_pow]
    have : (d : ℝ) * (1 / (4 ^ 2 * ((d : ℝ) + 1) ^ 2)) < (1 / 4) ^ 2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    simpa [mul_pow, div_pow] using this
  have h3 : torusDist x < 1 / 4 := by
    unfold torusDist
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

theorem gKernel_far (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ε : ℝ≥0) (x : Torus d), 1 / 4 ≤ torusDist x →
      |gKernel d hd a ha ε x| ≤ K := by
  have hδ : (0 : ℝ) < 1 / (4 * ((d : ℝ) + 1)) := by positivity
  obtain ⟨Cu, hCu⟩ := Lib.Kernel.abs_hk_sub_one_le_uniform d hδ
  set c : ℝ := 4 * Real.pi ^ 2 with hc
  have hcpos : 0 < c := by positivity
  set T := ∫ τ in Ioi (0 : ℝ), |Cu| * Real.exp (-c * τ) with hT
  have hgi : ∀ e : ℝ, IntegrableOn (fun τ : ℝ => |Cu| * Real.exp (-c * τ)) (Ioi e) := fun e =>
    (exp_neg_integrableOn_Ioi e hcpos).const_mul _
  have hT0 : 0 ≤ T := setIntegral_nonneg measurableSet_Ioi fun τ _ => by positivity
  refine ⟨|a| * T, by positivity, fun ε x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, torusDist_zero_m] at hx
    linarith
  obtain ⟨i, hi⟩ := exists_coord_far hx
  obtain ⟨hI, hK⟩ := gKernel_rep d hd a ha ε (Or.inr hx0)
  rw [hK, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  calc ‖∫ τ in Ioi (ε : ℝ), (Lib.Kernel.hk d τ x - 1)‖
      ≤ ∫ τ in Ioi (ε : ℝ), |Cu| * Real.exp (-c * τ) :=
        norm_integral_le_of_norm_le (hgi ε)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => by
            have hτ0 : 0 < τ := lt_of_le_of_lt ε.2 hτ
            rw [Real.norm_eq_abs]
            refine (hCu x i hi τ hτ0).trans ?_
            rw [neg_mul]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ T := setIntegral_mono_set (hgi 0)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ => by positivity)
          ((Ioi_subset_Ioi ε.2).eventuallyLE)

theorem G_nonneg (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (hG : ∀ x : Torus d, x ≠ 0 → 0 ≤ gKernel d hd a ha 0 x + w x)
    (ε : ℝ≥0) (x : Torus d) (hε : ε ≠ 0 ∨ x ≠ 0) :
    0 ≤ gKernel d hd a ha ε x + heatSmooth w ε x := by
  by_cases hε0 : 0 < (ε : ℝ)
  swap
  · have h0 : ε = 0 := NNReal.coe_eq_zero.1 (le_antisymm (not_lt.1 hε0) ε.2)
    subst h0
    have hx : x ≠ 0 := hε.resolve_left (by simp)
    rw [UniformLSI.Lib.CondPI.heatSmooth_of_not_pos w hε0]
    exact hG x hx
  have hd2 : 2 ≤ d := by omega
  have hsd : ((d : ℝ) - 2) < d := by linarith
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hK : gKernel d hd a ha ε x = heatSmooth (gKernel d hd a ha 0) ε x := by
    have := UniformLSI.Lib.CondPI.kernel_add_const_eq_heatSmooth d ((d : ℝ) - 2) a hd2 hs0 hsd ha 0
      ε x
    simp only [add_zero] at this
    exact this
  rw [hK, UniformLSI.Lib.CondPI.heatSmooth_of_pos _ hε0,
    UniformLSI.Lib.CondPI.heatSmooth_of_pos _ hε0]
  simp only
  have hwc := continuous_of_isSmoothTorus_m hw
  obtain ⟨C, _, hC⟩ := UniformLSI.Lib.CondPI.exists_bound_hk (d := d) hε0
  have hsubc : Continuous fun v : Torus d => Lib.Kernel.hk d ε (x - v) :=
    (Lib.Kernel.continuous_hk hε0).comp (continuous_const.sub continuous_id)
  have hI1 : Integrable (fun v => Lib.Kernel.hk d ε (x - v) * gKernel d hd a ha 0 v)
      (torusHaar d) :=
    (Lib.Kernel.integrable_kernel d ((d : ℝ) - 2) a hd2 hs0 hsd ha 0).bdd_mul
      hsubc.aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hC _)
  obtain ⟨Mw, hMw⟩ := (isCompact_univ (X := Torus d)).exists_bound_of_continuousOn hwc.continuousOn
  have hI2 : Integrable (fun v => Lib.Kernel.hk d ε (x - v) * w v) (torusHaar d) := by
    refine Integrable.of_bound ((hsubc.mul hwc).aestronglyMeasurable) (C * Mw)
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hC _) (by simpa [Real.norm_eq_abs] using hMw v (mem_univ v))
      (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
  rw [← integral_add hI1 hI2]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Lib.Kernel.ae_ne_zero (d := d) (by omega)] with v hv
  have h1 := hG v hv
  have h2 := Lib.Kernel.hk_pos hε0 (x - v)
  show 0 ≤ Lib.Kernel.hk d ε (x - v) * gKernel d hd a ha 0 v +
    Lib.Kernel.hk d ε (x - v) * w v
  rw [← mul_add]
  exact mul_nonneg h2.le h1

theorem liftE_zero_m {d : ℕ} : liftE d (0 : Eucl d) = 0 := by
  funext j
  simp [liftE, liftTorus]

theorem G_profile (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (hG : ∀ x : Torus d, x ≠ 0 → 0 ≤ gKernel d hd a ha 0 x + w x) :
    ∃ C : ℝ, ∀ ε : ℝ≥0, (ε : ℝ) ≤ 1 → ∀ x : Torus d, (ε ≠ 0 ∨ x ≠ 0) →
      0 ≤ gKernel d hd a ha ε x + heatSmooth w ε x ∧
      gKernel d hd a ha ε x + heatSmooth w ε x ≤
        C * max (torusDist x) (Real.sqrt ε) ^ (-((d : ℝ) - 2)) := by
  obtain ⟨C1, hC1, hch⟩ := chart_comparison d hd a ha
  obtain ⟨Cw, hCw⟩ := heatSmooth_c2_bound hw
  obtain ⟨Cn, hCn, hnew⟩ := newtonHeat_le d hd a ha
  obtain ⟨K, hK0, hfar⟩ := gKernel_far d hd a ha
  have hdp : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set q : ℝ := ((d : ℝ) + 1) ^ (-((d : ℝ) - 2)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hdp _
  have hexp : -((d : ℝ) - 2) ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨Cn + |C1| + |Cw| + (K + |Cw|) / q, fun ε he1 x hx => ⟨G_nonneg d hd a ha hw hG ε x hx, ?_⟩⟩
  -- positivity of the scale
  have hm0 : 0 < max (torusDist x) (Real.sqrt ε) := by
    rcases hx with h | h
    · have : 0 < (ε : ℝ) := by positivity
      exact lt_of_lt_of_le (Real.sqrt_pos.mpr this) (le_max_right _ _)
    · have h0 : 0 ≤ torusDist x := Real.sqrt_nonneg _
      rcases h0.eq_or_lt with h1 | h1
      · exact absurd (eq_zero_of_torusDist_eq_zero h1.symm) h
      · exact lt_of_lt_of_le h1 (le_max_left _ _)
  set m := max (torusDist x) (Real.sqrt ε) with hm
  have hE0 : 0 ≤ m ^ (-((d : ℝ) - 2)) := Real.rpow_nonneg hm0.le _
  have hsq1 : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_one]; exact he1
  obtain ⟨hl, hn⟩ := torusRep_spec d x
  set y := torusRep d x with hy
  have hws : |heatSmooth w ε x| ≤ Cw := by
    have := (hCw ε y).1
    rwa [hl] at this
  rcases lt_or_ge (torusDist x) (1 / 4) with hnear | hfarx
  · -- near the origin
    have hy4 : ‖y‖ ≤ 1 / 4 := by rw [hn]; exact hnear.le
    have hεy : ε ≠ 0 ∨ y ≠ 0 := by
      rcases hx with h | h
      · exact Or.inl h
      · refine Or.inr fun h0 => h ?_
        rw [← hl, h0, liftE_zero_m]
    have hc := (hch ε he1 y hy4 hεy).1
    rw [hl] at hc
    have hnw := hnew (ε : ℝ) ε.2 y (by
      rcases hεy with h | h
      · exact Or.inl (by positivity)
      · exact Or.inr h)
    rw [hn] at hnw
    have hm1 : m ≤ 1 := max_le (by linarith) hsq1
    have hE1 : 1 ≤ m ^ (-((d : ℝ) - 2)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm0 hm1 hexp
    have h1 : gKernel d hd a ha ε x ≤ newtonHeat d a ε y + C1 := by
      have := (abs_le.mp hc).2
      linarith
    have h2 : heatSmooth w ε x ≤ Cw := (le_abs_self _).trans hws
    have h3 : C1 ≤ |C1| * m ^ (-((d : ℝ) - 2)) := by
      calc C1 ≤ |C1| := le_abs_self _
        _ = |C1| * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    have h4 : Cw ≤ |Cw| * m ^ (-((d : ℝ) - 2)) := by
      calc Cw ≤ |Cw| := le_abs_self _
        _ = |Cw| * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    have h5 : 0 ≤ (K + |Cw|) / q := by positivity
    nlinarith [mul_nonneg h5 hE0]
  · -- away from the origin
    have hkx := (abs_le.mp (hfar ε x hfarx)).2
    have hmle : m ≤ (d : ℝ) + 1 := by
      refine max_le ?_ ?_
      · have := torusDist_le_dim x; linarith
      · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
    have hEq : q ≤ m ^ (-((d : ℝ) - 2)) := Real.rpow_le_rpow_of_nonpos hm0 hmle hexp
    have h2 : heatSmooth w ε x ≤ |Cw| := (le_abs_self _).trans (hws.trans (le_abs_self _))
    have h5 : (K + |Cw|) ≤ (K + |Cw|) / q * m ^ (-((d : ℝ) - 2)) := by
      calc K + |Cw| = (K + |Cw|) / q * q := by field_simp
        _ ≤ _ := by gcongr
    have h6 : 0 ≤ Cn * m ^ (-((d : ℝ) - 2)) := mul_nonneg hCn hE0
    have h7 : 0 ≤ |C1| * m ^ (-((d : ℝ) - 2)) := mul_nonneg (abs_nonneg _) hE0
    have h8 : 0 ≤ |Cw| * m ^ (-((d : ℝ) - 2)) := mul_nonneg (abs_nonneg _) hE0
    nlinarith

end

end UniformLSI.Lib.Mobile
