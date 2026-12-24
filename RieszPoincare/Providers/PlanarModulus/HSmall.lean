module

public import RieszPoincare.Providers.PlanarModulus.Majorant

@[expose] public section

/-!
# `eq:rough-h-small` (App. B.4, L5292–L5320): `∫ h → 0` as `r₀ ↓ 0`

* `lintegral_Gtail_le` (Tonelli on the triangle `0 < v < r ≤ b`):
  `∫_{(0,r₀]} G ≤ ∫_{(0,b]} ω(r) r^{-1-s} dr`;
* `lintegral_hMaj_le`: `∫ h ≤ r₀^{1-s}/(1-s) + 8 ∫_{(0,2r₀]} ω(r) r^{-1-s} dr`;
* **`rough_h_small`**: for every `ε > 0` some `0 < r₀ ≤ 1/4` has `h` integrable with `∫ h ≤ ε`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RieszPoincare.Providers.PlanarModulus

variable {s : ℝ} {w : ℝ → ℝ}

lemma measurable_wPos (hwm : MonotoneOn w (Ici 0)) : Measurable (fun r => w (max r 0)) := by
  have : Monotone (fun r => w (max r 0)) := fun x y hxy =>
    hwm (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hxy le_rfl)
  exact this.measurable

/-- Tonelli bound for the tail integral `G`. -/
theorem lintegral_Gtail_le (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {r₀ b : ℝ} (hb : b ≤ 1) :
    ∫⁻ v in Ioc 0 r₀, ENNReal.ofReal (Gtail s w b v) ≤
      ∫⁻ r in Ioc 0 b, ENNReal.ofReal (w r * r ^ (-1 - s)) := by
  set F : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (w (max r 0) * r ^ (-s - 2)) with hF
  have hFm : Measurable F :=
    ENNReal.measurable_ofReal.comp ((measurable_wPos hwm).mul (measurable_id.pow_const _))
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc 0 r₀ ∧ p.2 ∈ Ioc p.1 b} with hS
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ r₀} := measurableSet_le measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
    have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ b} := measurableSet_le measurable_snd measurable_const
    have : S = {p : ℝ × ℝ | 0 < p.1} ∩ {p | p.1 ≤ r₀} ∩ ({p | p.1 < p.2} ∩ {p | p.2 ≤ b}) := by
      ext p; simp [S, and_assoc]
    rw [this]
    exact (h1.inter h2).inter (h3.inter h4)
  set K : ℝ → ℝ → ℝ≥0∞ := fun v r => S.indicator (fun p => F p.2) (v, r) with hK
  -- step 1: rewrite the inner real integrals as lintegrals of `F`
  have step1 : ∫⁻ v in Ioc 0 r₀, ENNReal.ofReal (Gtail s w b v) =
      ∫⁻ v in Ioc 0 r₀, ∫⁻ r in Ioc v b, F r := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
    have hv0 : 0 < v := hv.1
    unfold Gtail
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_tail hwi hv0 hb)
      (tail_nonneg hw0 hv0.le b)]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
    simp only [F, max_eq_left (hv0.trans hr.1).le]
  -- step 2: write as a double integral over the plane
  have step2 : ∫⁻ v in Ioc 0 r₀, ∫⁻ r in Ioc v b, F r = ∫⁻ v, ∫⁻ r, K v r := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Ioc 0 r₀
    · rw [indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Ioc v b
      · have hp : (v, r) ∈ S := ⟨hv, hr⟩
        rw [indicator_of_mem hr]; exact (indicator_of_mem hp (fun p => F p.2)).symm
      · have hp : (v, r) ∉ S := fun h => hr h.2
        rw [indicator_of_notMem hr]; exact (indicator_of_notMem hp (fun p => F p.2)).symm
    · rw [indicator_of_notMem hv]
      symm
      have hp : ∀ r, (v, r) ∉ S := fun r h => hv h.1
      have : (fun r => K v r) = fun _ => 0 := funext fun r => indicator_of_notMem (hp r) _
      rw [this, lintegral_zero]
  have hKm : Measurable (Function.uncurry K) := by
    have : Function.uncurry K = S.indicator (fun p => F p.2) := by
      funext p; rfl
    rw [this]
    exact (hFm.comp measurable_snd).indicator hSm
  -- step 3: swap and bound the inner integral by `F r · r`
  rw [step1, step2, lintegral_lintegral_swap hKm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun r => ?_
  calc ∫⁻ v, K v r
      ≤ ∫⁻ v, (Ioo 0 r).indicator (fun _ => (Ioc 0 b).indicator F r) v := by
        refine lintegral_mono fun v => ?_
        by_cases hp : (v, r) ∈ S
        · have hp' := hp
          simp only [S, Set.mem_ofPred_eq, mem_Ioc] at hp'
          have hvr : v ∈ Ioo 0 r := ⟨hp'.1.1, hp'.2.1⟩
          have hr : r ∈ Ioc 0 b := ⟨hp'.1.1.trans hp'.2.1, hp'.2.2⟩
          simp only [K, indicator_of_mem hp, indicator_of_mem hvr, indicator_of_mem hr, le_refl]
        · simp only [K, indicator_of_notMem hp, zero_le]
    _ = (Ioc 0 b).indicator F r * volume (Ioo 0 r) := lintegral_indicator_const measurableSet_Ioo _
    _ = (Ioc 0 b).indicator (fun r => ENNReal.ofReal (w r * r ^ (-1 - s))) r := by
        by_cases hr : r ∈ Ioc 0 b
        · have hr0 : 0 < r := hr.1
          rw [indicator_of_mem hr, indicator_of_mem hr, Real.volume_Ioo, sub_zero]
          simp only [F, max_eq_left hr0.le]
          rw [← ENNReal.ofReal_mul (mul_nonneg (hw0 r) (Real.rpow_nonneg hr0.le _))]
          congr 1
          rw [mul_assoc, show r ^ (-1 - s) = r ^ (-s - 2) * r by
            rw [show (-1 - s) = (-s - 2) + 1 by ring, Real.rpow_add hr0, Real.rpow_one]]
        · rw [indicator_of_notMem hr, indicator_of_notMem hr, zero_mul]

lemma Gtail_nonneg (hw0 : ∀ r, 0 ≤ w r) {v : ℝ} (hv : 0 ≤ v) (b : ℝ) : 0 ≤ Gtail s w b v :=
  integral_nonneg_of_ae (tail_nonneg hw0 hv b)

/-- `∫ h ≤ r₀^{1-s}/(1-s) + 8 ∫_{(0,2r₀]} ω(r) r^{-1-s} dr`. -/
theorem lintegral_hMaj_le (hs : 0 < s) (hs1 : s < 1) (hw0 : ∀ r, 0 ≤ w r)
    (hwm : MonotoneOn w (Ici 0)) (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : 2 * r₀ ≤ 1) :
    ∫⁻ v, ENNReal.ofReal (hMaj s w r₀ v) ≤
      ENNReal.ofReal (r₀ ^ (1 - s) / (1 - s)) +
        8 * ∫⁻ r in Ioc 0 (2 * r₀), ENNReal.ofReal (w r * r ^ (-1 - s)) := by
  have e1 : ∫⁻ v, ENNReal.ofReal (hMaj s w r₀ v) =
      ∫⁻ v in Ioc 0 r₀, ENNReal.ofReal (hMaj s w r₀ v) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Ioc 0 r₀
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, hMaj_of_not r₀ v (fun h => hv ⟨h.1, h.2⟩), ENNReal.ofReal_zero]
  have hpt : ∀ v ∈ Ioc 0 r₀, ENNReal.ofReal (hMaj s w r₀ v) ≤
      ENNReal.ofReal (v ^ (-s)) + 8 * ENNReal.ofReal (Gtail s w (2 * r₀) v) := by
    intro v hv
    have h := hMaj_le_majorant hs hs1 hw0 hwm hwi hv.1 hv.2 hr₀'
    calc ENNReal.ofReal (hMaj s w r₀ v) ≤ ENNReal.ofReal (v ^ (-s) + 8 * Gtail s w (2 * r₀) v) :=
          ENNReal.ofReal_le_ofReal h
      _ ≤ ENNReal.ofReal (v ^ (-s)) + ENNReal.ofReal (8 * Gtail s w (2 * r₀) v) :=
          ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hpow : ∫⁻ v in Ioc 0 r₀, ENNReal.ofReal (v ^ (-s)) =
      ENNReal.ofReal (r₀ ^ (1 - s) / (1 - s)) := by
    have hint : IntegrableOn (fun v : ℝ => v ^ (-s)) (Ioc 0 r₀) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -s)).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun v hv =>
        Real.rpow_nonneg hv.1.le _)),
      ← intervalIntegral.integral_of_le hr₀.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -s))]
    congr 1
    rw [show -s + 1 = 1 - s by ring, Real.zero_rpow (by linarith : (1 - s) ≠ 0), sub_zero]
  calc ∫⁻ v, ENNReal.ofReal (hMaj s w r₀ v)
      ≤ ∫⁻ v in Ioc 0 r₀, (ENNReal.ofReal (v ^ (-s)) +
          8 * ENNReal.ofReal (Gtail s w (2 * r₀) v)) := by
        rw [e1]; exact setLIntegral_mono' measurableSet_Ioc hpt
    _ = (∫⁻ v in Ioc 0 r₀, ENNReal.ofReal (v ^ (-s))) +
          8 * ∫⁻ v in Ioc 0 r₀, ENNReal.ofReal (Gtail s w (2 * r₀) v) := by
        have hm : Measurable (fun v : ℝ => ENNReal.ofReal (v ^ (-s))) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _ := by
        rw [hpow]
        exact add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_Gtail_le hw0 hwm hwi hr₀'))

/-- **`eq:rough-h-small`** (L5317–L5320), in the form used for the choice of `r₀`
(L5322–L5326): for every `ε > 0` there is `0 < r₀ ≤ 1/4` such that `h = h_{r₀}` is integrable
on `ℝ` (it vanishes off `(0, r₀]`) and `∫ h ≤ ε`. -/
theorem rough_h_small (hs : 0 < s) (hs1 : s < 1) (hw0 : ∀ r, 0 ≤ w r)
    (hwm : MonotoneOn w (Ici 0)) (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ Integrable (hMaj s w r₀) ∧ ∫ v, hMaj s w r₀ v ≤ ε := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hfin : ∫⁻ r, ENNReal.ofReal (w r * r ^ (-1 - s)) ∂μ ≠ ∞ :=
    (Integrable.lintegral_lt_top hwi).ne
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ε := ENNReal.ofReal (ε / 16)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨ρ, hρ0, hρδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hs1' : 0 < 1 - s := by linarith
  set c : ℝ := (ε * (1 - s) / 2) ^ (1 - s)⁻¹ with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  set r₀ : ℝ := min (min (1 / 4) ((ρ : ℝ) / 2)) c with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min (by norm_num) (by positivity)) hc0
  have hr₀4 : r₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀ρ : 2 * r₀ ≤ ρ := by
    have : r₀ ≤ (ρ : ℝ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr₀c : r₀ ≤ c := min_le_right _ _
  have hpow : r₀ ^ (1 - s) / (1 - s) ≤ ε / 2 := by
    have h1 : r₀ ^ (1 - s) ≤ c ^ (1 - s) := Real.rpow_le_rpow hr₀0.le hr₀c hs1'.le
    have h2 : c ^ (1 - s) = ε * (1 - s) / 2 := Real.rpow_inv_rpow (by positivity) hs1'.ne'
    rw [div_le_iff₀ hs1']
    linarith
  have hsmall : ∫⁻ r in Ioc 0 (2 * r₀), ENNReal.ofReal (w r * r ^ (-1 - s)) <
      ENNReal.ofReal (ε / 16) := by
    have hμ : μ (Ioc 0 (2 * r₀)) < δ := by
      calc μ (Ioc 0 (2 * r₀)) ≤ volume (Ioc 0 (2 * r₀)) := Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal (2 * r₀) := by rw [Real.volume_Ioc, sub_zero]
        _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hr₀ρ
        _ = ρ := ENNReal.ofReal_coe_nnreal
        _ < δ := hρδ
    have h := hδs _ hμ
    have hres : μ.restrict (Ioc 0 (2 * r₀)) = volume.restrict (Ioc 0 (2 * r₀)) := by
      simp only [μ]
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.2 (Ioc_subset_Ioc le_rfl (by linarith))]
    rwa [hres] at h
  have hbound : ∫⁻ v, ENNReal.ofReal (hMaj s w r₀ v) ≤ ENNReal.ofReal ε := by
    calc ∫⁻ v, ENNReal.ofReal (hMaj s w r₀ v)
        ≤ ENNReal.ofReal (r₀ ^ (1 - s) / (1 - s)) +
          8 * ∫⁻ r in Ioc 0 (2 * r₀), ENNReal.ofReal (w r * r ^ (-1 - s)) :=
          lintegral_hMaj_le hs hs1 hw0 hwm hwi hr₀0 (by linarith)
      _ ≤ ENNReal.ofReal (ε / 2) + 8 * ENNReal.ofReal (ε / 16) := by
          gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hnn : 0 ≤ᵐ[volume] hMaj s w r₀ := ae_of_all _ (hMaj_nonneg hs hw0 hwm r₀)
  have hmeas := measurable_hMaj hs hw0 hwm r₀
  have hint : Integrable (hMaj s w r₀) :=
    ⟨hmeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨r₀, hr₀0, hr₀4, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
  calc (∫⁻ v, ENNReal.ofReal (hMaj s w r₀ v)).toReal ≤ (ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = ε := ENNReal.toReal_ofReal hε.le

end RieszPoincare.Providers.PlanarModulus
