import RieszPoincare.Providers.TagEuclid.Gas

/-!
# Partition-function and marginal bounds for abstract gases

* `insert_upper`, `marginal_upper`: `eq:conditional-tag-upper` (unnormalised form);
* `gasZ_succ_ge`: `pr:tag#partition-jensen`;
* `marginal_lower`: `pr:tag#marginal-lower` (unnormalised form).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.TagEuclid

variable {α : Type*} [MeasurableSpace α]

theorem lintegral_ofReal_mul_sum_le {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {θ : ℝ}
    (hθ : 0 ≤ θ) {n : ℕ} (G : Fin n → Ω → ℝ) (hG : ∀ j ω, 0 ≤ G j ω)
    (hGm : ∀ j, Measurable (G j)) (B : ℝ≥0∞) (hB : ∀ j, ∫⁻ ω, ENNReal.ofReal (G j ω) ∂ρ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (θ * ∑ j, G j ω) ∂ρ ≤ ENNReal.ofReal θ * (n * B) := by
  have h1 : ∀ ω, ENNReal.ofReal (θ * ∑ j, G j ω) =
      ENNReal.ofReal θ * ∑ j, ENNReal.ofReal (G j ω) := by
    intro ω
    rw [ENNReal.ofReal_mul hθ, ENNReal.ofReal_sum_of_nonneg fun j _ => hG j ω]
  simp_rw [h1]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hGm j).ennreal_ofReal),
    lintegral_finsetSum _ fun j _ => (hGm j).ennreal_ofReal]
  refine mul_le_mul_right ?_ _
  calc ∑ j, ∫⁻ ω, ENNReal.ofReal (G j ω) ∂ρ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => hB j
    _ = n * B := by simp

section bounds

variable (μ : Measure α) [IsProbabilityMeasure μ] (g : α → α → ℝ)
  (hg : Measurable (Function.uncurry g)) (hgs : ∀ x y, g x y = g y x) (hg0 : ∀ x y, 0 ≤ g x y)
  {θ : ℝ} (hθ : 0 ≤ θ)

include hg hgs hg0 hθ in
/-- Upper insertion bound: the inserted label's interaction weight is `≤ 1`. -/
theorem insert_upper {n : ℕ} (i : Fin (n + 1)) (F : α → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ Y, F (Y i) * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      (∫⁻ x, F x ∂μ) * gasZ μ g θ n := by
  rw [lintegral_insert μ g hg hgs θ i F hF, ← lintegral_mul_const _ hF]
  refine lintegral_mono fun x => mul_le_mul_right (lintegral_mono fun Y => ?_) _
  calc gasW g θ Y * tagW g θ x Y ≤ gasW g θ Y * 1 :=
        mul_le_mul_right (tagW_le_one g hg0 hθ x Y) _
    _ = gasW g θ Y := mul_one _

variable {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ᵐ y ∂μ, ∫⁻ x, ENNReal.ofReal (g x y) ∂μ ≤ ENNReal.ofReal K)

include hg hgs hg0 hθ hK0 hK in
/-- `pr:tag#partition-jensen`: `Z_{n+1} ≥ e^{-θ n K} Z_n`. -/
theorem gasZ_succ_ge (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(θ * n * K))) * gasZ μ g θ n ≤ gasZ μ g θ (n + 1) := by
  have hins := lintegral_insert μ g hg hgs θ (0 : Fin (n + 1)) (fun _ => 1) measurable_const
  simp only [one_mul] at hins
  have hmeas : Measurable (Function.uncurry fun (x : α) (Y : Fin n → α) =>
      gasW g θ Y * tagW g θ x Y) :=
    ((measurable_gasW g hg θ n).comp measurable_snd).mul (measurable_tagW g hg θ n)
  unfold gasZ
  rw [hins, lintegral_lintegral_swap hmeas.aemeasurable, ← lintegral_const_mul _
    (measurable_gasW g hg θ n)]
  have hae : ∀ᵐ Y ∂(Measure.pi fun _ : Fin n => μ), ∀ j, ∫⁻ x, ENNReal.ofReal (g x (Y j)) ∂μ ≤
      ENNReal.ofReal K := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae hK
  refine lintegral_mono_ae (hae.mono fun Y hY => ?_)
  have hmx : Measurable fun x => tagW g θ x Y :=
    (measurable_tagW g hg θ n).comp (f := fun x => (x, Y)) (by fun_prop)
  rw [lintegral_const_mul _ hmx, mul_comm]
  refine mul_le_mul_right ?_ _
  have hJ := exp_neg_jensen μ (fun x => θ * ∑ j, g x (Y j))
    (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      hg.comp (f := fun x => (x, Y j)) (by fun_prop)))
    (fun x => mul_nonneg hθ (Finset.sum_nonneg fun j _ => hg0 _ _)) (θ * n * K)
    (by positivity) ?_
  · simpa [tagW] using hJ
  · refine (lintegral_ofReal_mul_sum_le μ hθ (fun j x => g x (Y j)) (fun j x => hg0 _ _)
      (fun j => hg.comp (f := fun x => (x, Y j)) (by fun_prop)) _ hY).trans_eq ?_
    rw [measure_univ, mul_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hθ, ENNReal.ofReal_natCast]
    ring

include hg hgs hg0 hθ hK0 hK in
theorem gasZ_ne_zero (n : ℕ) : gasZ μ g θ n ≠ 0 := by
  induction n with
  | zero => rw [gasZ_zero]; exact one_ne_zero
  | succ n ih =>
    intro h
    have := gasZ_succ_ge μ g hg hgs hg0 hθ hK0 hK n
    rw [h, nonpos_iff_eq_zero, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    · exact ih h1

include hg hgs hg0 hθ hK0 hK in
/-- `eq:conditional-tag-upper` (unnormalised): a one-label marginal of the `(m+1)`-gas is at most
`e^{θ m K} Z_{m+1}` times the reference. -/
theorem marginal_upper {m : ℕ} (i : Fin (m + 1)) (F : α → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ Y, F (Y i) * gasW g θ Y ∂(Measure.pi fun _ : Fin (m + 1) => μ) ≤
      ENNReal.ofReal (Real.exp (θ * m * K)) * gasZ μ g θ (m + 1) * ∫⁻ x, F x ∂μ := by
  refine (insert_upper μ g hg hgs hg0 hθ i F hF).trans ?_
  have hZ := gasZ_succ_ge μ g hg hgs hg0 hθ hK0 hK m
  have h1 : gasZ μ g θ m ≤ ENNReal.ofReal (Real.exp (θ * m * K)) * gasZ μ g θ (m + 1) := by
    calc gasZ μ g θ m = ENNReal.ofReal (Real.exp (θ * m * K)) *
          (ENNReal.ofReal (Real.exp (-(θ * m * K))) * gasZ μ g θ m) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          simp
      _ ≤ _ := mul_le_mul_right hZ _
  calc (∫⁻ x, F x ∂μ) * gasZ μ g θ m
      ≤ (∫⁻ x, F x ∂μ) * (ENNReal.ofReal (Real.exp (θ * m * K)) * gasZ μ g θ (m + 1)) :=
        mul_le_mul_right h1 _
    _ = _ := by ring

include hg hgs hg0 hθ hK0 hK in
/-- `pr:tag#marginal-lower` (unnormalised): second Jensen step, against the `(m+1)`-gas. -/
theorem marginal_lower {m : ℕ} (i : Fin (m + 2)) (F : α → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal (Real.exp (-(θ * (m + 1) * K * Real.exp (θ * m * K)))) *
        gasZ μ g θ (m + 1) * ∫⁻ x, F x ∂μ ≤
      ∫⁻ Y, F (Y i) * gasW g θ Y ∂(Measure.pi fun _ : Fin (m + 2) => μ) := by
  rw [lintegral_insert μ g hg hgs θ i F hF]
  set c := ENNReal.ofReal (Real.exp (-(θ * (m + 1) * K * Real.exp (θ * m * K))))
  set Z := gasZ μ g θ (m + 1)
  set π := Measure.pi fun _ : Fin (m + 1) => μ
  have hae : ∀ᵐ x ∂μ, c * Z ≤ ∫⁻ Y, gasW g θ Y * tagW g θ x Y ∂π := by
    filter_upwards [hK] with x hx
    have hx' : ∫⁻ y, ENNReal.ofReal (g x y) ∂μ ≤ ENNReal.ofReal K := by
      refine le_of_eq_of_le (lintegral_congr fun y => ?_) hx
      rw [hgs]
    have hZtop : ∫⁻ Y, gasW g θ Y ∂π ≠ ∞ :=
      ((gasZ_le_one μ g hg0 hθ (m + 1)).trans_lt ENNReal.one_lt_top).ne
    have : IsFiniteMeasure (π.withDensity fun Y => gasW g θ Y) :=
      isFiniteMeasure_withDensity hZtop
    have huniv : (π.withDensity fun Y => gasW g θ Y) Set.univ = Z := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; rfl
    have hfm : ∀ j : Fin (m + 1), Measurable fun Y : Fin (m + 1) → α => g x (Y j) := fun j =>
      hg.comp (f := fun Y : Fin (m + 1) → α => (x, Y j)) (by fun_prop)
    have hJ := exp_neg_jensen (π.withDensity fun Y => gasW g θ Y)
      (fun Y => θ * ∑ j, g x (Y j))
      (measurable_const.mul (Finset.measurable_sum _ fun j _ => hfm j))
      (fun Y => mul_nonneg hθ (Finset.sum_nonneg fun j _ => hg0 _ _))
      (θ * (m + 1) * K * Real.exp (θ * m * K)) (by positivity) ?_
    · have hmx : Measurable fun Y : Fin (m + 1) → α => tagW g θ x Y :=
        (measurable_tagW g hg θ (m + 1)).comp (f := fun Y => (x, Y)) (by fun_prop)
      change c * Z ≤ _
      rw [huniv] at hJ
      refine hJ.trans_eq ?_
      exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gasW g hg θ (m + 1)) hmx
    · refine (lintegral_ofReal_mul_sum_le _ hθ (fun (j : Fin (m + 1)) (Y : Fin (m + 1) → α) => g x (Y j))
        (fun j Y => hg0 _ _) hfm
        (ENNReal.ofReal (Real.exp (θ * m * K)) * Z * ENNReal.ofReal K) fun j => ?_).trans_eq ?_
      · rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gasW g hg θ (m + 1))
          (hfm j).ennreal_ofReal]
        simp_rw [Pi.mul_apply, mul_comm (gasW g θ _)]
        refine (marginal_upper μ g hg hgs hg0 hθ hK0 hK j (fun y => ENNReal.ofReal (g x y))
          (hg.comp (f := fun y => (x, y)) (by fun_prop)).ennreal_ofReal).trans ?_
        exact mul_le_mul_right hx' _
      · rw [huniv]
        have hm : ((m + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) + 1) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        rw [hm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hθ]
        ring
  calc c * Z * ∫⁻ x, F x ∂μ = ∫⁻ x, F x * (c * Z) ∂μ := by
        rw [lintegral_mul_const _ hF]; ring
    _ ≤ _ := lintegral_mono_ae (hae.mono fun x hx => mul_le_mul_right hx _)

end bounds

end RieszPoincare.Providers.TagEuclid
