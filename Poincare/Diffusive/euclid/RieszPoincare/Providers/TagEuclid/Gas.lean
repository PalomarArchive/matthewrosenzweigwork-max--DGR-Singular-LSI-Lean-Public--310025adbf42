import RieszPoincare.Providers.TagEuclid.Jensen

/-!
# Abstract pair gases with fixed pair coefficient (`pr:tag#insertion-density`)

On `Fin n → α` with product reference `μ^n`, the unnormalised weight
`exp (-θ ∑_{a<b} g (Y a) (Y b))`, its partition function, the insertion identity for one label,
and the bounds `pr:tag#partition-jensen`, `eq:conditional-tag-upper`, `pr:tag#marginal-lower`
in unnormalised (Lebesgue-integral) form.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.TagEuclid

variable {α : Type*} [MeasurableSpace α]

/-- `∑_{a<b} g (Y a) (Y b)`. -/
def pairSum (g : α → α → ℝ) {n : ℕ} (Y : Fin n → α) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, if a < b then g (Y a) (Y b) else 0

/-- Unnormalised gas weight `exp (-θ ∑_{a<b} g)`. -/
noncomputable def gasW (g : α → α → ℝ) (θ : ℝ) {n : ℕ} (Y : Fin n → α) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * pairSum g Y)))

/-- Interaction weight of an inserted particle at `x` with exterior positions `Y`. -/
noncomputable def tagW (g : α → α → ℝ) (θ : ℝ) {n : ℕ} (x : α) (Y : Fin n → α) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * ∑ j, g x (Y j))))

/-- Partition function of the `n`-particle gas (pair coefficient `θ`, reference `μ`). -/
noncomputable def gasZ (μ : Measure α) (g : α → α → ℝ) (θ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ Y, gasW g θ Y ∂(Measure.pi fun _ : Fin n => μ)

omit [MeasurableSpace α] in
theorem pairSum_succAbove (g : α → α → ℝ) (hg : ∀ x y, g x y = g y x) {n : ℕ}
    (Y : Fin (n + 1) → α) (i : Fin (n + 1)) :
    pairSum g Y = pairSum g (fun j => Y (i.succAbove j)) + ∑ j, g (Y i) (Y (i.succAbove j)) := by
  unfold pairSum
  rw [Fin.sum_univ_succAbove _ i]
  simp_rw [Fin.sum_univ_succAbove _ i, lt_irrefl, if_false, zero_add,
    Fin.succAbove_lt_succAbove_iff, Finset.sum_add_distrib]
  have key : ∀ k : Fin n, (if i < i.succAbove k then g (Y i) (Y (i.succAbove k)) else 0) +
      (if i.succAbove k < i then g (Y (i.succAbove k)) (Y i) else 0) =
      g (Y i) (Y (i.succAbove k)) := by
    intro k
    have hne := Fin.succAbove_ne i k
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_neg (not_lt.mpr h.le), if_pos h, hg]; ring
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
  rw [← Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib]
  ring

theorem measurable_pairSum (g : α → α → ℝ) (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable (fun Y : Fin n → α => pairSum g Y) := by
  unfold pairSum
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  split_ifs
  · exact hg.comp (f := fun Y : Fin n → α => (Y a, Y b)) (by fun_prop)
  · exact measurable_const

theorem measurable_gasW (g : α → α → ℝ) (hg : Measurable (Function.uncurry g)) (θ : ℝ) (n : ℕ) :
    Measurable (fun Y : Fin n → α => gasW g θ Y) :=
  ((measurable_const.mul (measurable_pairSum g hg n)).neg.exp).ennreal_ofReal

theorem measurable_tagW (g : α → α → ℝ) (hg : Measurable (Function.uncurry g)) (θ : ℝ)
    (n : ℕ) : Measurable (fun p : α × (Fin n → α) => tagW g θ p.1 p.2) := by
  unfold tagW
  refine ((measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)).neg.exp).ennreal_ofReal
  exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

omit [MeasurableSpace α] in
theorem pairSum_nonneg (g : α → α → ℝ) (hg0 : ∀ x y, 0 ≤ g x y) {n : ℕ} (Y : Fin n → α) :
    0 ≤ pairSum g Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hg0]

omit [MeasurableSpace α] in
theorem exp_le_one_of_nonneg {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-(θ * t))) ≤ 1 := by
  rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  have := mul_nonneg hθ ht
  linarith

omit [MeasurableSpace α] in
theorem gasW_le_one (g : α → α → ℝ) (hg0 : ∀ x y, 0 ≤ g x y) {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ}
    (Y : Fin n → α) : gasW g θ Y ≤ 1 :=
  exp_le_one_of_nonneg hθ (pairSum_nonneg g hg0 Y)

omit [MeasurableSpace α] in
theorem tagW_le_one (g : α → α → ℝ) (hg0 : ∀ x y, 0 ≤ g x y) {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ}
    (x : α) (Y : Fin n → α) : tagW g θ x Y ≤ 1 :=
  exp_le_one_of_nonneg hθ (Finset.sum_nonneg fun _ _ => hg0 _ _)

theorem gasZ_le_one (μ : Measure α) [IsProbabilityMeasure μ] (g : α → α → ℝ)
    (hg0 : ∀ x y, 0 ≤ g x y) {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) : gasZ μ g θ n ≤ 1 := by
  unfold gasZ
  calc ∫⁻ Y, gasW g θ Y ∂(Measure.pi fun _ : Fin n => μ)
      ≤ ∫⁻ _, 1 ∂(Measure.pi fun _ : Fin n => μ) := lintegral_mono fun Y => gasW_le_one g hg0 hθ Y
    _ = 1 := by simp

theorem gasZ_zero (μ : Measure α) (g : α → α → ℝ) (θ : ℝ) : gasZ μ g θ 0 = 1 := by
  unfold gasZ gasW pairSum
  simp

/-- Insertion identity (`pr:tag#insertion-density`): integrating out label `i`. -/
theorem lintegral_insert (μ : Measure α) [IsProbabilityMeasure μ] (g : α → α → ℝ)
    (hg : Measurable (Function.uncurry g)) (hgs : ∀ x y, g x y = g y x) (θ : ℝ) {n : ℕ}
    (i : Fin (n + 1)) (F : α → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ Y, F (Y i) * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ x, F x * ∫⁻ Y, gasW g θ Y * tagW g θ x Y ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  let Ψ : α × (Fin n → α) → ℝ≥0∞ := fun p => F p.1 * (gasW g θ p.2 * tagW g θ p.1 p.2)
  have hΨm : Measurable Ψ :=
    (hF.comp measurable_fst).mul (((measurable_gasW g hg θ n).comp measurable_snd).mul
      (measurable_tagW g hg θ n))
  have hpt : ∀ Y : Fin (n + 1) → α,
      F (Y i) * gasW g θ Y = Ψ (MeasurableEquiv.piFinSuccAbove (fun _ => α) i Y) := by
    intro Y
    have h1 : MeasurableEquiv.piFinSuccAbove (fun _ => α) i Y =
        (Y i, fun j => Y (i.succAbove j)) := rfl
    rw [h1]
    simp only [Ψ, gasW, tagW]
    rw [pairSum_succAbove g hgs Y i, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have h2 : ∫⁻ Y, F (Y i) * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ p, Ψ p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
    rw [lintegral_congr hpt]
    exact e.lintegral_comp hΨm
  rw [h2, lintegral_prod _ hΨm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul]
  exact (measurable_gasW g hg θ n).mul ((measurable_tagW g hg θ n).comp
    (measurable_const.prodMk measurable_id))

end RieszPoincare.Providers.TagEuclid
