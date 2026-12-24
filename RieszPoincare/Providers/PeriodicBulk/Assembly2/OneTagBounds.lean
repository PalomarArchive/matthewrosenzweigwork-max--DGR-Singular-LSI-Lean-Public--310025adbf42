module

/-
`prop:periodic-bulk#one-tag-bounds` (App. A, L4363–L4369): partition and density bounds of the
one-tag law `ν_Y` of `OneTag.lean`.

> The Jensen calculation proving (conditional-tag-upper), with `a|Y| ≤ B` and
> `‖G * q‖_∞ ≤ q₊ ‖G‖₁`, gives `z_* := e^{-B q₊ ‖G‖₁} ≤ Z_Y ≤ 1`, `dν_Y/dm ≤ q₊/z_* =: D₀`.

INTERNAL PROVIDER STATEMENTS. With the raw kernel `g ≥ -c` (so `G = g + c ≥ 0`), `q ≤ q₊`,
`∫ q = 1`, and `K_q ≥ sup_y ∫ G(x - y) q(x) dx` (the source's `q₊ ‖G‖₁`), for `0 ≤ β ≤ B`:
* `tagZ_ge`: `Z_Y = ∫ q e^{-U_Y} ≥ e^{-B K_q}` (Jensen; `z_*`);
* `tagLaw_le_smul`: `ν_Y ≤ D₀ m` with `D₀ = q₊ e^{Bc} e^{B K_q}` (with `G` in place of `g`, as
  in the source, the factor `e^{Bc}` is absent; `ν_Y` is the same measure).
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OneTag
public import RieszPoincare.Providers.TorusKernel.Insertion

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly2

open MeasureTheory Finset
open scoped ENNReal

variable {d N : ℕ}

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g)
  (hgi : Integrable g (volume : Measure (UnitAddTorus (Fin d)))) (c : ℝ) (hc : 0 ≤ c)
  (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (qh : ℝ) (hqh : ∀ x, q x ≤ qh)
  (hq1 : ∫ x, q x = 1) (Kq : ℝ) (hKq : ∀ y, ∫ x, (g (x - y) + c) * q x ≤ Kq)
  (B β : ℝ) (hβ : 0 ≤ β) (hβB : β ≤ B)

include hgi hqm hq0 hqh in
lemma integrable_shift_mul (y : UnitAddTorus (Fin d)) :
    Integrable (fun x => (g (x - y) + c) * q x) (volume : Measure (UnitAddTorus (Fin d))) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have h1 : Integrable (fun x => g (x - y) + c) (volume : Measure (UnitAddTorus (Fin d))) :=
    (hgi.comp_sub_right y).add (integrable_const c)
  refine h1.mul_bdd (c := qh) hqm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hq0 x)]; exact hqh x

include hgm hgi hc hgl hqm hq0 hqh hq1 hKq hβ hβB in
/-- **`z_* ≤ Z_Y`** (L4364–L4367): `∫ q e^{-U_Y} ≥ e^{-B K_q}`. -/
theorem tagZ_ge (i : Fin N) (X : Configuration d N) :
    Real.exp (-(B * Kq)) ≤ ∫ x, tagWeight g q β i X x := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  have hKq0 : 0 ≤ Kq := (integral_nonneg fun x => mul_nonneg (by linarith [hgl (x - X i)]) (hq0 x)).trans
    (hKq (X i))
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  set ρ := (volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi (Filter.Eventually.of_forall hq0), hq1,
      ENNReal.ofReal_one]
  set U : UnitAddTorus (Fin d) → ℝ := fun x => β / N * ∑ j ∈ univ.erase i, (g (x - X j) + c)
  have hUm : Measurable U := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    (hgm.comp (measurable_id.sub_const _)).add_const c)
  have hU0 : ∀ x, 0 ≤ U x := fun x => mul_nonneg (div_nonneg hβ hN.le)
    (sum_nonneg fun j _ => by linarith [hgl (x - X j)])
  have hcard : ((univ.erase i).card : ℝ) ≤ N := by
    have := card_erase_le (s := (univ : Finset (Fin N))) (a := i)
    simp only [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  -- `∫ U dρ ≤ B K_q`
  have hUint : ∫⁻ x, ENNReal.ofReal (U x) ∂ρ ≤ ENNReal.ofReal (B * Kq) := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (f := fun x => ENNReal.ofReal (q x))
      (ENNReal.measurable_ofReal.comp hqm) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e : ∀ x, ((fun x => ENNReal.ofReal (q x)) * fun x => ENNReal.ofReal (U x)) x =
        ENNReal.ofReal (β / N) * ∑ j ∈ univ.erase i, ENNReal.ofReal ((g (x - X j) + c) * q x) := by
      intro x
      simp only [Pi.mul_apply, U]
      rw [← ENNReal.ofReal_mul (hq0 x), ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (by linarith [hgl (x - X j)]) (hq0 x)), ← ENNReal.ofReal_mul
        (div_nonneg hβ hN.le)]
      congr 1
      rw [← sum_mul]; ring
    simp_rw [e]
    have hmeas : ∀ j ∈ univ.erase i, AEMeasurable
        (fun x => ENNReal.ofReal ((g (x - X j) + c) * q x)) volume := fun j _ => by
      exact (ENNReal.measurable_ofReal.comp (((hgm.comp (measurable_id.sub_const (X j))).add_const
        c).mul hqm)).aemeasurable
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ hmeas]
    have hj : ∀ j ∈ univ.erase i, ∫⁻ x, ENNReal.ofReal ((g (x - X j) + c) * q x) ≤
        ENNReal.ofReal Kq := fun j _ => by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_shift_mul g q hgi c hqm hq0 qh hqh (X j))
        (Filter.Eventually.of_forall fun x => mul_nonneg (by linarith [hgl (x - X j)]) (hq0 x))]
      exact ENNReal.ofReal_le_ofReal (hKq (X j))
    calc ENNReal.ofReal (β / N) * ∑ j ∈ univ.erase i, ∫⁻ x, ENNReal.ofReal ((g (x - X j) + c) * q x)
        ≤ ENNReal.ofReal (β / N) * ∑ _j ∈ univ.erase i, ENNReal.ofReal Kq := by gcongr with j hj'; exact hj j hj'
      _ = ENNReal.ofReal (β / N * ((univ.erase i).card * Kq)) := by
        rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (div_nonneg hβ hN.le)]
      _ ≤ ENNReal.ofReal (B * Kq) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, div_le_iff₀ hN]
        have h1 := mul_le_mul_of_nonneg_left hcard (mul_nonneg hβ hKq0)
        have h2 := mul_le_mul_of_nonneg_right hβB (mul_nonneg hN.le hKq0)
        nlinarith
  have hJ := RieszPoincare.Providers.TorusKernel.jensen_exp_neg ρ hUm hU0
    (mul_nonneg (hβ.trans hβB) hKq0) hUint
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (f := fun x => ENNReal.ofReal (q x))
    (ENNReal.measurable_ofReal.comp hqm) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    at hJ
  have hT := integrable_tagWeight g q hgm c hc hgl hqm hq0 β hβ hqi i X
  have hle : ∫⁻ x, ((fun x => ENNReal.ofReal (q x)) * fun x => ENNReal.ofReal (Real.exp (-U x))) x ≤
      ENNReal.ofReal (∫ x, tagWeight g q β i X x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hT
      (Filter.Eventually.of_forall (tagWeight_nonneg g q hq0 β i X))]
    refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hq0 x)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hq0 x))
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    simp only [U, tagPot, sum_add_distrib, sum_const, nsmul_eq_mul]
    have : 0 ≤ β / N * ((univ.erase i).card * c) := by positivity
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (tagWeight_nonneg g q hq0 β i X))).1
    (hJ.trans hle)

include hgm hgi hc hgl hqm hq0 hqh hq1 hKq hβ hβB in
/-- **`dν_Y/dm ≤ D₀`** (L4364–L4369): `ν_Y ≤ D₀ m`, `D₀ = q₊ e^{Bc} e^{B K_q}`. -/
theorem tagLaw_le_smul (i : Fin N) (X : Configuration d N) :
    tagLaw g q β i X ≤
      ENNReal.ofReal (qh * Real.exp (B * c) * Real.exp (B * Kq)) • (volume : Measure (UnitAddTorus (Fin d))) := by
  have hZ := tagZ_ge g q hgm hgi c hc hgl hqm hq0 qh hqh hq1 Kq hKq B β hβ hβB i X
  set Zt := ∫ x, tagWeight g q β i X x
  have hZ0 : 0 < Zt := lt_of_lt_of_le (Real.exp_pos _) hZ
  have hpt : ∀ x, tagWeight g q β i X x / Zt ≤ qh * Real.exp (B * c) * Real.exp (B * Kq) := by
    intro x
    have h1 := tagWeight_le g q c hc hgl hq0 β hβ i X x
    have h2 : q x * Real.exp (β * c) ≤ qh * Real.exp (B * c) :=
      mul_le_mul (hqh x) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hβB hc)) (Real.exp_pos _).le
        ((hq0 x).trans (hqh x))
    have h3 : 1 / Zt ≤ Real.exp (B * Kq) := by
      rw [div_le_iff₀ hZ0]
      calc (1 : ℝ) = Real.exp (B * Kq) * Real.exp (-(B * Kq)) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp (B * Kq) * Zt := mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
    rw [div_eq_mul_one_div]
    exact mul_le_mul (h1.trans h2) h3 (by positivity) (by
      have := (hq0 x).trans (hqh x); positivity)
  refine Measure.le_iff.2 fun S hS => ?_
  unfold tagLaw NormalizedTilt
  rw [withDensity_apply _ hS, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)

end RieszPoincare.Providers.PeriodicBulk.Assembly2
