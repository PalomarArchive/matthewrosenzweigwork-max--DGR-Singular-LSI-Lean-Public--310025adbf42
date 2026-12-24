module

/-
`G`-normalised one-tag facts for `prop:periodic-bulk#cell-mass-bounds` (App. A, L4364–L4369 and
L4768–L4778):

> `z_* ≤ Z_Y ≤ 1`, `dν_Y/dm ≤ q₊/z_* =: D₀`. ...
> Each cell `C` satisfies `c_{K,M} l^d ≤ ν_Y(C) ≤ D₀ l^d`. For the lower bound, the average of
> `U_Y` on `C` is bounded. ... Apply Jensen, `q ≥ q₋` and `Z_Y ≤ 1`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). The audited `Assembly2.tagLaw` uses the raw


* `tagWeightG g q β c i X x = q(x) e^{-(β/N) ∑_{j ≠ i} G(x - X_j)}` (the source's `q e^{-U_Y}`);
  `tagWeightG_eq`: it is `e^{-(β/N)(N-1)c}` times `tagWeight`, so `ν_Y` is unchanged;
* `tagZG_le_one`: the source's `Z_Y = ∫ q e^{-U_Y} ≤ 1` (`G ≥ 0`, `∫ q = 1`);
* `tagLaw_ge`: `ν_Y(A) ≥ ∫_A q e^{-U_Y}` (consequence of `Z_Y ≤ 1`);
* `tagLaw_le_vol`: `ν_Y(A) ≤ D₀ m(A)` (upper cell-mass bound, from `tagLaw_le_smul`);
* `setIntegral_exp_neg_ge`: Jensen on a set, `∫_A q e^{-U} ≥ q₋ m(A) e^{-⨍_A U}`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OneTagBounds

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk.Assembly2

variable {d N : ℕ}

/-- The `G`-normalised one-tag density `q(x) e^{-(β/N) ∑_{j ≠ i} (g + c)(x - X_j)}`. -/
noncomputable def tagWeightG (g q : UnitAddTorus (Fin d) → ℝ) (β c : ℝ) (i : Fin N)
    (X : Configuration d N) (x : UnitAddTorus (Fin d)) : ℝ :=
  q x * Real.exp (-(β / N * ∑ j ∈ univ.erase i, (g (x - X j) + c)))

lemma tagWeightG_eq (g q : UnitAddTorus (Fin d) → ℝ) (β c : ℝ) (i : Fin N)
    (X : Configuration d N) (x : UnitAddTorus (Fin d)) :
    tagWeightG g q β c i X x =
      Real.exp (-(β / N * ((univ.erase i).card * c))) * tagWeight g q β i X x := by
  unfold tagWeightG tagWeight tagPot
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [show -(β / N * (∑ j ∈ univ.erase i, g (x - X j) + (univ.erase i).card * c)) =
    -(β / N * ((univ.erase i).card * c)) + -(β / N * ∑ j ∈ univ.erase i, g (x - X j)) by ring,
    Real.exp_add]
  ring

lemma tagWeightG_le (g q : UnitAddTorus (Fin d) → ℝ) (c : ℝ) (hgl : ∀ x, -c ≤ g x)
    (hq0 : ∀ x, 0 ≤ q x) (β : ℝ) (hβ : 0 ≤ β) (i : Fin N) (X : Configuration d N)
    (x : UnitAddTorus (Fin d)) : tagWeightG g q β c i X x ≤ q x := by
  unfold tagWeightG
  have h : 0 ≤ β / N * ∑ j ∈ univ.erase i, (g (x - X j) + c) :=
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ => by linarith [hgl (x - X j)])
  calc q x * Real.exp (-(β / N * ∑ j ∈ univ.erase i, (g (x - X j) + c)))
      ≤ q x * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (hq0 x)
    _ = q x := mul_one _

lemma tagWeightG_nonneg (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 ≤ q x) (β c : ℝ)
    (i : Fin N) (X : Configuration d N) (x : UnitAddTorus (Fin d)) :
    0 ≤ tagWeightG g q β c i X x :=
  mul_nonneg (hq0 x) (Real.exp_pos _).le

section Bounds

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (c : ℝ) (hc : 0 ≤ c)
  (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
  (β : ℝ) (hβ : 0 ≤ β)

include hgm hqm in
lemma measurable_tagWeightG (i : Fin N) (X : Configuration d N) :
    Measurable (tagWeightG g q β c i X) := by
  unfold tagWeightG
  refine hqm.mul (Measurable.exp (Measurable.neg ?_))
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    (hgm.comp (measurable_id.sub measurable_const)).add measurable_const)

include hgm hgl hqm hq0 hq1 hβ in
lemma integrable_tagWeightG (i : Fin N) (X : Configuration d N) :
    Integrable (tagWeightG g q β c i X) (volume : Measure (UnitAddTorus (Fin d))) := by
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  refine hqi.mono (measurable_tagWeightG g q hgm c hqm β i X).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (tagWeightG_nonneg g q hq0 β c i X x), Real.norm_of_nonneg (hq0 x)]
  exact tagWeightG_le g q c hgl hq0 β hβ i X x

include hgm hgl hqm hq0 hq1 hβ in
/-- **`Z_Y ≤ 1`** for the `G`-normalised partition function (L4366). -/
theorem tagZG_le_one (i : Fin N) (X : Configuration d N) :
    ∫ x, tagWeightG g q β c i X x ≤ 1 := by
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  calc ∫ x, tagWeightG g q β c i X x ≤ ∫ x, q x :=
        integral_mono (integrable_tagWeightG g q hgm c hgl hqm hq0 hq1 β hβ i X) hqi
          fun x => tagWeightG_le g q c hgl hq0 β hβ i X x
    _ = 1 := hq1

include hgm hc hgl hqm hq0 hq1 hβ in
/-- **`ν_Y(A) ≥ ∫_A q e^{-U_Y}`** (from `Z_Y ≤ 1`, L4778). -/
theorem tagLaw_ge (i : Fin N) (X : Configuration d N) (A : Set (UnitAddTorus (Fin d)))
    (hA : MeasurableSet A) :
    ENNReal.ofReal (∫ x in A, tagWeightG g q β c i X x) ≤ tagLaw g q β i X A := by
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  have hq1' : 0 < ∫ x, q x := by rw [hq1]; exact one_pos
  set Zt := ∫ x, tagWeight g q β i X x with hZt
  have hZt0 : 0 < Zt := tagZ_pos g q hgm c hc hgl hqm hq0 β hβ hqi hq1' i X
  set E := Real.exp (-(β / N * ((univ.erase i).card * c))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- `E Z ≤ 1`
  have hEZ : E * Zt ≤ 1 := by
    have := tagZG_le_one g q hgm c hgl hqm hq0 hq1 β hβ i X
    simp_rw [tagWeightG_eq] at this
    rwa [integral_const_mul] at this
  have hpt : ∀ x, tagWeightG g q β c i X x ≤ tagWeight g q β i X x / Zt := by
    intro x
    rw [tagWeightG_eq, le_div_iff₀ hZt0]
    have h0 := tagWeight_nonneg g q hq0 β i X x
    calc E * tagWeight g q β i X x * Zt = (E * Zt) * tagWeight g q β i X x := by ring
      _ ≤ 1 * tagWeight g q β i X x := mul_le_mul_of_nonneg_right hEZ h0
      _ = tagWeight g q β i X x := one_mul _
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_tagWeightG g q hgm c hgl hqm hq0 hq1 β hβ i X).integrableOn
    (Filter.Eventually.of_forall fun x => tagWeightG_nonneg g q hq0 β c i X x)]
  unfold tagLaw NormalizedTilt
  rw [withDensity_apply _ hA]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)

end Bounds

/-- **Upper cell mass** (L4768): `ν_Y(A) ≤ D₀ m(A)`, `D₀ = q₊ e^{Bc} e^{B K_q}`. -/
theorem tagLaw_le_vol (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g)
    (hgi : Integrable g (volume : Measure (UnitAddTorus (Fin d)))) (c : ℝ) (hc : 0 ≤ c)
    (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (qh : ℝ)
    (hqh : ∀ x, q x ≤ qh) (hq1 : ∫ x, q x = 1) (Kq : ℝ)
    (hKq : ∀ y, ∫ x, (g (x - y) + c) * q x ≤ Kq) (B β : ℝ) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (i : Fin N) (X : Configuration d N) (A : Set (UnitAddTorus (Fin d))) :
    tagLaw g q β i X A ≤
      ENNReal.ofReal (qh * Real.exp (B * c) * Real.exp (B * Kq)) * volume A :=
  tagLaw_le_smul g q hgm hgi c hc hgl hqm hq0 qh hqh hq1 Kq hKq B β hβ hβB i X A

/-- **Jensen on a set** (L4776–L4778): if `q ≥ q₋ ≥ 0` on `A`, `0 < m(A) < ∞` and `U` is integrable
on `A` with `U ≥ 0` and `q` integrable on `A`, then `∫_A q e^{-U} ≥ q₋ m(A) e^{-⨍_A U}`. -/
theorem setIntegral_exp_neg_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A : Set Ω}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (hμA0 : 0 < μ.real A) {q U : Ω → ℝ} {ql : ℝ}
    (hql : 0 ≤ ql) (hq : ∀ x ∈ A, ql ≤ q x) (hqm : Measurable q) (hUm : Measurable U)
    (hUi : IntegrableOn U A μ) (hU0 : ∀ x ∈ A, 0 ≤ U x) (hqi : IntegrableOn q A μ) :
    ql * μ.real A * Real.exp (-((∫ x in A, U x ∂μ) / μ.real A)) ≤
      ∫ x in A, q x * Real.exp (-U x) ∂μ := by
  set m := (∫ x in A, U x ∂μ) / μ.real A with hm
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA
  have hUi' : Integrable U (μ.restrict A) := hUi
  -- `e^{-U} ≥ e^{-m}((1 + m) - U)`
  have hpt : ∀ x, Real.exp (-m) * ((1 + m) - U x) ≤ Real.exp (-U x) := by
    intro x
    have := Real.add_one_le_exp (-(U x - m))
    have h2 : Real.exp (-U x) = Real.exp (-m) * Real.exp (-(U x - m)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hlin : ∫ x in A, Real.exp (-m) * ((1 + m) - U x) ∂μ = Real.exp (-m) * μ.real A := by
    rw [integral_const_mul, integral_sub (integrable_const _) hUi']
    congr 1
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    rw [hm]
    field_simp
    ring
  have hexpi : IntegrableOn (fun x => Real.exp (-U x)) A μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hUm.neg.exp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by linarith [hU0 x hx])
  have hqexp : IntegrableOn (fun x => q x * Real.exp (-U x)) A μ := by
    refine Integrable.mono' hqi.norm (hqm.mul hUm.neg.exp).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hU0 x hx]))
  have h1 : ∫ x in A, ql * Real.exp (-U x) ∂μ ≤ ∫ x in A, q x * Real.exp (-U x) ∂μ :=
    setIntegral_mono_on (hexpi.const_mul ql) hqexp hA fun x hx =>
      mul_le_mul_of_nonneg_right (hq x hx) (Real.exp_pos _).le
  have h2 : ∫ x in A, Real.exp (-m) * ((1 + m) - U x) ∂μ ≤ ∫ x in A, Real.exp (-U x) ∂μ :=
    integral_mono (((integrable_const (1 + m)).sub hUi').const_mul _) hexpi hpt
  rw [hlin] at h2
  rw [integral_const_mul] at h1
  calc ql * μ.real A * Real.exp (-m) = ql * (Real.exp (-m) * μ.real A) := by ring
    _ ≤ ql * ∫ x in A, Real.exp (-U x) ∂μ := mul_le_mul_of_nonneg_left h2 hql
    _ ≤ _ := h1

end RieszPoincare.Providers.PeriodicBulk.Assembly3
