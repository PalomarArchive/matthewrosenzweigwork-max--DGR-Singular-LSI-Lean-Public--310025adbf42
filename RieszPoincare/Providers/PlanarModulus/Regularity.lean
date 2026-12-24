module

public import RieszPoincare.Providers.PlanarModulus.Kernel
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# The modulus hypothesis upgrades the a.e. bounds on `q` to everywhere bounds

Under the frozen alternative (2) (`w ≥ 0` nondecreasing on `[0,∞)` with
`∫_{(0,1]} w(r) r^{-1-s} dr < ∞`, `|1/q(x) - 1/q(y)| ≤ w(|x̃ - ỹ|)` for all lifts):
* `exists_small_w`: `inf_{r>0} w(r) = 0` (otherwise `r^{-1-s}` would be integrable at `0`);
* `bounds_everywhere`: `q₋ ≤ q ≤ q₊` a.e. implies `q₋ ≤ q ≤ q₊` everywhere (`1/q` is uniformly
  continuous and the a.e. set is dense).
This is a bookkeeping step (the source states `q₋ ≤ q ≤ q₊` without "a.e."; L4888).
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarModulus

lemma exists_small_w {s : ℝ} (hs : 0 < s) {w : ℝ → ℝ}
    (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ w r ≤ ε := by
  by_contra hcon
  push_neg at hcon
  have hint : IntegrableOn (fun r : ℝ => ε * r ^ (-1 - s)) (Ioc 0 1) := by
    refine hwi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_))
    · exact (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    · have hr0 : 0 < r := hr.1
      have hp : 0 < r ^ (-1 - s) := Real.rpow_pos_of_pos hr0 _
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hε hp)]
      exact mul_le_mul_of_nonneg_right (hcon r hr0 hr.2).le hp.le
  have hint2 : IntegrableOn (fun r : ℝ => r ^ (-1 - s)) (Ioo 0 1) := by
    have h3 : IntegrableOn (fun r : ℝ => ε⁻¹ * (ε * r ^ (-1 - s))) (Ioc 0 1) := hint.const_mul ε⁻¹
    have := h3.mono_set Ioo_subset_Ioc_self
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioo
    simp only
    field_simp
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hint2
  linarith

variable {d : ℕ}

lemma abs_minImage_eq_norm (w : UnitAddTorus (Fin d)) (m : Fin d) :
    |minImage w m| = ‖w m‖ := by
  rw [← coe_minImage w m, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2]
  simpa using abs_minImage_le w m

/-- **Everywhere bounds** from a.e. bounds and the modulus of `1/q`. -/
theorem bounds_everywhere {s : ℝ} (hs : 0 < s) {w : ℝ → ℝ} (hw0 : ∀ r, 0 ≤ w r)
    (hwm : MonotoneOn w (Ici 0))
    (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {q : UnitAddTorus (Fin d) → ℝ} {qlo qhi : ℝ} (hqlo : 0 < qlo)
    (hae : ∀ᵐ x, qlo ≤ q x ∧ q x ≤ qhi)
    (hmod : ∀ x y : EuclideanSpace ℝ (Fin d),
      |1 / q (torusProj d x) - 1 / q (torusProj d y)| ≤ w ‖x - y‖) :
    ∀ x, qlo ≤ q x ∧ q x ≤ qhi := by
  have hnull : volume {y : UnitAddTorus (Fin d) | ¬ (qlo ≤ q y ∧ q y ≤ qhi)} = 0 :=
    ae_iff.1 hae
  -- every open neighbourhood meets the good set
  have hmeet : ∀ x : UnitAddTorus (Fin d), ∀ ρ > 0, ∃ y, (∀ m, ‖y m - x m‖ < ρ) ∧
      qlo ≤ q y ∧ q y ≤ qhi := by
    intro x ρ hρ
    set V : Set (UnitAddTorus (Fin d)) := {y | ∀ m, ‖y m - x m‖ < ρ}
    have hV : IsOpen V := by
      have : V = ⋂ m, {y : UnitAddTorus (Fin d) | ‖y m - x m‖ < ρ} := by ext y; simp [V]
      rw [this]
      exact isOpen_iInter_of_finite fun m =>
        isOpen_lt ((continuous_apply m).sub continuous_const).norm continuous_const
    have hxV : x ∈ V := fun m => by simpa using hρ
    by_contra hcon
    push_neg at hcon
    have hsub : V ⊆ {y | ¬ (qlo ≤ q y ∧ q y ≤ qhi)} := fun y hy hb => by
      have := hcon y hy hb.1
      linarith [hb.2]
    exact (hV.measure_pos volume ⟨x, hxV⟩).ne' (measure_mono_null hsub hnull)
  have hqhi : qlo ≤ qhi := by
    obtain ⟨y, -, hy⟩ := hmeet 0 1 one_pos
    exact hy.1.trans hy.2
  have hqhi0 : 0 < qhi := hqlo.trans_le hqhi
  intro x
  -- `1/q(x) ∈ [1/q₊, 1/q₋]`
  have hclose : ∀ ε > 0, 1 / q x ≤ 1 / qlo + ε ∧ 1 / qhi - ε ≤ 1 / q x := by
    intro ε hε
    obtain ⟨r, hr0, -, hwr⟩ := exists_small_w hs hwi hε
    set ρ : ℝ := r / (d + 1)
    have hρ : 0 < ρ := by positivity
    obtain ⟨y, hyV, hy⟩ := hmeet x ρ hρ
    have hmod' := hmod (minImage y + minImage (x - y)) (minImage y)
    rw [torusProj_add, torusProj_minImage, torusProj_minImage, add_sub_cancel,
      add_sub_cancel_left] at hmod'
    have hnorm : ‖minImage (x - y)‖ ≤ r := by
      have hsq : ‖minImage (x - y)‖ ^ 2 ≤ r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hc : ∀ m, ‖minImage (x - y) m‖ ^ 2 ≤ ρ ^ 2 := by
          intro m
          rw [Real.norm_eq_abs, sq_abs]
          have h1 : |minImage (x - y) m| = ‖x m - y m‖ := by
            rw [abs_minImage_eq_norm]; rfl
          have h2 : ‖x m - y m‖ < ρ := by rw [← norm_neg, neg_sub]; exact hyV m
          rw [← sq_abs, h1]
          exact pow_le_pow_left₀ (norm_nonneg _) h2.le 2
        calc ∑ m, ‖minImage (x - y) m‖ ^ 2 ≤ ∑ _m : Fin d, ρ ^ 2 := Finset.sum_le_sum fun m _ => hc m
          _ = d * ρ ^ 2 := by simp
          _ ≤ r ^ 2 := by
            have hd1 : (0 : ℝ) < d + 1 := by positivity
            have : (d : ℝ) * ρ ^ 2 = r ^ 2 * (d / (d + 1) ^ 2) := by
              simp only [ρ]; field_simp
            rw [this]
            have : (d : ℝ) / (d + 1) ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith
            nlinarith [sq_nonneg r]
      nlinarith [norm_nonneg (minImage (x - y))]
    have hwle : w ‖minImage (x - y)‖ ≤ ε :=
      (hwm (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 hr0.le) hnorm).trans hwr
    have hb := hmod'.trans hwle
    have hy0 : 0 < q y := hqlo.trans_le hy.1
    have h1 : 1 / q y ≤ 1 / qlo := one_div_le_one_div_of_le hqlo hy.1
    have h2 : 1 / qhi ≤ 1 / q y := one_div_le_one_div_of_le hy0 hy.2
    rw [abs_le] at hb
    constructor <;> linarith [hb.1, hb.2]
  have hup : 1 / q x ≤ 1 / qlo := le_of_forall_pos_le_add fun ε hε => (hclose ε hε).1
  have hlo : 1 / qhi ≤ 1 / q x := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    linarith [(hclose ε hε).2]
  have hpos : 0 < q x := by
    by_contra h
    push_neg at h
    have : 1 / q x ≤ 0 := one_div_nonpos.2 h
    have : 0 < 1 / qhi := by positivity
    linarith
  exact ⟨(one_div_le_one_div hpos hqlo).1 hup, (one_div_le_one_div hqhi0 hpos).1 hlo⟩

end RieszPoincare.Providers.PlanarModulus
