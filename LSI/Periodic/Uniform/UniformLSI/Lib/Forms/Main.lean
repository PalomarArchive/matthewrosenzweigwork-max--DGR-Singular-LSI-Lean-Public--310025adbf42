module

public import Mathlib
public import UniformLSI.Lib.Forms.Reduce

/-!
# The internal form of the mobile Coulomb curvature

`mobile_internal_form` (thm:mobile-coulomb-forms, `eq:main-internal-form`): the Coulomb-core
interaction energy of a selected label set is bounded by the Dirichlet form of that label set plus
`β |S| ∫ v²`, with a constant uniform in `N`, `β ≤ B`, `ε ≤ R²`, `q`, `S`, `v`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Forms

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds
  UniformLSI.Lib.MobCurv UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState

noncomputable section

variable {d N : ℕ}

/-- An a.e. change of the densities does not change the law. -/
theorem repLaw_congr_ae' (g : Torus d → ℝ) (β : ℝ) {q q' : Fin N → Torus d → ℝ}
    (h : ∀ i, q i =ᵐ[torusHaar d] q' i) : repLaw g β q = repLaw g β q' := by
  have hX : ∀ᵐ X ∂configHaar d N, ∀ i, q i (X i) = q' i (X i) := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => torusHaar d) (i := i)).eventually
      (h i)
  have hW : (fun X => gibbsWeight g β q X) =ᵐ[configHaar d N] fun X => gibbsWeight g β q' X := by
    filter_upwards [hX] with X hX
    unfold gibbsWeight
    simp only [hX]
  unfold repLaw
  rw [integral_congr_ae hW]
  refine withDensity_congr_ae ?_
  filter_upwards [hW] with X hX
  rw [hX]

/-- Clamping references with a.e. two-sided bounds to pointwise bounds. -/
theorem clamp_pointwise {q2 : Fin N → Torus d → ℝ} (hm : ∀ i, Measurable (q2 i)) {lo hi : ℝ}
    (hlohi : lo ≤ hi) (hb : ∀ i, ∀ᵐ x ∂torusHaar d, lo ≤ q2 i x ∧ q2 i x ≤ hi)
    (h1 : ∀ i, ∫ x, q2 i x ∂torusHaar d = 1) :
    ∃ q3 : Fin N → Torus d → ℝ, (∀ i, Measurable (q3 i)) ∧ (∀ i x, lo ≤ q3 i x ∧ q3 i x ≤ hi) ∧
      (∀ i, q2 i =ᵐ[torusHaar d] q3 i) ∧ (∀ i, ∫ x, q3 i x ∂torusHaar d = 1) := by
  have hae : ∀ i, q2 i =ᵐ[torusHaar d] fun x => max lo (min (q2 i x) hi) := fun i => by
    filter_upwards [hb i] with x hx
    rw [min_eq_left hx.2, max_eq_right hx.1]
  refine ⟨fun i x => max lo (min (q2 i x) hi),
    fun i => measurable_const.max ((hm i).min measurable_const),
    fun i x => ⟨le_max_left _ _, max_le hlohi (min_le_right _ _)⟩, hae, fun i => ?_⟩
  rw [← integral_congr_ae (hae i), h1 i]

theorem lam_bounds {N m : ℕ} (hmN : m ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    β / N * N * m ≤ β * m ∧ β / N * (m : ℝ) ^ 2 ≤ β * m := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · have : m = 0 := by omega
    subst this; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    constructor
    · rw [div_mul_cancel₀ _ hN.ne']
    · rw [div_mul_eq_mul_div, div_le_iff₀ hN]
      nlinarith [mul_nonneg hβ hm0, mul_le_mul_of_nonneg_left hmN' (mul_nonneg hβ hm0)]

theorem mobile_internal_form (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    (B qlo qhi : ℝ) (hqlo : 0 < qlo) {R : ℝ} (hR : 0 < R) (hR16 : R ≤ 1 / 16) :
    ∃ Ci : ℝ, ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (S : Finset (Fin N)) (v : Config d N → ℝ) (hv : IsSmoothTest v),
        ∫ X, (β / N * ∑ i ∈ S, ∑ j ∈ S with i < j,
              shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j)) * v X ^ 2
            ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ≤
          Ci * ∫ X, ∑ i ∈ S, ∑ c : Fin d, labeledGradient v hv X (i, c) ^ 2
              ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
            Ci * β * S.card * ∫ X, v X ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q := by
  classical
  have _hR16 := hR16
  by_cases hqq : qlo ≤ qhi
  · obtain ⟨A, K, hA, hK, hF⟩ := fibre_ineq d hd a ha p hp hR qlo qhi hqlo hqq
    refine ⟨max A (2 * K), ?_⟩
    intro N β hβ hβB ε hε hεR q hqm hqb hq1 S v hv
    obtain ⟨q3, hq3m, hq3b, hq3ae, hq31⟩ := clamp_pointwise hqm hqq hqb hq1
    rw [repLaw_congr_ae' _ β hq3ae]
    obtain ⟨hSm, hS0, hSe, -, -⟩ := Replace.short_facts d hd ha hp hR ε
    have hq0 : ∀ i z, 0 ≤ q3 i z := fun i z => hqlo.le.trans (hq3b i z).1
    have hqle : ∀ i z, q3 i z ≤ qhi := fun i z => (hq3b i z).2
    have hZ := Zp_pos hSm hS0 hβ hq3m hq0 hqle hq31
    simp only [labeledGradient_apply]
    rw [integral_repLaw hSm hS0 hβ hq3m hq0 hqle hq31, integral_repLaw hSm hS0 hβ hq3m hq0 hqle hq31,
      integral_repLaw hSm hS0 hβ hq3m hq0 hqle hq31, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    have hτ : Function.Injective (⇑(S.orderEmbOfFin rfl)) := (S.orderEmbOfFin rfl).injective
    have hmN : S.card ≤ N := by simpa using Finset.card_le_univ S
    obtain ⟨Cg, hCg⟩ := exists_bound_of_isSmoothTest (Replace.isSmoothTest_short d hd a hp hR hε)
    have hgBM : BM (shortKernel d ((d : ℝ) - 2) a p R ε) := ⟨hSm, Cg, fun x => hCg (fun _ => x)⟩
    have hwBM : BM (gibbsWeight (shortKernel d ((d : ℝ) - 2) a p R ε) β q3 : Config d N → ℝ) :=
      bm_gibbsWeight hSm hS0 hβ hq3m hq0 hqle
    have hvBM : BM v := bm_smooth hv
    have hF1 : BM fun X : Config d N => (β / N * ∑ i ∈ S, ∑ j ∈ S with i < j,
        shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j)) * v X ^ 2 :=
      ((BM.const _).mul (BM.sum _ fun i _ => BM.sum _ fun j _ =>
        hgBM.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))).mul (hvBM.pow 2)
    have hF2 : BM fun X : Config d N => ∑ i ∈ S, ∑ c : Fin d, gradEntry v X (i, c) ^ 2 :=
      BM.sum _ fun i _ => BM.sum _ fun c _ => (bm_smooth (isSmoothTest_gradEntry hv (i, c))).pow 2
    refine slice_ineq hτ (hwBM.mul hF1) (hwBM.mul hF2) (hwBM.mul (hvBM.pow 2)) _ _ ?_
    intro X
    have hvX := isSmoothTest_slice (τ := ⇑(S.orderEmbOfFin rfl)) hv X
    have hlam0 : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Config d S.card → ℝ, ∀ u, ρ u =
        (∏ l, q3 ((S.orderEmbOfFin rfl) l) (u l)) *
          Real.exp (-(β / N * pairEnergy (shortKernel d ((d : ℝ) - 2) a p R ε) u +
            β / N * mixedE (shortKernel d ((d : ℝ) - 2) a p R ε)
              (⇑(S.orderEmbOfFin rfl)) X u)) := ⟨_, fun _ => rfl⟩
    have hF' := hF N S.card (⇑(S.orderEmbOfFin rfl)) ε hε
      (fun l => q3 ((S.orderEmbOfFin rfl) l)) ⟨fun l => hq3m _, fun l x => hq3b _ x⟩ (β / N)
      hlam0 X _ hvX
    simp only [← hρ] at hF'
    obtain ⟨hb1, hb2⟩ := lam_bounds hmN hβ
    set W : ℝ := Real.exp (-(β / N) * extE (shortKernel d ((d : ℝ) - 2) a p R ε)
      (⇑(S.orderEmbOfFin rfl)) X) *
      ∏ k ∈ extSet (⇑(S.orderEmbOfFin rfl)), q3 k (X k) with hW
    have hW0 : 0 ≤ W := mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun k _ => hq0 k _)
    have e1 : ∀ u : Config d S.card,
        gibbsWeight (shortKernel d ((d : ℝ) - 2) a p R ε) β q3
            (slice (⇑(S.orderEmbOfFin rfl)) X u) *
          ((β / N * ∑ i ∈ S, ∑ j ∈ S with i < j,
              shortKernel d ((d : ℝ) - 2) a p R ε
                (slice (⇑(S.orderEmbOfFin rfl)) X u i - slice (⇑(S.orderEmbOfFin rfl)) X u j)) *
            v (slice (⇑(S.orderEmbOfFin rfl)) X u) ^ 2) =
        W * ((β / N * pairEnergy (shortKernel d ((d : ℝ) - 2) a p R ε) u) *
            v (slice (⇑(S.orderEmbOfFin rfl)) X u) ^ 2 *
          ρ u) := by
      intro u
      rw [gibbsWeight_slice hSe hτ β q3 X u, slice_energy _ S X u, hρ u]
      ring
    have e2 : ∀ u : Config d S.card,
        gibbsWeight (shortKernel d ((d : ℝ) - 2) a p R ε) β q3
            (slice (⇑(S.orderEmbOfFin rfl)) X u) *
          (∑ i ∈ S, ∑ c : Fin d,
            gradEntry v (slice (⇑(S.orderEmbOfFin rfl)) X u) (i, c) ^ 2) =
        W * ((∑ l, ∑ c : Fin d, gradEntry
              (fun u : Config d S.card => v (slice (⇑(S.orderEmbOfFin rfl)) X u)) u (l, c) ^ 2) *
          ρ u) := by
      intro u
      rw [gibbsWeight_slice hSe hτ β q3 X u, slice_grad hv S X u, hρ u]
      ring
    have e3 : ∀ u : Config d S.card,
        gibbsWeight (shortKernel d ((d : ℝ) - 2) a p R ε) β q3
            (slice (⇑(S.orderEmbOfFin rfl)) X u) *
          (v (slice (⇑(S.orderEmbOfFin rfl)) X u) ^ 2) =
        W * (v (slice (⇑(S.orderEmbOfFin rfl)) X u) ^ 2 *
          ρ u) := by
      intro u
      rw [gibbsWeight_slice hSe hτ β q3 X u, hρ u]
      ring
    have hrho : ∀ u : Config d S.card, 0 ≤ ρ u := fun u => by
      rw [hρ u]
      exact mul_nonneg (Finset.prod_nonneg fun l _ => hq0 _ _) (Real.exp_pos _).le
    have hI2 : 0 ≤ ∫ u, (∑ l, ∑ c : Fin d, gradEntry
        (fun u : Config d S.card => v (slice (⇑(S.orderEmbOfFin rfl)) X u)) u (l, c) ^ 2) * ρ u
        ∂configHaar d S.card :=
      integral_nonneg fun u => mul_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg
        fun c _ => sq_nonneg _) (hrho u)
    have hI3 : 0 ≤ ∫ u, v (slice (⇑(S.orderEmbOfFin rfl)) X u) ^ 2 * ρ u ∂configHaar d S.card :=
      integral_nonneg fun u => mul_nonneg (sq_nonneg _) (hrho u)
    have hK' : K * (β / N * N * S.card + β / N * (S.card : ℝ) ^ 2) ≤
        max A (2 * K) * β * S.card := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hK
      have h2 := mul_le_mul_of_nonneg_right (le_max_right A (2 * K))
        (mul_nonneg hβ (Nat.cast_nonneg S.card))
      nlinarith [h1, h2]
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_congr_ae (Filter.Eventually.of_forall e2),
      integral_congr_ae (Filter.Eventually.of_forall e3),
      integral_const_mul, integral_const_mul, integral_const_mul]
    calc _ ≤ W * _ := mul_le_mul_of_nonneg_left hF' hW0
      _ ≤ W * _ := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left A (2 * K)) hI2)
          (mul_le_mul_of_nonneg_right hK' hI3)) hW0
      _ = _ := by ring
  · refine ⟨0, ?_⟩
    intro N β hβ hβB ε hε hεR q hqm hqb hq1 S v hv
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS
      simp
    · exfalso
      obtain ⟨x, hx⟩ := (hqb ⟨0, hN⟩).exists
      exact hqq (hx.1.trans hx.2)

end

end UniformLSI.Lib.Forms
