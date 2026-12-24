module

/-
Integral formulas for the replacement generator `Lop` (App. A, L4403–L4419):
the weak form of `L_i f(X) = ∫ b(X,z)[f(X^{i→z}) - f(X)] dσ(z)` and
`⟪f, -L_i f⟫ = ½ ∫ ρ b |f(X^{i→z}) - f(X)|²`, stated with measurable representatives.
-/
public import RieszPoincare.Providers.PeriodicBulk.Operator

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

section WithDensity

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {d : α → ℝ}

lemma integral_withDensity_ofReal (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (g : α → ℝ) :
    ∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (d x)) = ∫ x, d x * g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hd0 _)]

lemma integrable_withDensity_ofReal (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (g : α → ℝ) :
    Integrable g (μ.withDensity (fun x => ENNReal.ofReal (d x))) ↔
      Integrable (fun x => d x * g x) μ := by
  rw [integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hd0 _)]

lemma ae_withDensity_ofReal (hd : Measurable d) (p : α → Prop) :
    (∀ᵐ x ∂μ.withDensity (fun x => ENNReal.ofReal (d x)), p x) ↔
      ∀ᵐ x ∂μ, 0 < d x → p x := by
  rw [ae_withDensity_iff hd.ennreal_ofReal]
  simp [ENNReal.ofReal_eq_zero, not_le]

end WithDensity

section Model

variable (σ : Measure Ω) [IsProbabilityMeasure σ] (ρ : (Fin N → Ω) → ℝ)
  (b : (Fin N → Ω) × Ω → ℝ)
  (hρm : Measurable ρ) (hbm : Measurable b) (hρ0 : ∀ X, 0 ≤ ρ X) (hb1 : ∀ p, b p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p)

lemma coeFn_liftA_rep (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    (liftA σ ρ b hρm hbm hρ0 hb1 f : _ → ℝ) =ᵐ[Wmeas σ ρ b] fun p => F p.1 := by
  have q := qmp_of_map_le measurable_fst (map_fst_Wmeas_le σ ρ b hρm hbm hρ0 hb1)
  filter_upwards [coeFn_pullback measurable_fst (map_fst_Wmeas_le σ ρ b hρm hbm hρ0 hb1) f,
    q.ae_eq_comp hF] with p h1 h2
  rw [show (liftA σ ρ b hρm hbm hρ0 hb1 f : _ → ℝ) p = _ from h1]
  exact h2

lemma coeFn_exchU_liftA_rep (i : Fin N) (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f) : _ → ℝ) =ᵐ[Wmeas σ ρ b]
      fun p => F (exch i p).1 := by
  have hmp := measurePreserving_exch_Wmeas σ ρ b hbal i
  filter_upwards [coeFn_exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 f F hF)]
    with p h1 h2
  rw [h1]; exact h2

omit [IsProbabilityMeasure σ] in
include hρm hbm hρ0 in
lemma inner_Wmeas (hb0 : ∀ p, 0 ≤ b p) (u v : Lp ℝ 2 (Wmeas σ ρ b))
    (U' V' : (Fin N → Ω) × Ω → ℝ) (hu : (u : _ → ℝ) =ᵐ[Wmeas σ ρ b] U')
    (hv : (v : _ → ℝ) =ᵐ[Wmeas σ ρ b] V') :
    ⟪u, v⟫_ℝ = ∫ p, ρ p.1 * b p * (U' p * V' p)
      ∂((Measure.pi fun _ : Fin N => σ).prod σ) := by
  rw [MeasureTheory.L2.inner_def]
  have : ∫ p, ⟪(u : _ → ℝ) p, (v : _ → ℝ) p⟫_ℝ ∂(Wmeas σ ρ b) =
      ∫ p, U' p * V' p ∂(Wmeas σ ρ b) := by
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with p h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  rw [this, Wmeas, integral_withDensity_ofReal (d := fun p => ρ p.1 * b p) _
    ((hρm.comp measurable_fst).mul hbm)
    (fun p => mul_nonneg (hρ0 _) (hb0 _))]

/-- **Weak form of the generator**: `⟪L_i f, h⟫ = ∫ ρ b (F(X^{i→z}) - F(X)) H(X)`. -/
theorem inner_Lop_formula (hb0 : ∀ p, 0 ≤ b p) (i : Fin N) (f h : Lp ℝ 2 (Pstar σ ρ))
    (F H : (Fin N → Ω) → ℝ) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F)
    (hH : (h : _ → ℝ) =ᵐ[Pstar σ ρ] H) :
    ⟪Lop σ ρ b hρm hbm hρ0 hb1 hbal i f, h⟫_ℝ =
      ∫ p, ρ p.1 * b p * ((F (exch i p).1 - F p.1) * H p.1)
        ∂((Measure.pi fun _ : Fin N => σ).prod σ) := by
  rw [inner_Lop]
  refine inner_Wmeas σ ρ b hρm hbm hρ0 hb0 _ _ _ _ ?_
    (coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 h H hH)
  filter_upwards [Lp.coeFn_sub (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f))
      (liftA σ ρ b hρm hbm hρ0 hb1 f),
    coeFn_exchU_liftA_rep σ ρ b hρm hbm hρ0 hb1 hbal i f F hF,
    coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 f F hF] with p h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-- **Dirichlet form**: `⟪f, -L_i f⟫ = ½ ∫ ρ b (F(X^{i→z}) - F(X))²`. -/
theorem inner_neg_Lop_formula (hb0 : ∀ p, 0 ≤ b p) (i : Fin N) (f : Lp ℝ 2 (Pstar σ ρ))
    (F : (Fin N → Ω) → ℝ) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    ⟪f, -Lop σ ρ b hρm hbm hρ0 hb1 hbal i f⟫_ℝ =
      (1 / 2) * ∫ p, ρ p.1 * b p * (F (exch i p).1 - F p.1) ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod σ) := by
  rw [inner_neg_right, inner_self_Lop,
    ← real_inner_self_eq_norm_sq]
  have hsub : (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f) -
      liftA σ ρ b hρm hbm hρ0 hb1 f : _ → ℝ) =ᵐ[Wmeas σ ρ b]
        fun p => F (exch i p).1 - F p.1 := by
    filter_upwards [Lp.coeFn_sub (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f))
        (liftA σ ρ b hρm hbm hρ0 hb1 f),
      coeFn_exchU_liftA_rep σ ρ b hρm hbm hρ0 hb1 hbal i f F hF,
      coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 f F hF] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [inner_Wmeas σ ρ b hρm hbm hρ0 hb0 _ _ _ _ hsub hsub]
  simp only [← sq]
  ring

end Model

end RieszPoincare.Providers.PeriodicBulk
