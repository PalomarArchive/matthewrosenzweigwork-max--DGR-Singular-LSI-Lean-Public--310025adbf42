module

/-
`eq:periodic-bulk-diagonal` (App. A, L4475–L4477) for the constrained Gibbs law:

  `∑_i ‖L_i f‖²_{L²(P*)} ≥ (z₀/2) J(f)`,

proved by integrating the conditional replacement gap (`tilted_gap`, i.e.
`conditional_replacement_gap` for `ν*_Y`) over the other labels, using the one-slot
disintegration `P* = P*_{-i}(dY) ν*_Y(dx)` (`integral_slot_disint`, `gibbsRho_update`,
`gibbsB_update`).

The data are abstract `(Ω, σ)` Gibbs data: `ρ = c e^{-aE} 1{adm}` (`c > 0` a normalization),
`b = gibbsB`, `G ≥ 0` symmetric and measurable, `a ≥ 0`, and an admissibility predicate
invariant under relabeling, inherited by sub-configurations, with measurable level sets.
The two `Y`-level inputs are the source's: `Z*_Y ≥ z₀` (L4433–L4438,
`prop:periodic-bulk#insertion-mass`) and the row mass `∫ R_Y(x,·) dν*_Y ≤ δ ≤ 1/4`
(L4446–L4454), both only required when `Z*_Y > 0`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Disintegration
public import RieszPoincare.Providers.PeriodicBulk.TiltedGap

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

section Diagonal

variable (σ : Measure Ω) [IsProbabilityMeasure σ]
  (G : Ω → Ω → ℝ) (hG : ∀ x y, G x y = G y x) (hG0 : ∀ x y, 0 ≤ G x y)
  (hGm : Measurable fun q : Ω × Ω => G q.1 q.2) (a : ℝ) (ha : 0 ≤ a)
  (adm : ∀ n, (Fin n → Ω) → Prop) [∀ n Y, Decidable (adm n Y)]
  (hadm : ∀ n, MeasurableSet {Y : Fin n → Ω | adm n Y})
  (hperm : ∀ n (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)), adm n (Y ∘ e) ↔ adm n Y)
  (hmono : ∀ n (Y : Fin n → Ω) z, adm (n + 1) (addPt Y z) → adm n Y)
  (c : ℝ) (hc : 0 < c)
  (hρm : Measurable fun X : Fin N → Ω => c * gibbsRho G a adm X)
  (hbm : Measurable (gibbsB (N := N) G a adm))
  (hρ0 : ∀ X : Fin N → Ω, 0 ≤ c * gibbsRho G a adm X)
  (hb1 : ∀ p : (Fin N → Ω) × Ω, gibbsB G a adm p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, (fun X => c * gibbsRho G a adm X) (exch i p).1 *
      gibbsB G a adm (exch i p) = (fun X => c * gibbsRho G a adm X) p.1 * gibbsB G a adm p)

omit [MeasurableSpace Ω] in
lemma gibbsB_nonneg (p : (Fin N → Ω) × Ω) : 0 ≤ gibbsB G a adm p := by
  unfold gibbsB; split_ifs <;> positivity

include hG hG0 hGm ha hadm hperm hmono hc in
/-- **Diagonal bound for one label** (L4467–L4477): `(z₀/2) J_i(f) ≤ ‖L_i f‖²`. -/
theorem diag_slot (i : Fin N) (z₀ δ : ℝ) (hδ : δ ≤ 1 / 4)
    (hZ : ∀ X : Fin N → Ω, 0 < ∫ x, tilt G a adm i X x ∂σ →
      z₀ ≤ ∫ x, tilt G a adm i X x ∂σ)
    (hrow : ∀ X : Fin N → Ω, 0 < ∫ x, tilt G a adm i X x ∂σ → ∀ x,
      ∫ z, tilt G a adm i X z * missRate G a adm i X x z ∂σ ≤
        δ * ∫ x, tilt G a adm i X x ∂σ)
    (f : Lp ℝ 2 (Pstar σ fun X : Fin N → Ω => c * gibbsRho G a adm X))
    (F : (Fin N → Ω) → ℝ) (hFm : Measurable F)
    (hF : (f : _ → ℝ) =ᵐ[Pstar σ fun X : Fin N → Ω => c * gibbsRho G a adm X] F) :
    z₀ / 2 * ((1 / 2) * ∫ p, c * gibbsRho G a adm p.1 * gibbsB G a adm p * incr F i p ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod σ)) ≤
      ‖Lop σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) (gibbsB G a adm)
        hρm hbm hρ0 hb1 hbal i f‖ ^ 2 := by
  set π := Measure.pi fun _ : Fin N => σ
  have hb0 : ∀ p : (Fin N → Ω) × Ω, 0 ≤ (gibbsB G a adm) p := gibbsB_nonneg G a adm
  set g : (Fin N → Ω) → ℝ := fun X => ∫ z, (gibbsB G a adm) (X, z) * (F (Function.update X i z) - F X) ∂σ
  have hLg := Lop_apply_formula σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) (gibbsB G a adm) hρm hbm hρ0 hb1 hbal hb0 i f F hFm hF
  have hnorm : ‖Lop σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) (gibbsB G a adm) hρm hbm hρ0 hb1 hbal i f‖ ^ 2 = ∫ X, (fun X : Fin N → Ω => c * gibbsRho G a adm X) X * (g X * g X) ∂π := by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_Pstar σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) hρm hρ0 _ _ g g hLg hLg
  have hHb : Integrable (fun X => (fun X : Fin N → Ω => c * gibbsRho G a adm X) X * (g X * g X)) π := by
    have h1 : Integrable (fun X => (Lop σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) (gibbsB G a adm) hρm hbm hρ0 hb1 hbal i f : _ → ℝ) X ^ 2)
        (Pstar σ (fun X : Fin N → Ω => c * gibbsRho G a adm X)) := (Lp.memLp _).integrable_sq
    have h2 : Integrable (fun X => g X * g X) (Pstar σ (fun X : Fin N → Ω => c * gibbsRho G a adm X)) :=
      h1.congr (by filter_upwards [hLg] with X hX; rw [hX, sq])
    exact (integrable_withDensity_ofReal _ hρm hρ0 _).1 h2
  set Ha : (Fin N → Ω) × Ω → ℝ := fun p => (fun X : Fin N → Ω => c * gibbsRho G a adm X) p.1 * (gibbsB G a adm) p * incr F i p ^ 2
  have hHa : Integrable Ha (π.prod σ) :=
    integrable_rho_b_incr_sq σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) (gibbsB G a adm) hρm hbm hρ0 hb1 hbal hb0 i f F hF
  have hJ : ∫ p, Ha p ∂(π.prod σ) =
      ∫ X, ∫ x, ∫ z, Ha (Function.update X i x, z) ∂σ ∂σ ∂π := by
    rw [integral_prod _ hHa]
    exact (integral_slot_disint σ i _ hHa.integral_prod_left).2
  have hJint := (integral_slot_disint σ i _ hHa.integral_prod_left).1.integral_prod_left
  have hB := (integral_slot_disint σ i _ hHb).2
  have hBint := (integral_slot_disint σ i _ hHb).1.integral_prod_left
  have hF2 : Integrable (fun X => (fun X : Fin N → Ω => c * gibbsRho G a adm X) X * F X ^ 2) π := by
    have h1 : Integrable (fun X => (f : _ → ℝ) X ^ 2) (Pstar σ (fun X : Fin N → Ω => c * gibbsRho G a adm X)) := (Lp.memLp f).integrable_sq
    have h2 : Integrable (fun X => F X ^ 2) (Pstar σ (fun X : Fin N → Ω => c * gibbsRho G a adm X)) :=
      h1.congr (by filter_upwards [hF] with X hX; rw [hX])
    exact (integrable_withDensity_ofReal _ hρm hρ0 _).1 h2
  have hsec := (integral_slot_disint σ i _ hF2).1.prod_right_ae
  rw [hnorm, hB, show z₀ / 2 * ((1 / 2) * ∫ p, (fun X : Fin N → Ω => c * gibbsRho G a adm X) p.1 * (gibbsB G a adm) p * incr F i p ^ 2 ∂(π.prod σ)) =
      ∫ X, z₀ / 4 * ∫ x, ∫ z, Ha (Function.update X i x, z) ∂σ ∂σ ∂π by
    rw [integral_const_mul]
    change z₀ / 2 * ((1 / 2) * ∫ p, Ha p ∂(π.prod σ)) = _
    rw [hJ]; ring]
  refine integral_mono_ae (hJint.const_mul _) hBint ?_
  filter_upwards [hsec] with X hX
  -- pointwise in the exterior configuration `Y = X_{-i}`
  set t := tilt G a adm i X
  set R := missRate G a adm i X
  set w := c * Real.exp (-a * Em G i X)
  set φ : Ω → ℝ := fun x => F (Function.update X i x)
  have hw : 0 < w := mul_pos hc (Real.exp_pos _)
  have ht0 : ∀ x, 0 ≤ t x := fun x => (tilt_mem G a adm ha hG0 i X x).1
  have ht1 : ∀ x, t x ≤ 1 := fun x => (tilt_mem G a adm ha hG0 i X x).2
  have htm : Measurable t := measurable_tilt G a adm hGm hadm i X
  have hρu : ∀ x, (fun X : Fin N → Ω => c * gibbsRho G a adm X) (Function.update X i x) = w * t x := by
    intro x
    show c * gibbsRho G a adm (Function.update X i x) =
      c * Real.exp (-a * Em G i X) * tilt G a adm i X x
    rw [gibbsRho_update G a adm hG]; ring
  have hgu : ∀ x, (fun X : Fin N → Ω => c * gibbsRho G a adm X) (Function.update X i x) * (g (Function.update X i x) *
      g (Function.update X i x)) =
      w * (t x * (∫ z, t z * ((1 - R x z) * (φ z - φ x)) ∂σ) ^ 2) := by
    intro x
    rw [hρu]
    by_cases hx : adm N (Function.update X i x)
    · have : g (Function.update X i x) = ∫ z, t z * ((1 - R x z) * (φ z - φ x)) ∂σ := by
        simp only [g]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [gibbsB_update G a adm hperm hmono hG i X x z hx, Function.update_idem, φ, t, R]
        ring
      rw [this]; ring
    · rw [show t x = 0 from tilt_eq_zero G a adm i X x hx]; ring
  have hAu : ∀ x, ∫ z, Ha (Function.update X i x, z) ∂σ =
      w * (t x * ∫ z, t z * ((1 - R x z) * (φ z - φ x) ^ 2) ∂σ) := by
    intro x
    by_cases hx : adm N (Function.update X i x)
    · have : (fun z => Ha (Function.update X i x, z)) =
          fun z => (w * t x) * (t z * ((1 - R x z) * (φ z - φ x) ^ 2)) := by
        funext z
        simp only [Ha, incr, exch_fst, hρu, gibbsB_update G a adm hperm hmono hG i X x z hx,
          Function.update_idem, φ, t, R]
        ring
      rw [this, integral_const_mul]; ring
    · have h0 : t x = 0 := tilt_eq_zero G a adm i X x hx
      have : (fun z => Ha (Function.update X i x, z)) = fun _ => (0 : ℝ) := by
        funext z
        simp only [Ha, hρu, h0, mul_zero, zero_mul]
      rw [this, h0]; simp
  simp_rw [hAu, hgu]
  rw [integral_const_mul, integral_const_mul]
  have hB0 : 0 ≤ ∫ x, t x * (∫ z, t z * ((1 - R x z) * (φ z - φ x)) ∂σ) ^ 2 ∂σ :=
    integral_nonneg fun x => mul_nonneg (ht0 x) (sq_nonneg _)
  by_cases hZp : 0 < ∫ x, t x ∂σ
  · have hφ2 : Integrable (fun x => t x * φ x ^ 2) σ := by
      have := hX.const_mul w⁻¹
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [hρu, φ]
      field_simp
    have hgap := tilted_gap σ htm ht0 ht1 R (measurable_missRate G a adm hGm hadm i X)
      (fun x z => missRate_symm G a adm hperm hG i X x z)
      (fun x z => (missRate_mem G a adm ha hG0 i X x z).1)
      (fun x z => (missRate_mem G a adm ha hG0 i X x z).2) δ z₀ hδ hZp (hZ X hZp) (hrow X hZp)
      φ (hFm.comp (measurable_update X)) hφ2
    nlinarith
  · have hZ0 : ∫ x, t x ∂σ = 0 := le_antisymm (not_lt.1 hZp) (integral_nonneg ht0)
    have hae : t =ᵐ[σ] 0 := (integral_eq_zero_iff_of_nonneg ht0
      (integrable_tilt σ htm ht0 ht1)).1 hZ0
    have hA0 : ∫ x, t x * ∫ z, t z * ((1 - R x z) * (φ z - φ x) ^ 2) ∂σ ∂σ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      simp [hx]
    rw [hA0]
    nlinarith

include hG hG0 hGm ha hadm hperm hmono hc in
/-- **`eq:periodic-bulk-diagonal`** (L4475–L4477): `∑_i ‖L_i f‖² ≥ (z₀/2) J(f)`, with
`J(f) = ⟪f, -L f⟫`. -/
theorem gibbs_diagonal (z₀ δ : ℝ) (hδ : δ ≤ 1 / 4)
    (hZ : ∀ (i : Fin N) (X : Fin N → Ω), 0 < ∫ x, tilt G a adm i X x ∂σ →
      z₀ ≤ ∫ x, tilt G a adm i X x ∂σ)
    (hrow : ∀ (i : Fin N) (X : Fin N → Ω), 0 < ∫ x, tilt G a adm i X x ∂σ → ∀ x,
      ∫ z, tilt G a adm i X z * missRate G a adm i X x z ∂σ ≤
        δ * ∫ x, tilt G a adm i X x ∂σ)
    (f : Lp ℝ 2 (Pstar σ fun X : Fin N → Ω => c * gibbsRho G a adm X)) :
    z₀ / 2 * ⟪f, Tgen σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) (gibbsB G a adm)
        hρm hbm hρ0 hb1 hbal f⟫_ℝ ≤
      ∑ i, ‖Lop σ (fun X : Fin N → Ω => c * gibbsRho G a adm X) (gibbsB G a adm)
        hρm hbm hρ0 hb1 hbal i f‖ ^ 2 := by
  set F := (Lp.aestronglyMeasurable f).mk
  have hFm : Measurable F := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hF : (f : _ → ℝ) =ᵐ[_] F := (Lp.aestronglyMeasurable f).ae_eq_mk
  rw [inner_Tgen_formula σ _ _ hρm hbm hρ0 hb1 hbal (gibbsB_nonneg G a adm) f F hF,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    diag_slot σ G hG hG0 hGm a ha adm hadm hperm hmono c hc hρm hbm hρ0 hb1 hbal i z₀ δ hδ
      (hZ i) (hrow i) f F hFm hF

end Diagonal

end RieszPoincare.Providers.PeriodicBulk
