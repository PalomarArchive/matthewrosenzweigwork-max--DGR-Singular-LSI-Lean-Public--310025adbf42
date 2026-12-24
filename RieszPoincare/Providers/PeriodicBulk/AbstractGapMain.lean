module

/-
`app:periodicbulk#abstract-replacement-gap` (App. A, L4562–L4644; interface L2402–L2412):
the expansion of `‖L f‖²` into diagonal, rectangle (mixed-increment) and remainder terms, the
squared-generator lower bound, and the variance gap `c Var_{P*} f ≤ J(f)`.
-/
public import RieszPoincare.Providers.PeriodicBulk.AbstractGapAssembly

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Joint weight `w₂(X; z, v) = ρ(X) b(X,z) b(X,v) (1 - T_X(z,v))`. -/
def jointW (ρ : (Fin N → Ω) → ℝ) (b : (Fin N → Ω) × Ω → ℝ) (Tk : (Fin N → Ω) → Ω → Ω → ℝ)
    (p : (Fin N → Ω) × (Fin 2 → Ω)) : ℝ :=
  ρ p.1 * b (p.1, p.2 0) * b (p.1, p.2 1) * (1 - Tk p.1 (p.2 0) (p.2 1))

section Model

variable (σ : Measure Ω) [IsProbabilityMeasure σ] (ρ : (Fin N → Ω) → ℝ)
  (b : (Fin N → Ω) × Ω → ℝ)
  (hρm : Measurable ρ) (hbm : Measurable b) (hρ0 : ∀ X, 0 ≤ ρ X) (hb1 : ∀ p, b p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p)
  (hb0 : ∀ p, 0 ≤ b p)

/-- `a_i(X,z) = b(X,z) (F(X^{i→z}) - F(X))`. -/
def aInc (F : (Fin N → Ω) → ℝ) (i : Fin N) (p : (Fin N → Ω) × Ω) : ℝ := b p * incr F i p

include hρm hbm hρ0 hb1 hbal hb0 in
lemma integrable_g (i : Fin N) (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hFm : Measurable F) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    Integrable (fun p => ρ p.1 * aInc b F i p ^ 2) ((Measure.pi fun _ : Fin N => σ).prod σ) := by
  have h := integrable_rho_b_incr_sq σ ρ b hρm hbm hρ0 hb1 hbal hb0 i f F hF
  refine h.mono ((hρm.comp measurable_fst).mul
    ((hbm.mul (measurable_incr F hFm i)).pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  have hb2 : b p ^ 2 ≤ b p := by nlinarith [hb0 p, hb1 p]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ0 _) (sq_nonneg _)),
    abs_of_nonneg (mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (sq_nonneg _))]
  simp only [aInc]
  calc ρ p.1 * (b p * incr F i p) ^ 2 = ρ p.1 * (b p ^ 2 * incr F i p ^ 2) := by ring
    _ ≤ ρ p.1 * (b p * incr F i p ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)) (hρ0 _)
    _ = _ := by ring

include hρm hbm hρ0 hb1 hbal hb0 in
lemma integrable_triple (i j : Fin N) (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hFm : Measurable F) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F)
    (M : (Fin N → Ω) × (Ω × Ω) → ℝ) (hMm : Measurable M) (hM1 : ∀ q, |M q| ≤ 1) :
    Integrable (fun q : (Fin N → Ω) × (Ω × Ω) =>
      ρ q.1 * (aInc b F i (q.1, q.2.1) * aInc b F j (q.1, q.2.2)) * M q)
      ((Measure.pi fun _ : Fin N => σ).prod (σ.prod σ)) := by
  set π := Measure.pi fun _ : Fin N => σ
  have hφ1 : MeasurePreserving (Prod.map id Prod.fst) (π.prod (σ.prod σ)) (π.prod σ) :=
    (MeasurePreserving.id π).prod (measurePreserving_fst (μ := σ) (ν := σ))
  have hφ2 : MeasurePreserving (Prod.map id Prod.snd) (π.prod (σ.prod σ)) (π.prod σ) :=
    (MeasurePreserving.id π).prod (measurePreserving_snd (μ := σ) (ν := σ))
  have hgi := hφ1.integrable_comp_of_integrable
    (integrable_g σ ρ b hρm hbm hρ0 hb1 hbal hb0 i f F hFm hF)
  have hgj := hφ2.integrable_comp_of_integrable
    (integrable_g σ ρ b hρm hbm hρ0 hb1 hbal hb0 j f F hFm hF)
  have hai : Measurable (aInc b F i) := hbm.mul (measurable_incr F hFm i)
  have haj : Measurable (aInc b F j) := hbm.mul (measurable_incr F hFm j)
  refine (hgi.add hgj).mono (((hρm.comp measurable_fst).mul
    ((hai.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (haj.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))).mul
        hMm).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  show ‖ρ q.1 * (aInc b F i (q.1, q.2.1) * aInc b F j (q.1, q.2.2)) * M q‖ ≤
    ‖ρ q.1 * aInc b F i (q.1, q.2.1) ^ 2 + ρ q.1 * aInc b F j (q.1, q.2.2) ^ 2‖
  set x := aInc b F i (q.1, q.2.1)
  set y := aInc b F j (q.1, q.2.2)
  have hρ := hρ0 q.1
  have h1 := hM1 q
  have h2 : |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|), abs_nonneg x, abs_nonneg y]
  have key : |ρ q.1 * (x * y) * M q| ≤ ρ q.1 * x ^ 2 + ρ q.1 * y ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ]
    calc ρ q.1 * (|x| * |y|) * |M q| ≤ ρ q.1 * (|x| * |y|) * 1 := by gcongr
      _ ≤ ρ q.1 * (x ^ 2 + y ^ 2) := by rw [mul_one]; gcongr
      _ = ρ q.1 * x ^ 2 + ρ q.1 * y ^ 2 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact key.trans (le_abs_self _)

include hb0 in
/-- `⟪L_i f, L_j f⟫ = ∫ ρ (∫ a_i)(∫ a_j)`. -/
theorem inner_Lop_Lop (i j : Fin N) (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hFm : Measurable F) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    ⟪Lop σ ρ b hρm hbm hρ0 hb1 hbal i f, Lop σ ρ b hρm hbm hρ0 hb1 hbal j f⟫_ℝ =
      ∫ X, ρ X * ((∫ z, aInc b F i (X, z) ∂σ) * ∫ z, aInc b F j (X, z) ∂σ)
        ∂(Measure.pi fun _ : Fin N => σ) :=
  inner_Pstar σ ρ hρm hρ0 _ _ _ _
    (Lop_apply_formula σ ρ b hρm hbm hρ0 hb1 hbal hb0 i f F hFm hF)
    (Lop_apply_formula σ ρ b hρm hbm hρ0 hb1 hbal hb0 j f F hFm hF)

variable (Tk : (Fin N → Ω) → Ω → Ω → ℝ)
  (hTm : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => Tk q.1 q.2.1 q.2.2)
  (hT0 : ∀ X z v, 0 ≤ Tk X z v) (hT1 : ∀ X z v, Tk X z v ≤ 1)

/-- Rectangle part of `⟪L_i f, L_j f⟫` (carries the joint factor `1 - T_X`). -/
noncomputable def rectTerm (F : (Fin N → Ω) → ℝ) (i j : Fin N) : ℝ :=
  ∫ q, ρ q.1 * (aInc b F i (q.1, q.2.1) * aInc b F j (q.1, q.2.2)) * (1 - Tk q.1 q.2.1 q.2.2)
    ∂((Measure.pi fun _ : Fin N => σ).prod (σ.prod σ))

/-- Remainder part `∫ ρ(X) ⟨F_i, T_X F_j⟩_{L²(σ)}`. -/
noncomputable def remTerm (F : (Fin N → Ω) → ℝ) (i j : Fin N) : ℝ :=
  ∫ X, ρ X * kform σ (Tk X) (fun z => aInc b F i (X, z)) (fun v => aInc b F j (X, v))
    ∂(Measure.pi fun _ : Fin N => σ)

omit [IsProbabilityMeasure σ] in
lemma remTerm_integrand_eq (F : (Fin N → Ω) → ℝ) (i j : Fin N) (X : Fin N → Ω) :
    ρ X * kform σ (Tk X) (fun z => aInc b F i (X, z)) (fun v => aInc b F j (X, v)) =
      ∫ zv, ρ X * (aInc b F i (X, zv.1) * aInc b F j (X, zv.2)) * Tk X zv.1 zv.2 ∂(σ.prod σ) := by
  rw [kform, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun zv => ?_)
  simp only; ring

include hρm hbm hρ0 hb1 hbal hb0 hTm hT0 hT1 in
/-- Splitting the cross term with the joint insertion factor. -/
theorem cross_term_split (i j : Fin N) (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hFm : Measurable F) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    ⟪Lop σ ρ b hρm hbm hρ0 hb1 hbal i f, Lop σ ρ b hρm hbm hρ0 hb1 hbal j f⟫_ℝ =
      rectTerm σ ρ b Tk F i j + remTerm σ ρ b Tk F i j := by
  set π := Measure.pi fun _ : Fin N => σ
  have hM1 : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => 1 - Tk q.1 q.2.1 q.2.2 :=
    measurable_const.sub hTm
  have h1 := integrable_triple σ ρ b hρm hbm hρ0 hb1 hbal hb0 i j f F hFm hF _ hM1
    (fun q => by rw [abs_le]; constructor <;> linarith [hT0 q.1 q.2.1 q.2.2, hT1 q.1 q.2.1 q.2.2])
  have h2 := integrable_triple σ ρ b hρm hbm hρ0 hb1 hbal hb0 i j f F hFm hF _ hTm
    (fun q => by rw [abs_le]; constructor <;> linarith [hT0 q.1 q.2.1 q.2.2, hT1 q.1 q.2.1 q.2.2])
  have hrem : remTerm σ ρ b Tk F i j = ∫ q, ρ q.1 * (aInc b F i (q.1, q.2.1) *
      aInc b F j (q.1, q.2.2)) * Tk q.1 q.2.1 q.2.2 ∂(π.prod (σ.prod σ)) := by
    rw [remTerm, integral_prod _ h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
      remTerm_integrand_eq σ ρ b Tk F i j X)
  rw [inner_Lop_Lop σ ρ b hρm hbm hρ0 hb1 hbal hb0 i j f F hFm hF, hrem, rectTerm,
    ← integral_add h1 h2]
  refine Eq.trans ?_ (integral_prod _ (h1.add h2)).symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only
  rw [← integral_prod_mul (fun z => aInc b F i (X, z)) (fun v => aInc b F j (X, v)),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun zv => ?_)
  simp only [Pi.add_apply]; ring

include hρm hbm hρ0 hb1 hbal hb0 hTm hT0 hT1 in
/-- Rectangle terms are nonnegative (`prop:periodic-bulk#mixed-increment`). -/
theorem rectTerm_nonneg (hjoint0 : ∀ i : Fin N, ∀ p, jointW ρ b Tk (exchV i 0 p) = jointW ρ b Tk p)
    (hjoint1 : ∀ j : Fin N, ∀ p, jointW ρ b Tk (exchV j 1 p) = jointW ρ b Tk p)
    (i j : Fin N) (hij : i ≠ j) (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hFm : Measurable F) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    0 ≤ rectTerm σ ρ b Tk F i j := by
  set π := Measure.pi fun _ : Fin N => σ
  have hM1 : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => 1 - Tk q.1 q.2.1 q.2.2 :=
    measurable_const.sub hTm
  have h1 := integrable_triple σ ρ b hρm hbm hρ0 hb1 hbal hb0 i j f F hFm hF _ hM1
    (fun q => by rw [abs_le]; constructor <;> linarith [hT0 q.1 q.2.1 q.2.2, hT1 q.1 q.2.1 q.2.2])
  set e : ((Fin N → Ω) × (Fin 2 → Ω)) ≃ᵐ ((Fin N → Ω) × (Ω × Ω)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e (π.prod (Measure.pi fun _ : Fin 2 => σ)) (π.prod (σ.prod σ)) :=
    (MeasurePreserving.id π).prod (measurePreserving_finTwoArrow σ)
  set h1f : (Fin N → Ω) × (Ω × Ω) → ℝ := fun q =>
    ρ q.1 * (aInc b F i (q.1, q.2.1) * aInc b F j (q.1, q.2.2)) * (1 - Tk q.1 q.2.1 q.2.2)
  have hpt : ∀ p : (Fin N → Ω) × (Fin 2 → Ω), h1f (e p) =
      jointW ρ b Tk p * ((F (exchV i 0 p).1 - F p.1) * (F (exchV j 1 p).1 - F p.1)) := by
    intro p
    have he_app : e p = (p.1, (p.2 0, p.2 1)) := rfl
    rw [he_app]
    simp only [h1f, jointW, aInc, incr, exch_fst, exchV]
    ring
  have hint : Integrable (fun p => jointW ρ b Tk p *
      ((F (exchV i 0 p).1 - F p.1) * (F (exchV j 1 p).1 - F p.1)))
      (π.prod (Measure.pi fun _ : Fin 2 => σ)) := by
    have := he.integrable_comp_of_integrable h1
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    exact hpt p
  have hw0 : ∀ p, 0 ≤ jointW ρ b Tk p := fun p =>
    mul_nonneg (mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (hb0 _))
      (by linarith [hT1 p.1 (p.2 0) (p.2 1)])
  have hmix := (mixed_increment_nonneg σ i j hij (jointW ρ b Tk) hw0 (hjoint0 i) (hjoint1 j) F
    hint).2
  have heq : rectTerm σ ρ b Tk F i j = ∫ p, jointW ρ b Tk p *
      ((F (exchV i 0 p).1 - F p.1) * (F (exchV j 1 p).1 - F p.1))
      ∂(π.prod (Measure.pi fun _ : Fin 2 => σ)) := by
    rw [rectTerm, ← he.integral_comp' (f := e) h1f]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [heq]; exact hmix

end Model

end RieszPoincare.Providers.PeriodicBulk
