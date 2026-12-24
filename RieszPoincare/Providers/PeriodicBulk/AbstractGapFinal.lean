module

/-
`app:periodicbulk#abstract-replacement-gap` (App. A, L4562–L4644; interface L2402–L2412),
end to end on `L²(P*)`:

* `abstract_replacement_L2_bound`: `‖L f‖² ≥ (z₀/2 - 2(Nε + D)) J(f)`;
* `abstract_replacement_gap`: if moreover the bracket `c` is `≥ 0` and the zero-rate proposals
  from every `ρ > 0` configuration have `σ`-mass `≤ ε'` with `2ε' < 1`, then
  `c Var_{P*} f ≤ J(f)` for every `f ∈ L²(P*)` (`eq:periodic-bulk-replacement` with `c = z₀/4`).
-/
public import RieszPoincare.Providers.PeriodicBulk.AbstractGapMain

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

section Model

variable (σ : Measure Ω) [IsProbabilityMeasure σ] (ρ : (Fin N → Ω) → ℝ)
  (b : (Fin N → Ω) × Ω → ℝ)
  (hρm : Measurable ρ) (hbm : Measurable b) (hρ0 : ∀ X, 0 ≤ ρ X) (hb1 : ∀ p, b p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p)
  (hb0 : ∀ p, 0 ≤ b p)
  (Tk : (Fin N → Ω) → Ω → Ω → ℝ)
  (hTm : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => Tk q.1 q.2.1 q.2.2)
  (hT0 : ∀ X z v, 0 ≤ Tk X z v) (hT1 : ∀ X z v, Tk X z v ≤ 1)
  (ε D : ℝ) (hε : 0 ≤ ε)
  (hlow : ∀ X, ∀ G : Ω → ℝ, Measurable G → Integrable (fun z => G z ^ 2) σ →
    -ε * ∫ z, G z ^ 2 ∂σ ≤ kform σ (Tk X) G G)
  (hup : ∀ X, ∀ G : Ω → ℝ, Measurable G → Integrable (fun z => G z ^ 2) σ →
    kform σ (Tk X) G G ≤ D * ∫ z, G z ^ 2 ∂σ)

include hρm hbm hρ0 hb1 hbal hb0 hTm hT0 hT1 hε hlow hup in
/-- Summed remainder bound (L4562–L4578). -/
theorem remTerm_cross_sum (f : Lp ℝ 2 (Pstar σ ρ)) (F : (Fin N → Ω) → ℝ)
    (hFm : Measurable F) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    -((N * ε + D) * ∑ i, ∫ p, ρ p.1 * aInc b F i p ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod σ)) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, remTerm σ ρ b Tk F i j := by
  set π := Measure.pi fun _ : Fin N => σ
  set c := (N : ℝ) * ε + D
  have hg : ∀ i, Integrable (fun p => ρ p.1 * aInc b F i p ^ 2) (π.prod σ) := fun i =>
    integrable_g σ ρ b hρm hbm hρ0 hb1 hbal hb0 i f F hFm hF
  have hR : ∀ i j, Integrable (fun X => ρ X * kform σ (Tk X) (fun z => aInc b F i (X, z))
      (fun v => aInc b F j (X, v))) π := by
    intro i j
    have h2 := integrable_triple σ ρ b hρm hbm hρ0 hb1 hbal hb0 i j f F hFm hF _ hTm
      (fun q => by rw [abs_le]; constructor <;> linarith [hT0 q.1 q.2.1 q.2.2, hT1 q.1 q.2.1 q.2.2])
    refine h2.integral_prod_left.congr (Filter.Eventually.of_forall fun X => ?_)
    exact (remTerm_integrand_eq σ ρ b Tk F i j X).symm
  have hlhs : ∑ i, ∑ j ∈ Finset.univ.erase i, remTerm σ ρ b Tk F i j =
      ∫ X, ∑ i, ∑ j ∈ Finset.univ.erase i, ρ X * kform σ (Tk X) (fun z => aInc b F i (X, z))
        (fun v => aInc b F j (X, v)) ∂π := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hR i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hR i j]
    rfl
  have hrhs : -(c * ∑ i, ∫ p, ρ p.1 * aInc b F i p ^ 2 ∂(π.prod σ)) =
      ∫ X, -c * ∑ i, ∫ z, ρ X * aInc b F i (X, z) ^ 2 ∂σ ∂π := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hg i).integral_prod_left]
    simp_rw [integral_prod _ (hg _)]
    ring
  rw [hlhs, hrhs]
  refine integral_mono_ae ?_ (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hR i j) ?_
  · exact (integrable_finsetSum _ fun i _ => (hg i).integral_prod_left).const_mul _
  have hae : ∀ᵐ X ∂π, ∀ i, Integrable (fun z => ρ X * aInc b F i (X, z) ^ 2) σ :=
    ae_all_iff.2 fun i => (hg i).prod_right_ae
  filter_upwards [hae] with X hX
  by_cases hρX : ρ X = 0
  · simp [hρX]
  have hpos : 0 < ρ X := lt_of_le_of_ne (hρ0 X) (Ne.symm hρX)
  have hFi : ∀ i, Integrable (fun z => aInc b F i (X, z) ^ 2) σ := by
    intro i
    have := (hX i).const_mul (ρ X)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    field_simp
  have hFim : ∀ i, Measurable fun z => aInc b F i (X, z) := fun i =>
    (hbm.mul (measurable_incr F hFm i)).comp measurable_prodMk_left
  have hK : Measurable fun q : Ω × Ω => Tk X q.1 q.2 :=
    hTm.comp (measurable_const.prodMk measurable_id)
  have hK1 : ∀ z v, |Tk X z v| ≤ 1 := fun z v => by
    rw [abs_le]; constructor <;> linarith [hT0 X z v, hT1 X z v]
  have key := kernel_cross_sum σ (Tk X) hK hK1 ε D hε (hlow X) (hup X)
    (fun i z => aInc b F i (X, z)) hFim hFi
  have e1 : ∑ i, ∑ j ∈ Finset.univ.erase i, ρ X * kform σ (Tk X) (fun z => aInc b F i (X, z))
      (fun v => aInc b F j (X, v)) = ρ X * ∑ i, ∑ j ∈ Finset.univ.erase i,
        kform σ (Tk X) (fun z => aInc b F i (X, z)) (fun v => aInc b F j (X, v)) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  have e2 : -c * ∑ i, ∫ z, ρ X * aInc b F i (X, z) ^ 2 ∂σ =
      ρ X * -(c * ∑ i, ∫ z, aInc b F i (X, z) ^ 2 ∂σ) := by
    simp_rw [integral_const_mul, ← Finset.mul_sum]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key hpos.le

/-- Tgen f = -∑ L_i f in norm form. -/
lemma norm_Tgen_sq (f : Lp ℝ 2 (Pstar σ ρ)) :
    ‖Tgen σ ρ b hρm hbm hρ0 hb1 hbal f‖ ^ 2 = ∑ i, (‖Lop σ ρ b hρm hbm hρ0 hb1 hbal i f‖ ^ 2 +
      ∑ j ∈ Finset.univ.erase i, ⟪Lop σ ρ b hρm hbm hρ0 hb1 hbal i f,
        Lop σ ρ b hρm hbm hρ0 hb1 hbal j f⟫_ℝ) := by
  simp only [Tgen, neg_apply, _root_.sum_apply, norm_neg]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]

include hb0 hTm hT0 hT1 hε hlow hup in
/-- **Squared-generator lower bound** (`app:periodicbulk#abstract-replacement-gap`, first
conclusion; L4562–L4583). -/
theorem abstract_replacement_L2_bound
    (hjoint0 : ∀ i : Fin N, ∀ p, jointW ρ b Tk (exchV i 0 p) = jointW ρ b Tk p)
    (hjoint1 : ∀ j : Fin N, ∀ p, jointW ρ b Tk (exchV j 1 p) = jointW ρ b Tk p)
    (hD : 0 ≤ D) (z₀ : ℝ)
    (hdiag : ∀ f : Lp ℝ 2 (Pstar σ ρ), z₀ / 2 * ⟪f, Tgen σ ρ b hρm hbm hρ0 hb1 hbal f⟫_ℝ ≤
      ∑ i, ‖Lop σ ρ b hρm hbm hρ0 hb1 hbal i f‖ ^ 2)
    (f : Lp ℝ 2 (Pstar σ ρ)) :
    (z₀ / 2 - 2 * (N * ε + D)) * ⟪f, Tgen σ ρ b hρm hbm hρ0 hb1 hbal f⟫_ℝ ≤
      ‖Tgen σ ρ b hρm hbm hρ0 hb1 hbal f‖ ^ 2 := by
  set F := (Lp.aestronglyMeasurable f).mk
  have hFm : Measurable F := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F := (Lp.aestronglyMeasurable f).ae_eq_mk
  set π := Measure.pi fun _ : Fin N => σ
  set S := ∑ i, ∫ p, ρ p.1 * aInc b F i p ^ 2 ∂(π.prod σ)
  refine replacement_L2_bound_abstract (‖Tgen σ ρ b hρm hbm hρ0 hb1 hbal f‖ ^ 2)
    (⟪f, Tgen σ ρ b hρm hbm hρ0 hb1 hbal f⟫_ℝ) S z₀ ε D
    (fun i => ‖Lop σ ρ b hρm hbm hρ0 hb1 hbal i f‖ ^ 2)
    (fun i j => if i = j then 0 else rectTerm σ ρ b Tk F i j)
    (fun i j => remTerm σ ρ b Tk F i j) ?_ (hdiag f) ?_
    (remTerm_cross_sum σ ρ b hρm hbm hρ0 hb1 hbal hb0 Tk hTm hT0 hT1 ε D hε hlow hup f F hFm hF)
    ?_ (by positivity)
  · rw [norm_Tgen_sq, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj).symm,
      cross_term_split σ ρ b hρm hbm hρ0 hb1 hbal hb0 Tk hTm hT0 hT1 i j f F hFm hF]
  · intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_false]
      exact rectTerm_nonneg σ ρ b hρm hbm hρ0 hb1 hbal hb0 Tk hTm hT0 hT1 hjoint0 hjoint1 i j hij
        f F hFm hF
  · rw [inner_Tgen_formula σ ρ b hρm hbm hρ0 hb1 hbal hb0 f F hF, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : ∫ p, ρ p.1 * aInc b F i p ^ 2 ∂(π.prod σ) ≤
        ∫ p, ρ p.1 * b p * incr F i p ^ 2 ∂(π.prod σ) := by
      refine integral_mono (integrable_g σ ρ b hρm hbm hρ0 hb1 hbal hb0 i f F hFm hF)
        (integrable_rho_b_incr_sq σ ρ b hρm hbm hρ0 hb1 hbal hb0 i f F hF) fun p => ?_
      have hb2 : b p ^ 2 ≤ b p := by nlinarith [hb0 p, hb1 p]
      simp only [aInc]
      calc ρ p.1 * (b p * incr F i p) ^ 2 = ρ p.1 * (b p ^ 2 * incr F i p ^ 2) := by ring
        _ ≤ ρ p.1 * (b p * incr F i p ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)) (hρ0 _)
        _ = _ := by ring
    linarith

include hb0 in
/-- The null space of `-L` consists of `P*`-a.e. constants
(`prop:periodic-bulk#replacement-ergodicity` on `L²(P*)`). -/
theorem Tgen_ker_const (εm : ℝ≥0∞) (hεm : 2 * εm < 1)
    (hmass : ∀ W, 0 < ρ W → σ {z | ¬ 0 < ρ W * b (W, z)} ≤ εm)
    (k : Lp ℝ 2 (Pstar σ ρ))
    (hk : k ∈ LinearMap.ker ((Tgen σ ρ b hρm hbm hρ0 hb1 hbal : _ →L[ℝ] _) :
      Lp ℝ 2 (Pstar σ ρ) →ₗ[ℝ] Lp ℝ 2 (Pstar σ ρ))) :
    ∃ κ : ℝ, (k : _ → ℝ) =ᵐ[Pstar σ ρ] fun _ => κ := by
  set K := (Lp.aestronglyMeasurable k).mk
  have hK : (k : _ → ℝ) =ᵐ[Pstar σ ρ] K := (Lp.aestronglyMeasurable k).ae_eq_mk
  have h0 : ⟪k, Tgen σ ρ b hρm hbm hρ0 hb1 hbal k⟫_ℝ = 0 := by
    have : Tgen σ ρ b hρm hbm hρ0 hb1 hbal k = 0 := hk
    rw [this, inner_zero_right]
  rw [inner_Tgen_formula σ ρ b hρm hbm hρ0 hb1 hbal hb0 k K hK] at h0
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (1 / 2 : ℝ) * ∫ p, ρ p.1 * b p * incr K i p ^ 2
      ∂((Measure.pi fun _ : Fin N => σ).prod σ) := fun i _ =>
    mul_nonneg (by norm_num) (integral_nonneg fun p =>
      mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (sq_nonneg _))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
  have hJ : ∀ i : Fin N, ∀ᵐ p ∂((Measure.pi fun _ : Fin N => σ).prod σ),
      ρ p.1 * b p * (K (exch i p).1 - K p.1) ^ 2 = 0 := by
    intro i
    have hi := hzero i (Finset.mem_univ i)
    have hint : ∫ p, ρ p.1 * b p * incr K i p ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod σ) = 0 := by linarith
    have := (integral_eq_zero_iff_of_nonneg (fun p => mul_nonneg (mul_nonneg (hρ0 _) (hb0 _))
      (sq_nonneg _)) (integrable_rho_b_incr_sq σ ρ b hρm hbm hρ0 hb1 hbal hb0 i k K hK)).1 hint
    filter_upwards [this] with p hp
    exact hp
  obtain ⟨κ, hκ⟩ := replacement_ergodicity σ ρ b hρm hbm hbal hρ0 εm hεm hmass K hJ
  refine ⟨κ, hK.trans ?_⟩
  rw [Filter.EventuallyEq, Pstar, ae_withDensity_ofReal _ hρm]
  exact hκ

include hb0 hTm hT0 hT1 hε hlow hup in
/-- **Abstract replacement gap** (`app:periodicbulk#abstract-replacement-gap`, second
conclusion; `eq:periodic-bulk-replacement` when `c = z₀/4`): with
`c = z₀/2 - 2(Nε + D) ≥ 0`, `c Var_{P*} f ≤ J(f) = ⟪f, -L f⟫`. -/
theorem abstract_replacement_gap [IsProbabilityMeasure (Pstar σ ρ)]
    (hjoint0 : ∀ i : Fin N, ∀ p, jointW ρ b Tk (exchV i 0 p) = jointW ρ b Tk p)
    (hjoint1 : ∀ j : Fin N, ∀ p, jointW ρ b Tk (exchV j 1 p) = jointW ρ b Tk p)
    (hD : 0 ≤ D) (z₀ : ℝ)
    (hdiag : ∀ f : Lp ℝ 2 (Pstar σ ρ), z₀ / 2 * ⟪f, Tgen σ ρ b hρm hbm hρ0 hb1 hbal f⟫_ℝ ≤
      ∑ i, ‖Lop σ ρ b hρm hbm hρ0 hb1 hbal i f‖ ^ 2)
    (hc : 0 ≤ z₀ / 2 - 2 * (N * ε + D))
    (εm : ℝ≥0∞) (hεm : 2 * εm < 1)
    (hmass : ∀ W, 0 < ρ W → σ {z | ¬ 0 < ρ W * b (W, z)} ≤ εm)
    (f : Lp ℝ 2 (Pstar σ ρ)) :
    (z₀ / 2 - 2 * (N * ε + D)) * Var[(f : (Fin N → Ω) → ℝ); Pstar σ ρ] ≤
      ⟪f, Tgen σ ρ b hρm hbm hρ0 hb1 hbal f⟫_ℝ :=
  replacement_variance_gap (Pstar σ ρ) (Tgen σ ρ b hρm hbm hρ0 hb1 hbal)
    (Tgen_isSymmetric σ ρ b hρm hbm hρ0 hb1 hbal)
    (inner_Tgen_nonneg σ ρ b hρm hbm hρ0 hb1 hbal hb0) _ hc
    (abstract_replacement_L2_bound σ ρ b hρm hbm hρ0 hb1 hbal hb0 Tk hTm hT0 hT1 ε D hε hlow hup
      hjoint0 hjoint1 hD z₀ hdiag)
    (Tgen_ker_const σ ρ b hρm hbm hρ0 hb1 hbal hb0 εm hεm hmass) f

end Model

end RieszPoincare.Providers.PeriodicBulk
