module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Interfaces
public import RieszPoincare.Providers.SmoothCase.MiddleCore.Weights

@[expose] public section

set_option autoImplicit false

/-!
# Assembly of the core of `eq:middle` (source L1249–L1262 and the reduction to `w_Q`)

* `integral_psiQ_le` — `∫ψ_Q ≤ 4^d r^d` (support of `ψ_Q`, `eq:middle#cube-population-bounds`).
* `cube_combination` — for one cube: `eq:first` for `V` (audited `torus_ibp_first`) plus
  `λ` times the full-family second-order inequality, against the middlepoint integrand.
* `iob_of_parts : FrequencyLimitStmt → MiddlepointStmt → IntegratedOccupationBoundStmt`
  (`eq:middle#integrated-occupation-bound`, L1249–L1262; `div V = ψ_Q - ∫ψ_Q` produces `n_Q`).
* `middleIntegrated_of_parts : EqVStmt → FrequencyLimitStmt → MiddlepointStmt →
  TestDerivativeCostsStmt → Middle.MiddleIntegratedStmt`: choice of `t`, `ξ = 2+s-t`, `m`,
  the fields `V_Q` of `eq:V`, the integrated bound, the test-derivative costs, and `w_Q ≤ e w̃_Q`.
-/

open MeasureTheory Finset Real Filter
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

/-! ### Mass of `ψ_Q` -/

theorem integral_psiQ_le (j : ℕ) (κ : Fin d → ℤ) :
    ∫ y, psiQ d j κ y ≤ 4 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ d := by
  set c := cellCenter d j κ
  set ρ : ℝ := 2 / 2 ^ j with hρ
  have hρ0 : 0 < ρ := by positivity
  set S : Set (UnitAddTorus (Fin d)) := Set.univ.pi fun k => Metric.closedBall (c k) ρ
  have hSm : MeasurableSet S :=
    MeasurableSet.univ_pi fun k => Metric.isClosed_closedBall.measurableSet
  have hle : ∀ y, psiQ d j κ y ≤ S.indicator 1 y := by
    intro y
    by_cases h : psiQ d j κ y = 0
    · rw [h]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
    · have hn := norm_sub_lt_of_psiQ_ne_zero h
      have hy : y ∈ S := by
        intro k _
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_pi_norm (y - c) k).trans hn.le
      rw [Set.indicator_of_mem hy]
      exact psiQ_le_one j κ y
  have hi1 : Integrable (psiQ d j κ) :=
    Integrable.of_bound (continuous_psiQ j κ).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (psiQ_nonneg j κ y)]; exact psiQ_le_one j κ y)
  have hi2 : Integrable (S.indicator (1 : UnitAddTorus (Fin d) → ℝ)) :=
    (integrable_const (1 : ℝ)).indicator hSm
  have hvol : (volume : Measure (UnitAddTorus (Fin d))).real S ≤ (2 * ρ) ^ d := by
    rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
    have hk : ∀ k : Fin d,
        ((volume : Measure UnitAddCircle) (Metric.closedBall (c k) ρ)).toReal ≤ 2 * ρ := by
      intro k
      rw [AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
      exact min_le_right _ _
    calc ∏ k, ((volume : Measure UnitAddCircle) (Metric.closedBall (c k) ρ)).toReal
        ≤ ∏ _k : Fin d, 2 * ρ :=
          Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun k _ => hk k
      _ = (2 * ρ) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∫ y, psiQ d j κ y ≤ ∫ y, S.indicator 1 y := integral_mono hi1 hi2 hle
    _ = (volume : Measure (UnitAddTorus (Fin d))).real S := integral_indicator_one hSm
    _ ≤ (2 * ρ) ^ d := hvol
    _ = 4 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ d := by
        rw [← mul_pow, hρ]; congr 1; field_simp; norm_num

lemma integral_psiQ_nonneg (j : ℕ) (κ : Fin d → ℤ) : 0 ≤ ∫ y, psiQ d j κ y :=
  integral_nonneg fun y => psiQ_nonneg j κ y

/-- `div_{X_N} D_V = n_Q - N ∫ψ_Q` for a field with `div V = ψ_Q - ∫ψ_Q`. -/
lemma commonDiv_eq {N j : ℕ} {κ : Fin d → ℤ} {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x, torusDiv V x = psiQ d j κ x - ∫ y, psiQ d j κ y) (X : Configuration d N) :
    commonDiv V X = nQ d j κ X - (N : ℝ) * ∫ y, psiQ d j κ y := by
  unfold commonDiv nQ
  simp only [hV, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### The potential -/

lemma upot_eq (d : ℕ) (s a : ℝ) (N : ℕ) (β : ℝ) (b : UnitAddTorus (Fin d) → ℝ) :
    (fun X : Configuration d N =>
      -∑ i, Real.log ((fun x => Real.exp (b x)) (X i)) +
        β * PairEnergy (RieszKernel d s a 0) X) = Upot d s a N β b := by
  funext X
  simp only [Real.log_exp, Upot]

lemma contDiff_b_of_smoothRef {s L κ α : ℝ} {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ}
    (h : SmoothRef d s L κ α b b₁ b₂ b₃ c₀) : ContDiff ℝ ∞ (fun z => b (torusProj d z)) := by
  obtain ⟨-, hsum, h1, h2, h3, -⟩ := h
  have e : (fun z => b (torusProj d z)) =
      fun z => (b₁ ∘ torusProj d) z + (b₂ ∘ torusProj d) z + (b₃ ∘ torusProj d) z + c₀ :=
    funext fun z => hsum _
  rw [e]
  exact ((h1.add h2).add h3).add contDiff_const

/-! ### One cube -/

/-- **Per-cube combination** (L1249–L1257): with `A₁ = h²(div D_V - D_V U)` (`eq:first`:
`∫A₁ = -2∫h D_V h`), `A₂ = h²(∑_v D_v div D_v - ∑_v D_v² U)` and the middlepoint integrand
`A₃ = h²(-D_V U - λ ∑_v D_v² U + λ ∑_v D_v div D_v) = A₁ - h² div D_V + λ A₂`,
`∫ h² div D_V ≤ 2 ∫|h D_V h| + λ ∫ ∑_v|D_v h|² - ∫ A₃`. -/
theorem cube_combination (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hβ : 0 ≤ β) {N : ℕ} {b : UnitAddTorus (Fin d) → ℝ}
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ContDiff ℝ ∞ (fun z => V (torusProj d z)))
    {ι : Type*} {v : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : Configuration d N → ℝ} (hh : h ∈ SmoothCore d N) (lam : ℝ) (hlam : 0 ≤ lam)
    (hI2 : Integrable (fun X => h X ^ 2 *
      (famDivDer (N := N) v X - famSecond v (Upot d s a N β b) X)) (smoothLaw d s a N β b))
    (hineq : ∫ X, h X ^ 2 * (famDivDer (N := N) v X - famSecond v (Upot d s a N β b) X)
      ∂(smoothLaw d s a N β b) ≤ ∫ X, famSq v h X ∂(smoothLaw d s a N β b)) :
    Integrable (fun X => h X ^ 2 * commonDiv V X) (smoothLaw d s a N β b) ∧
    ∫ X, h X ^ 2 * commonDiv V X ∂(smoothLaw d s a N β b) ≤
      2 * ∫ X, |h X * commonDeriv V h X| ∂(smoothLaw d s a N β b) +
        lam * ∫ X, famSq v h X ∂(smoothLaw d s a N β b) -
        ∫ X, h X ^ 2 * (-commonDeriv V (Upot d s a N β b) X -
          lam * famSecond v (Upot d s a N β b) X + lam * famDivDer (N := N) v X)
          ∂(smoothLaw d s a N β b) := by
  set P := smoothLaw d s a N β b
  set U := Upot d s a N β b
  have hq : ContDiff ℝ ∞ (fun z => (fun x => Real.exp (b x)) (TorusLift d z)) :=
    Real.contDiff_exp.comp hb
  have hq1 : ContDiff ℝ 1 (fun z => (fun x => Real.exp (b x)) (TorusLift d z)) :=
    hq.of_le (by exact_mod_cast le_top)
  have hV1 : ContDiff ℝ 1 (fun z => V (torusProj d z)) := hV.of_le (by exact_mod_cast le_top)
  have hh1 : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)) :=
    (show ContDiff ℝ ∞ (fun y => h (ConfigurationLift d N y)) from hh).of_le
      (by exact_mod_cast le_top)
  have hsq : ContDiff ℝ 1 (fun y => (fun X => h X ^ 2) (ConfigurationLift d N y)) := hh1.pow 2
  obtain ⟨-, i2, i3, -⟩ := torus_ibp_first (N := N) hd hs hsd ha hβ (fun x => Real.exp (b x))
    hq1 (fun x => Real.exp_pos _) (fun X => h X ^ 2) hsq (commonField V)
    (contDiff_commonField_lift hV1)
  have hdivEq := commonField_eq (N := N) V (hV1.differentiable one_ne_zero)
  have hUeq := upot_eq d s a N β b
  have i2' : Integrable (fun X => h X ^ 2 * commonDiv V X) P := by
    refine i2.congr (Eventually.of_forall fun X => ?_)
    simp only
    rw [← hdivEq]
  have i3' : Integrable (fun X => h X ^ 2 * commonDeriv V U X) P := by
    refine i3.congr (Eventually.of_forall fun X => ?_)
    simp only [commonDeriv]
    rw [hUeq]
  have hfirst := common_first (N := N) hd hs hsd ha hβ (fun x => Real.exp (b x)) hq1
    (fun x => Real.exp_pos _) V hV1 h hh1
  simp only at hfirst
  rw [hUeq] at hfirst
  have iA1 : Integrable (fun X => h X ^ 2 * (commonDiv V X - commonDeriv V U X)) P := by
    refine (i2'.sub i3').congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply]; ring
  refine ⟨i2', ?_⟩
  have hsplit : ∫ X, h X ^ 2 * (-commonDeriv V U X - lam * famSecond v U X +
        lam * famDivDer (N := N) v X) ∂P =
      ∫ X, h X ^ 2 * (commonDiv V X - commonDeriv V U X) ∂P -
        ∫ X, h X ^ 2 * commonDiv V X ∂P +
        lam * ∫ X, h X ^ 2 * (famDivDer (N := N) v X - famSecond v U X) ∂P := by
    have iL : Integrable (fun X => h X ^ 2 * (commonDiv V X - commonDeriv V U X) -
        h X ^ 2 * commonDiv V X) P := iA1.sub i2'
    have iR : Integrable (fun X => lam * (h X ^ 2 *
        (famDivDer (N := N) v X - famSecond v U X))) P := hI2.const_mul lam
    have e1 := integral_add iL iR
    have e2 := integral_sub iA1 i2'
    have e3 := integral_const_mul (μ := P) lam
      (fun X => h X ^ 2 * (famDivDer (N := N) v X - famSecond v U X))
    have e0 : ∫ X, h X ^ 2 * (-commonDeriv V U X - lam * famSecond v U X +
          lam * famDivDer (N := N) v X) ∂P =
        ∫ X, ((h X ^ 2 * (commonDiv V X - commonDeriv V U X) - h X ^ 2 * commonDiv V X) +
            lam * (h X ^ 2 * (famDivDer (N := N) v X - famSecond v U X))) ∂P :=
      integral_congr_ae (Eventually.of_forall fun X => by ring)
    rw [e0, e1, e2, e3]
  have hA1 : ∫ X, h X ^ 2 * (commonDiv V X - commonDeriv V U X) ∂P ≤
      2 * ∫ X, |h X * commonDeriv V h X| ∂P := by
    rw [hfirst]
    have := abs_integral_le_integral_abs (f := fun X => h X * commonDeriv V h X) (μ := P)
    have := neg_abs_le (∫ X, h X * commonDeriv V h X ∂P)
    linarith
  have hlam2 := mul_le_mul_of_nonneg_left hineq hlam
  rw [hsplit]
  linarith

/-! ### The integrated occupation bound -/

lemma xi_pos_of_admT {d : ℕ} {s α t : ℝ} (hs : (d : ℝ) - 2 < s) (ht : AdmT d s α t) :
    0 < 2 + s - t := by
  obtain ⟨-, h2, -⟩ := ht; linarith

lemma xi_lt_two_of_admT {d : ℕ} {s α t : ℝ} (hsd : s < (d : ℝ)) (ht : AdmT d s α t) :
    2 + s - t < 2 := by
  obtain ⟨h1, -, -⟩ := ht; linarith

lemma one_le_locRad (mexp j : ℕ) : 1 ≤ locRad mexp j := by
  unfold locRad
  have h1 : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ mexp :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  nlinarith

lemma errMain_nonneg {d : ℕ} {s B ξ : ℝ} (hB : 0 ≤ B) (mexp N j : ℕ) :
    0 ≤ errMain d s B ξ mexp N j := by
  unfold errMain
  have := mr_nonneg N ((d + s) / 2) j
  positivity

/-- **`eq:middle#integrated-occupation-bound`** (L1249–L1262) from the full-family second-order
inequality and `eq:middlepoint`. -/
theorem iob_of_parts (hF : FrequencyLimitStmt) (hM : MiddlepointStmt) :
    IntegratedOccupationBoundStmt := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV
  obtain ⟨a₀, ha₀, r₀, hr₀, Cm, hCm, hmid⟩ :=
    hM d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV
  refine ⟨r₀, hr₀, 4 ^ d + Cm + 2 + a₀, by positivity, ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f j hR V hV
  have hmidR := hmid N β b b₁ b₂ b₃ c₀ f j hR V hV
  obtain ⟨hN, hβ, hβB, href, hf, hnorm, hj, hrN, hrr₀⟩ := hR
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hB : 0 ≤ B := hβ.trans hβB
  have hξ0 := xi_pos_of_admT hs ht
  have hξ2 := xi_lt_two_of_admT hsd ht
  have hb := contDiff_b_of_smoothRef href
  haveI := smoothLaw_isProbability hd hs hsd ha hβ (b := b) (N := N) href.1
  set u : ℝ := (d + s) / 2
  set P := smoothLaw d s a N β b
  set U := Upot d s a N β b
  set ξ := 2 + s - t
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set lam := a₀ * r ^ (2 - ξ) with hlamdef
  have hlam : 0 ≤ lam := by positivity
  set vf : (Fin d → ℤ) → LocIdx d (locRad mexp j) → UnitAddTorus (Fin d) →
      EuclideanSpace ℝ (Fin d) := fun κ' => locField d j (cellCenter d j κ') ξ (locRad mexp j)
  -- per-cube quantities
  set Dk : (Fin d → ℤ) → ℝ := fun κ' => ∫ X, |hQ d u j κ' f X * commonDeriv (V κ') (hQ d u j κ' f) X| ∂P
  set Fk : (Fin d → ℤ) → ℝ := fun κ' => ∫ X, famSq (vf κ') (hQ d u j κ' f) X ∂P
  set Mk : (Fin d → ℤ) → ℝ := fun κ' => ∫ X, hQ d u j κ' f X ^ 2 *
      (-commonDeriv (V κ') U X - a₀ * r ^ (2 - ξ) * famSecond (vf κ') U X +
        a₀ * r ^ (2 - ξ) * famDivDer (N := N) (vf κ') X) ∂P
  set Hk : (Fin d → ℤ) → ℝ := fun κ' => ∫ X, hQ d u j κ' f X ^ 2 ∂P
  have hFk0 : ∀ κ', 0 ≤ Fk κ' := fun κ' =>
    integral_nonneg fun X => tsum_nonneg fun i => sq_nonneg _
  have hDk0 : ∀ κ', 0 ≤ Dk κ' := fun κ' => integral_nonneg fun X => abs_nonneg _
  have hHk0 : ∀ κ', 0 ≤ Hk κ' := fun κ' => integral_nonneg fun X => sq_nonneg _
  -- per-cube bound
  have hcube : ∀ κ' ∈ cellBox d j,
      ∫ X, f X ^ 2 * (wS d u j X κ' * nQ d j κ' X) ∂P ≤
        2 * Dk κ' + lam * Fk κ' - Mk κ' + (N : ℝ) * (4 ^ d * r ^ d) * Hk κ' := by
    intro κ' _
    obtain ⟨hVs, hVdiv, -, -⟩ := hV κ'
    have hhQ := hQ_mem_smoothCore u j κ' hf
    obtain ⟨hI2, hineq⟩ := hF d hd s a hs hsd ha ξ hξ0 hξ2 N β hβ b hb j (cellCenter d j κ')
      (locRad mexp j) (one_le_locRad mexp j) (hQ d u j κ' f) hhQ
    obtain ⟨hint, hcomb⟩ := cube_combination (N := N) hd hs0 hsd ha hβ hb hVs hhQ lam hlam
      hI2 hineq
    have hHint : Integrable (fun X => hQ d u j κ' f X ^ 2) P := integrable_sq_of_smoothCore hhQ P
    set m := ∫ y, psiQ d j κ' y
    have hm0 : 0 ≤ m := integral_psiQ_nonneg j κ'
    have hm4 : m ≤ 4 ^ d * r ^ d := integral_psiQ_le j κ'
    have hsplit : ∫ X, f X ^ 2 * (wS d u j X κ' * nQ d j κ' X) ∂P =
        ∫ X, hQ d u j κ' f X ^ 2 * commonDiv (V κ') X ∂P + (N : ℝ) * m * Hk κ' := by
      rw [← integral_const_mul, ← integral_add hint (hHint.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      simp only [Pi.add_apply]
      rw [commonDiv_eq hVdiv X, hQ_sq]
      ring
    rw [hsplit]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : (N : ℝ) * m * Hk κ' ≤ (N : ℝ) * (4 ^ d * r ^ d) * Hk κ' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm4 hN0) (hHk0 κ')
    have hc' : ∫ X, hQ d u j κ' f X ^ 2 * commonDiv (V κ') X ∂P ≤
        2 * Dk κ' + lam * Fk κ' - Mk κ' := hcomb
    linarith
  -- `∑_Q ∫ h_Q² ≤ 1`
  have hHsum : ∑ κ' ∈ cellBox d j, Hk κ' ≤ 1 := by
    have hint : ∀ κ' ∈ cellBox d j, Integrable (fun X => hQ d u j κ' f X ^ 2) P :=
      fun κ' _ => integrable_sq_of_smoothCore (hQ_mem_smoothCore u j κ' hf) P
    rw [← hnorm, ← integral_finsetSum _ hint]
    refine integral_mono (integrable_finsetSum _ hint) (integrable_sq_of_smoothCore hf P)
      fun X => ?_
    simp only [hQ_sq]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (sum_wS_le_one u j X)
  -- summation
  have hsum := Finset.sum_le_sum hcube
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hE := errMain_nonneg (d := d) (s := s) (ξ := ξ) hB mexp N j
  set Tm : ℝ := r ^ 2 * √(mr N u j * energy f P) + r * (1 + (j : ℝ)) ^ 3
  have hTm : 0 ≤ Tm := by positivity
  set C := 4 ^ d + Cm + 2 + a₀
  have hmidR' : -(Cm * errMain d s B ξ mexp N j + Cm * Tm) ≤ ∑ κ' ∈ cellBox d j, Mk κ' := hmidR
  have hNr : (N : ℝ) * (4 ^ d * r ^ d) * ∑ κ' ∈ cellBox d j, Hk κ' ≤
      C * ((N : ℝ) * r ^ (d : ℝ)) := by
    rw [Real.rpow_natCast]
    have h1 : (N : ℝ) * (4 ^ d * r ^ d) * ∑ κ' ∈ cellBox d j, Hk κ' ≤
        (N : ℝ) * (4 ^ d * r ^ d) * 1 :=
      mul_le_mul_of_nonneg_left hHsum (by positivity)
    have h2 : (4 : ℝ) ^ d ≤ C := by
      have : 0 ≤ Cm + 2 + a₀ := by positivity
      simp only [C]; linarith
    have h3 : 0 ≤ (N : ℝ) * r ^ d := by positivity
    nlinarith
  have hDF : 2 * ∑ κ' ∈ cellBox d j, Dk κ' + lam * ∑ κ' ∈ cellBox d j, Fk κ' ≤
      C * ∑ κ' ∈ cellBox d j, (Dk κ' + r ^ (2 - ξ) * Fk κ') := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun κ' _ => ?_
    have hD := hDk0 κ'
    have hFr : 0 ≤ r ^ (2 - ξ) * Fk κ' := mul_nonneg (by positivity) (hFk0 κ')
    have h2C : 2 ≤ C := by
      have : 0 ≤ (4 : ℝ) ^ d + Cm + a₀ := by positivity
      simp only [C]; linarith
    have haC : a₀ ≤ C := by
      have : 0 ≤ (4 : ℝ) ^ d + Cm + 2 := by positivity
      simp only [C]; linarith
    have e : lam * Fk κ' = a₀ * (r ^ (2 - ξ) * Fk κ') := by rw [hlamdef]; ring
    rw [e, mul_add]
    nlinarith
  have hCm : Cm ≤ C := by
    have : 0 ≤ (4 : ℝ) ^ d + 2 + a₀ := by positivity
    simp only [C]; linarith
  have hfin1 : Cm * errMain d s B ξ mexp N j ≤ C * errMain d s B ξ mexp N j :=
    mul_le_mul_of_nonneg_right hCm hE
  have hfin2 : Cm * Tm ≤ C * Tm := mul_le_mul_of_nonneg_right hCm hTm
  calc ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wS d u j X κ' * nQ d j κ' X) ∂P
      ≤ 2 * ∑ κ' ∈ cellBox d j, Dk κ' + lam * ∑ κ' ∈ cellBox d j, Fk κ' -
          ∑ κ' ∈ cellBox d j, Mk κ' +
          (N : ℝ) * (4 ^ d * r ^ d) * ∑ κ' ∈ cellBox d j, Hk κ' := hsum
    _ ≤ C * ((N : ℝ) * r ^ (d : ℝ) + errMain d s B ξ mexp N j) + C * Tm +
          C * ∑ κ' ∈ cellBox d j, (Dk κ' + r ^ (2 - ξ) * Fk κ') := by
        rw [mul_add C]
        linarith

/-! ### Final assembly -/

lemma exists_admT (d : ℕ) {s : ℝ} (α : ℝ) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) :
    ∃ t, AdmT d s α t := by
  by_cases h : s + 1 - α < (d : ℝ)
  · refine ⟨(max (((d : ℝ) + s) / 2) (s + 1 - α) + d) / 2, ?_, ?_, fun _ => ?_⟩
    · have := le_max_left (((d : ℝ) + s) / 2) (s + 1 - α); linarith
    · have := max_lt (show ((d : ℝ) + s) / 2 < d by linarith) h; linarith
    · have := le_max_right (((d : ℝ) + s) / 2) (s + 1 - α)
      have := max_lt (show ((d : ℝ) + s) / 2 < d by linarith) h; linarith
  · exact ⟨(((d : ℝ) + s) / 2 + d) / 2, by linarith, by linarith, fun h' => absurd h' h⟩

lemma exists_mexp {ξ : ℝ} (hξ : 0 < ξ) : ∃ mexp : ℕ, 2 < (mexp : ℝ) * ξ := by
  refine ⟨⌈2 / ξ⌉₊ + 1, ?_⟩
  have h1 : 2 / ξ ≤ (⌈2 / ξ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : 2 / ξ < ((⌈2 / ξ⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  rwa [div_lt_iff₀ hξ] at h2

/-- **The core of `eq:middle` from its nodes**: `eq:V`, the frequency limit, `eq:middlepoint`
and the test-derivative costs imply `Middle.MiddleIntegratedStmt` (hence, by
`Middle.middle_of_integrated`, `eq:middle`). -/
theorem middleIntegrated_of_parts (hV : EqVStmt) (hF : FrequencyLimitStmt)
    (hM : MiddlepointStmt) (hT : TestDerivativeCostsStmt) : MiddleIntegratedStmt := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu
  obtain ⟨t, ht⟩ := exists_admT d α hs hsd
  have hξ0 := xi_pos_of_admT hs ht
  obtain ⟨mexp, hm⟩ := exists_mexp hξ0
  obtain ⟨CV, hCV, hVex⟩ := hV d hd
  obtain ⟨r₁, hr₁, C₁, hC₁, hiob⟩ :=
    iob_of_parts hF hM d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV
  obtain ⟨r₂, hr₂, C₂, hC₂, htdc⟩ :=
    hT d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV
  refine ⟨2 + s - t, hξ0, mexp, hm, min r₁ r₂, lt_min hr₁ hr₂,
    Real.exp 1 * C₁ * (1 + C₂), by positivity, ?_⟩
  intro N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hnorm j hj hrN hrr₀
  choose V hVp using hVex j
  have hR1 : InRange d s a B L κ α η r₁ N β b b₁ b₂ b₃ c₀ f j :=
    ⟨hN, hβ, hβB, href, hf, hnorm, hj, hrN, hrr₀.trans (min_le_left _ _)⟩
  have hR2 : InRange d s a B L κ α η r₂ N β b b₁ b₂ b₃ c₀ f j :=
    ⟨hN, hβ, hβB, href, hf, hnorm, hj, hrN, hrr₀.trans (min_le_right _ _)⟩
  have h1 := hiob N β b b₁ b₂ b₃ c₀ f j hR1 V hVp
  have h2 := htdc N β b b₁ b₂ b₃ c₀ f j hR2 V hVp
  have hB : 0 ≤ B := hβ.trans hβB
  haveI := smoothLaw_isProbability hd hs hsd ha hβ (b := b) (N := N) href.1
  set u : ℝ := (d + s) / 2
  set P := smoothLaw d s a N β b
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hr0 : 0 < r := by positivity
  -- reduction `w_Q ≤ e w̃_Q`
  obtain ⟨hfm, Cf, hCf⟩ := Mollify.smoothCore_bounded hf
  have hred : ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wQ d u j X κ' * nQ d j κ' X) ∂P ≤
      Real.exp 1 * ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wS d u j X κ' * nQ d j κ' X) ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun κ' hκ' => ?_
    rw [← integral_const_mul]
    have hbd : ∀ X, |f X ^ 2| ≤ Cf ^ 2 := fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
    have hn : ∀ X, 0 ≤ nQ d j κ' X ∧ nQ d j κ' X ≤ N := fun X =>
      ⟨nQ_nonneg j κ' X, nQ_le_card j κ' X⟩
    have i1 : Integrable (fun X => f X ^ 2 * (wQ d u j X κ' * nQ d j κ' X)) P := by
      refine Integrable.of_bound ((hfm.pow_const 2).mul
        ((continuous_wQ u j κ').mul (continuous_nQ j κ')).measurable).aestronglyMeasurable
        (Cf ^ 2 * N) (ae_of_all _ fun X => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hw := wQ_le_one u j X hκ'
      have hw0 := wQ_nonneg u j X κ'
      have hwn : |wQ d u j X κ' * nQ d j κ' X| ≤ N := by
        rw [abs_of_nonneg (mul_nonneg hw0 (hn X).1)]
        calc wQ d u j X κ' * nQ d j κ' X ≤ 1 * N :=
              mul_le_mul hw (hn X).2 (hn X).1 zero_le_one
          _ = N := one_mul _
      exact mul_le_mul (hbd X) hwn (abs_nonneg _) (by positivity)
    have i2 : Integrable (fun X => Real.exp 1 * (f X ^ 2 * (wS d u j X κ' * nQ d j κ' X))) P := by
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound ((hfm.pow_const 2).mul
        ((continuous_wS u j κ').mul (continuous_nQ j κ')).measurable).aestronglyMeasurable
        (Cf ^ 2 * N) (ae_of_all _ fun X => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hw := wS_le_one u j X hκ'
      have hw0 := (wS_pos u j X κ').le
      have hwn : |wS d u j X κ' * nQ d j κ' X| ≤ N := by
        rw [abs_of_nonneg (mul_nonneg hw0 (hn X).1)]
        calc wS d u j X κ' * nQ d j κ' X ≤ 1 * N :=
              mul_le_mul hw (hn X).2 (hn X).1 zero_le_one
          _ = N := one_mul _
      exact mul_le_mul (hbd X) hwn (abs_nonneg _) (by positivity)
    refine integral_mono i1 i2 fun X => ?_
    have hwle := wQ_le_wS u j X κ'
    have h0 : 0 ≤ f X ^ 2 * nQ d j κ' X := mul_nonneg (sq_nonneg _) (nQ_nonneg j κ' X)
    calc f X ^ 2 * (wQ d u j X κ' * nQ d j κ' X) = wQ d u j X κ' * (f X ^ 2 * nQ d j κ' X) := by
          ring
      _ ≤ (Real.exp 1 * wS d u j X κ') * (f X ^ 2 * nQ d j κ' X) :=
          mul_le_mul_of_nonneg_right hwle h0
      _ = _ := by ring
  -- nonnegativity of the error atoms
  have hE : 0 ≤ energy f P := integral_nonneg fun X => by positivity
  have hm0 := mr_nonneg N u j
  set A := (N : ℝ) * r ^ (d : ℝ) + errMain d s B (2 + s - t) mexp N j
  set Bt := r ^ 2 * √(mr N u j * energy f P) + r * (1 + (j : ℝ)) ^ 3
  set Xt := r * √(mr N u j * energy f P) + (1 + (j : ℝ)) ^ 3
  set Yt := r ^ 2 * mr N u j * energy f P + (1 + (j : ℝ)) ^ 6
  set S := ∑ κ' ∈ cellBox d j,
    ((∫ X, |hQ d u j κ' f X * commonDeriv (V κ') (hQ d u j κ' f) X| ∂P) +
      r ^ (2 - (2 + s - t)) *
        ∫ X, famSq (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j))
          (hQ d u j κ' f) X ∂P)
  have hA : 0 ≤ A := add_nonneg (by positivity) (errMain_nonneg hB mexp N j)
  have hBt : 0 ≤ Bt := by positivity
  have hXt : 0 ≤ Xt := by positivity
  have hYt : 0 ≤ Yt := by positivity
  have h1' : ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wS d u j X κ' * nQ d j κ' X) ∂P ≤
      C₁ * A + C₁ * Bt + C₁ * S := h1
  have h2' : S ≤ C₂ * Xt + C₂ * Yt := h2
  have hC1S : C₁ * S ≤ C₁ * (C₂ * Xt + C₂ * Yt) := mul_le_mul_of_nonneg_left h2' hC₁
  have he := Real.exp_pos 1
  have key : ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wQ d u j X κ' * nQ d j κ' X) ∂P ≤
      Real.exp 1 * C₁ * (1 + C₂) * A + Real.exp 1 * C₁ * (1 + C₂) * Bt +
        Real.exp 1 * C₁ * (1 + C₂) * Xt + Real.exp 1 * C₁ * (1 + C₂) * Yt := by
    have hC12 : 0 ≤ C₁ * C₂ := mul_nonneg hC₁ hC₂
    have e1 : 0 ≤ Real.exp 1 * C₁ * C₂ * A := by positivity
    have e2 : 0 ≤ Real.exp 1 * C₁ * C₂ * Bt := by positivity
    have e3 : 0 ≤ Real.exp 1 * C₁ * Xt := by positivity
    have e4 : 0 ≤ Real.exp 1 * C₁ * Yt := by positivity
    have hstep := mul_le_mul_of_nonneg_left (h1'.trans (by linarith :
      C₁ * A + C₁ * Bt + C₁ * S ≤ C₁ * A + C₁ * Bt + C₁ * (C₂ * Xt + C₂ * Yt))) he.le
    calc _ ≤ _ := hred
      _ ≤ Real.exp 1 * (C₁ * A + C₁ * Bt + C₁ * (C₂ * Xt + C₂ * Yt)) := hstep
      _ ≤ _ := by nlinarith
  exact key

end RieszPoincare.Providers.SmoothCase.MiddleCore
