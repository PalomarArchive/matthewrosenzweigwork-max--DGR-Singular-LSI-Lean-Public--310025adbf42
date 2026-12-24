module

public import RieszPoincare.Providers.SmoothCase.MBFourier.AnnTFacts
public import RieszPoincare.Providers.SmoothCase.MacroBnd.DiagonalCutoff
public import RieszPoincare.Providers.SmoothCase.MacroBnd.Moment
public import RieszPoincare.Providers.TorusPair.RegCommon

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#limit-TR-energy` (L698–L703)

`limitTREnergy : LimitTREnergyStmt` — PROVED.  Route (source): `eq:regularity-common`
(`TorusPair.regularity_common`) for the annular shear families of `lem:ann`, whose pair part is
`β N⁻¹ ∑_{i<j} T_R(x_i - x_j)` (`TorusPair.family_sum_D2_pair`), gives for every `N`
`-(β/2) N^{-2} E_P[f² ∑_{i≠j} T_R(x_i - x_j)] ≤ C (E_P(f) + 1)` with `C` independent of `R`
(`T_R` is even); `eq:macrobnd#diagonal-cutoff` (`MacroBnd.diagonalCutoff`) with the pointwise
part of `lem:ann` (`|T_R(z)| ≤ C_R(1 + |z|^{-s})`, continuity off `0`) passes the pair integral
to the empirical limit, and `E_P(f_N) → 0`, `β_N → β`.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBFourier

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- The annular pair contraction is the `i < j` sum of `T_R`. -/
lemma pairContr_ann (s a : ℝ) (R : ℕ) {N : ℕ} (X : Configuration d N) :
    pairContr s a (covSK (annWeight d R) (annulus d R)) X =
      ∑ i, ∑ j, if i < j then MacroBnd.annT d s a R (X i - X j) else 0 := by
  unfold pairContr
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [macroAnnT_eq]
  rfl

/-- `∑_{i≠j} T_R(x_i - x_j) = 2 ∑_{i<j} T_R(x_i - x_j)` (`T_R` is even). -/
lemma offDiag_annT (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (R : ℕ) {N : ℕ} (X : Configuration d N) :
    (∑ i, ∑ j, if i ≠ j then MacroBnd.annT d s a R (X i - X j) else 0) =
      2 * ∑ i, ∑ j, if i < j then MacroBnd.annT d s a R (X i - X j) else 0 := by
  rw [RieszPoincare.Providers.Convex.sum_sum_eq_two_mul_sum_lt'
    (fun i j => if i ≠ j then MacroBnd.annT d s a R (X i - X j) else 0)
    (fun i j => by
      by_cases h : i = j
      · subst h; rfl
      · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, if_true]
        rw [← neg_sub, macroAnnT_neg hd hs hsd ha])
    (fun i => by simp)]
  refine congrArg (2 * ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases h : i < j
  · simp [h, h.ne]
  · simp [h]

/-- The pair integral `μ ↦ ∬ K(x - y) dμ dμ` of a kernel continuous off `0` with
`|K(z)| ≤ C_K(1 + |z|^{-s})` is integrable against a law `Q` of integrable `u`-energy. -/
theorem integrable_pairIntegral (hd : 2 ≤ d) {s : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    {K : UnitAddTorus (Fin d) → ℝ} {CK : ℝ} (hK : ContinuousOn K {0}ᶜ)
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s)))
    (Q : Measure (EmpSpace d)) [IsFiniteMeasure Q]
    (hlint : ∫⁻ μ, uEnergy (((d : ℝ) + s) / 2) μ ∂Q ≠ ⊤)
    (hfin : ∀ᵐ μ ∂Q, uEnergy (((d : ℝ) + s) / 2) μ ≠ ⊤) :
    Integrable (fun μ : EmpSpace d => ∫ x, ∫ y, K (x - y) ∂μ.toMeasure ∂μ.toMeasure) Q := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u : ℝ := ((d : ℝ) + s) / 2 with hu_def
  have hsu : s < u := by rw [hu_def]; linarith
  have hu : 0 < u := by linarith
  have hCK := ck_nonneg hKb hs0
  set Ψ : EmpSpace d → ℝ := fun μ => ∫ x, ∫ y, K (x - y) ∂μ.toMeasure ∂μ.toMeasure with hΨ
  have hEint : Integrable (fun μ => (uEnergy u μ).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top (measurable_uEnergy hu).aemeasurable hlint
  have hdiff : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᵐ μ ∂Q,
      |Ψ μ - pairFun (kfar K r) μ| ≤ 2 * CK * r ^ (u - s) * (uEnergy u μ).toReal :=
    fun r hr hr1 => hfin.mono fun μ hμ => abs_pair_sub_far_le hK hKb hs0 hsu hr hr1 hμ
  have hΨmeas : AEStronglyMeasurable Ψ Q := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n => pairFun (kfar K (rSeq n)))
      (fun n => (continuous_pairFun (continuous_kfar hK (rSeq_pos n))).aestronglyMeasurable) ?_
    have hall : ∀ᵐ μ ∂Q, ∀ n,
        |Ψ μ - pairFun (kfar K (rSeq n)) μ| ≤
          2 * CK * rSeq n ^ (u - s) * (uEnergy u μ).toReal :=
      ae_all_iff.2 fun n => hdiff _ (rSeq_pos n) (rSeq_le_one n)
    filter_upwards [hall] with μ hμ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => 2 * CK * rSeq n ^ (u - s) * (uEnergy u μ).toReal)
      (fun n => norm_nonneg _) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]; exact hμ n
    · have := ((tendsto_rSeq_rpow (by linarith : 0 < u - s)).const_mul (2 * CK)).mul_const
        (uEnergy u μ).toReal
      simpa using this
  refine ((integrable_const (CK * (1 + (1 / 2) ^ (-s)))).add
    (hEint.const_mul (2 * CK * 1 ^ (u - s)))).mono' hΨmeas ?_
  filter_upwards [hdiff 1 one_pos le_rfl] with μ hμ
  have h1 := abs_pairFun_le (abs_kfar_le hKb hs0 one_pos) μ
  rw [Real.norm_eq_abs]
  have : |Ψ μ| ≤ |Ψ μ - pairFun (kfar K 1) μ| + |pairFun (kfar K 1) μ| := by
    have := abs_add_le (Ψ μ - pairFun (kfar K 1) μ) (pairFun (kfar K 1) μ)
    rwa [sub_add_cancel] at this
  simp only [Pi.add_apply]
  linarith

/-- The prelimit form of `eq:regularity-common` for the annular family:
`-(β/2) N^{-2} E_P[f² ∑_{i≠j} T_R(x_i - x_j)] ≤ C (E_P(f) + 1)`, `C` independent of `R`. -/
theorem regularity_common_annT (hd : 2 ≤ d) {s a B L κ α : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ), SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
      ∀ f ∈ SmoothCore d N, ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1 →
      ∀ R : ℕ, 1 ≤ R →
        -(β / 2) * ∫ X, f X ^ 2 * (((N : ℝ) ^ 2)⁻¹ *
            ∑ i, ∑ j, (if i ≠ j then MacroBnd.annT d s a R (X i - X j) else 0))
            ∂(smoothLaw d s a N β b) ≤
          C * (energy f (smoothLaw d s a N β b) + 1) := by
  have hd1 : 1 ≤ d := by omega
  set α' : ℝ := if 0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < d then α else 1 with hα'
  have hα'v : 0 ≤ α' ∧ α' ≤ 1 ∧ s + 1 - α' < d := by
    by_cases h : 0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < d
    · rw [hα', if_pos h]; exact h
    · rw [hα', if_neg h]; exact ⟨zero_le_one, le_rfl, by linarith⟩
  obtain ⟨C, hC⟩ := regularity_common hd L.toNNReal hs hsd ha hα'v.1 hα'v.2.1 hα'v.2.2
    (B := B) (κ := κ)
  have hEv := fun k : Fin d → ℤ => exists_perp_onb (d := d) hd1 k
  choose Ev hEo hEk using hEv
  have hcard : Fintype.card (Fin (d - 1)) + 1 = d := by simp; omega
  refine ⟨C, fun N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hm R hR => ?_⟩
  obtain ⟨hi0, hbs, h1, h2, h3, hL1, hL2, hL3, hΔ, hD2, h3alt⟩ := href
  have hLc : ((L.toNNReal : ℝ≥0) : ℝ) = L := Real.coe_toNNReal L hL
  have hH : 0 < α' → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
      fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ (L.toNNReal : ℝ) * ‖z - z'‖ ^ α' := by
    intro hα0 z z'
    rcases h3alt with h0 | ⟨ha0, ha1, had, hHo⟩
    · subst h0
      have e0 : (fun z => (0 : UnitAddTorus (Fin d) → ℝ) (torusProj d z)) = fun _ => (0 : ℝ) :=
        rfl
      rw [e0]
      simpa using (by positivity : (0 : ℝ) ≤ (L.toNNReal : ℝ) * ‖z - z'‖ ^ α')
    · have he : α' = α := by rw [hα', if_pos ⟨ha0, ha1, had⟩]
      rw [he] at hα0 ⊢
      rw [hLc]
      exact (hHo hα0).2 z z'
  have hq := smoothRef_exp_eq ⟨hi0, hbs, h1, h2, h3, hL1, hL2, hL3, hΔ, hD2, h3alt⟩
  have key := hC N hN β hβ hβB c₀ b₁ b₂ b₃ h1 h2 h3 hL1 hL2 hL3 hΔ hD2 hH R hR (Fin (d - 1)) Ev
    hEo hcard hEk f hf
  simp only [hq] at key
  set P := smoothLaw d s a N β b with hP
  set S : Configuration d N → ℝ :=
    fun X => ∑ i, ∑ j, if i < j then MacroBnd.annT d s a R (X i - X j) else 0 with hS
  have hLHS : ∫ X, f X ^ 2 * (∑ v, commonDeriv (shearFamily (annulus d R) Ev (annWeight d R) v)
      (commonDeriv (shearFamily (annulus d R) Ev (annWeight d R) v)
        (fun X => β * PairEnergy (RieszKernel d s a 0) X)) X) ∂P =
      β * (N : ℝ)⁻¹ * ∫ X, f X ^ 2 * S X ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0)
      (fun x => Real.exp (b x)) β] with X hX
    rw [family_sum_D2_pair (a := a) hsd (annulus d R) (zero_not_mem_annulus hR) Ev hEo hcard
      hEk (annWeight d R) (annWeight_nonneg R) (annulus_flip R) (annulus_swap R) hX,
      pairContr_ann]
    ring
  rw [hLHS, hm] at key
  have hRHS : ∫ X, f X ^ 2 * (((N : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ j, (if i ≠ j then MacroBnd.annT d s a R (X i - X j) else 0)) ∂P =
      2 * ((N : ℝ) ^ 2)⁻¹ * ∫ X, f X ^ 2 * S X ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hS]
    rw [offDiag_annT hd hs hsd ha R X]
    ring
  rw [hRHS]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set I := ∫ X, f X ^ 2 * S X ∂P
  set En := energy f P
  have e : -(β / 2) * (2 * ((N : ℝ) ^ 2)⁻¹ * I) = (N : ℝ)⁻¹ * (-(β * (N : ℝ)⁻¹ * I)) := by
    field_simp
  rw [e]
  calc (N : ℝ)⁻¹ * (-(β * (N : ℝ)⁻¹ * I)) ≤ (N : ℝ)⁻¹ * (C * N * (En + 1)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = C * (En + 1) := by field_simp

/-- **`eq:macrobnd#limit-TR-energy`** (L698–L703). -/
theorem limitTREnergy : LimitTREnergyStmt := by
  intro d hd s a B L κ α hs hsd ha hL
  obtain ⟨C, hC⟩ := regularity_common_annT (B := B) (κ := κ) (α := α) hd hs hsd ha hL
  refine ⟨C, 1, fun N β b b₁ b₂ b₃ c₀ f φ Q βlim hML hβ R hR => ?_⟩
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hTc := continuousOn_macroAnnT hsd a R
  obtain ⟨CT, -, hTb⟩ := macroAnnT_abs_le hd hs hsd ha R
  obtain ⟨CU, hCU⟩ := limitUEnergy d hd s a B L κ α hs hsd ha hL βlim hβ
  obtain ⟨-, hlint, hfin, -⟩ := hCU N β b b₁ b₂ b₃ c₀ f φ Q hML
  refine ⟨integrable_pairIntegral hd hs hsd hTc hTb (Q : Measure (EmpSpace d))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint) hfin, ?_⟩
  obtain ⟨Cd, hCd⟩ := diagonalCutoff d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f φ Q βlim
    hML hβ
  have hlim := (hCd (MacroBnd.annT d s a R) CT hTc hTb).2 (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, mul_one, one_mul] at hlim
  obtain ⟨hbad, hφ, -, hβlim⟩ := hML
  obtain ⟨-, hN2, hβk, href, hcore, -, -, hnorm, hE⟩ := hbad
  have hpre : ∀ k, -(β (φ k) / 2) * ∫ X, f (φ k) X ^ 2 * (((N (φ k) : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ j, (if i ≠ j then MacroBnd.annT d s a R (X i - X j) else 0))
      ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) ≤
      C * (energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) + 1) := fun k =>
    hC (N (φ k)) (hN2 _) (β (φ k)) (hβk _).1 (hβk _).2 (b (φ k)) (b₁ (φ k)) (b₂ (φ k))
      (b₃ (φ k)) (c₀ (φ k)) (href _) (f (φ k)) (hcore _) (hnorm _) R hR
  have hL' := ((hβlim.div_const 2).neg).mul hlim
  have hR' := ((hE.comp hφ.tendsto_atTop).add_const 1).const_mul C
  have := le_of_tendsto_of_tendsto' hL' hR' hpre
  simpa using this

end RieszPoincare.Providers.SmoothCase.MBFourier
