import RieszPoincare.Providers.BgIbp.Assembly
import RieszPoincare.Providers.WholeRmesoFreq.Main

set_option autoImplicit false

/-!
# `pRmeso_of_parts : PDriftGainStep → PBgLocalStep → PRmesoStmt`

Skeleton of the integrated `WholeRmeso.summedSelection_of_core` (`CoreAssembly.lean`, sha256
96ec187eec66da3816aa23f0dfd9009d5f8669db7eb34d74371054df84250ab8); changes: the well is
`V₀ − w` (`PerturbedLocalWell`), `TestCostStep` is replaced by the law-generic
`WholeRmesoTest.testCost_main`, the pointwise drift bound is applied to `V₀` only, through the
exact split `drift_sub`, and the `b`-part enters in expectation through `PBgLocalStep`; the
reserved gain of `PDriftGainStep` cancels the gain allowance of `PBgLocalStep`.  The
integrability of the (singular) gain term is proved by domination, not assumed.
-/

open MeasureTheory Real Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgIbp

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb

variable {n N : ℕ}

local notation "Eu" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The cell drift integrand `D_W U + q(∫_v D_v²U − ∫_v D_v div D_v)`. -/
noncomputable def driftInt (V : (Eu n) → ℝ) (s coupling ξ q lam : ℝ) (j : ℕ) (c : Eu n)
    (W : (Eu n) → Eu n) (X : ParticleConfig (n + 1) N) : ℝ :=
  dD (gibbsEnergy (n + 1) N V s coupling) (commonField W) X +
    q * (famSum lam (fun k m b' =>
        dD (dD (gibbsEnergy (n + 1) N V s coupling)
          (commonField (locField ξ j c k m b'))) (commonField (locField ξ j c k m b')) X) -
      famSum lam (fun k m b' => dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
        (commonField (locField ξ j c k m b')) X))

lemma continuous_chiP (j : ℕ) (c : Eu n) : Continuous (chiP j c) := by
  have := (WholeRmesoDrift.contDiff_profH (d := n + 1) j c).continuous
  exact this.pow 2

lemma pairGain_nonneg (s ξ c₀ : ℝ) (mexp j : ℕ) (c : Eu n) (X : ParticleConfig (n + 1) N) :
    0 ≤ pairGain n s ξ c₀ mexp j c X := by
  unfold pairGain
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (WholeRmesoDrift.chiP_nonneg j c _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

lemma measurable_pairGain (s ξ c₀ : ℝ) (mexp j : ℕ) (c : Eu n) :
    Measurable (pairGain (N := N) n s ξ c₀ mexp j c) := by
  unfold pairGain
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ => ?_
  have hd : Continuous fun X : ParticleConfig (n + 1) N =>
      ‖ParticlePosition X i - ParticlePosition X l‖ :=
    ((WholeRmeso.continuous_pos i).sub (WholeRmeso.continuous_pos l)).norm
  by_cases hil : i < l
  · simp only [hil, true_and]
    refine Measurable.ite (measurableSet_le hd.measurable measurable_const) ?_ measurable_const
    exact ((continuous_chiP j c).comp (WholeRmeso.continuous_pos i)).measurable.mul
      (hd.measurable.pow_const _)
  · simp only [hil, false_and, if_false]
    exact measurable_const

lemma continuous_bgCell (ξ lam q : ℝ) (j : ℕ) (c : Eu n) {w : (Eu n) → ℝ}
    (hw : ContDiff ℝ ∞ w) {W : (Eu n) → Eu n} (hW : Continuous W) :
    Continuous (bgCell (N := N) n ξ lam q j c w W) := by
  unfold bgCell
  refine continuous_finsetSum _ fun i _ => ?_
  have hp := WholeRmeso.continuous_pos (d := n + 1) (N := N) i
  have hw1 : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_cast)
  have hh := WholeRmesoDrift.contDiff_profH (d := n + 1) j c
  have hhd : Continuous (fderiv ℝ (profH j c)) := hh.continuous_fderiv (by simp)
  exact ((hw1.comp hp).clm_apply (hW.comp hp)).add (continuous_const.mul
    (continuous_const.mul ((((hh.continuous.comp hp).pow 2).mul
      ((continuous_lap hw2).comp hp)).add ((hh.continuous.comp hp).mul
        ((hhd.comp hp).clm_apply ((PConfining.continuous_gradient_one (hw2.of_le (by norm_cast))).comp
          hp))))))

/-! ### Abstract bookkeeping -/

/-- Domination of the (singular) gain terms and the integrated V₀-part. -/
theorem sum_gain_abstract {α ι : Type*} [MeasurableSpace α] {P : Measure α} (S : Finset ι)
    {D0 Gn : ι → α → ℝ} {g : α → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hD0 : ∀ κ ∈ S, Integrable (D0 κ) P) (hGm : ∀ κ ∈ S, AEStronglyMeasurable (Gn κ) P)
    (hG0 : ∀ κ X, 0 ≤ Gn κ X) (hg : Integrable g P)
    (hptw : ∀ᵐ X ∂P, ∑ κ ∈ S, (D0 κ X + c₁ * Gn κ X) ≤ g X) :
    (∀ κ ∈ S, Integrable (Gn κ) P) ∧
      ∑ κ ∈ S, ∫ X, D0 κ X ∂P + c₁ * ∑ κ ∈ S, ∫ X, Gn κ X ∂P ≤ ∫ X, g X ∂P := by
  have hGnI : ∀ κ ∈ S, Integrable (Gn κ) P := by
    intro κ hκ
    have hmaj : Integrable (fun X => c₁⁻¹ * (g X - ∑ κ' ∈ S, D0 κ' X)) P :=
      (hg.sub (integrable_finsetSum _ hD0)).const_mul _
    refine hmaj.mono' (hGm κ hκ) ?_
    filter_upwards [hptw] with X hX
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 κ X), le_inv_mul_iff₀ hc₁]
    have hone : c₁ * Gn κ X ≤ ∑ κ' ∈ S, c₁ * Gn κ' X :=
      Finset.single_le_sum (f := fun κ' => c₁ * Gn κ' X)
        (fun κ' _ => mul_nonneg hc₁.le (hG0 κ' X)) hκ
    rw [Finset.sum_add_distrib] at hX
    linarith
  refine ⟨hGnI, ?_⟩
  have hI : ∀ κ ∈ S, Integrable (fun X => D0 κ X + c₁ * Gn κ X) P :=
    fun κ hκ => (hD0 κ hκ).add ((hGnI κ hκ).const_mul c₁)
  have h := integral_finsetSum (μ := P) S hI
  have e1 : ∑ κ ∈ S, ∫ X, D0 κ X ∂P + c₁ * ∑ κ ∈ S, ∫ X, Gn κ X ∂P =
      ∫ X, ∑ κ ∈ S, (D0 κ X + c₁ * Gn κ X) ∂P := by
    rw [h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [integral_add (hD0 κ hκ) ((hGnI κ hκ).const_mul c₁), integral_const_mul]
  rw [e1]
  exact integral_mono_ae (integrable_finsetSum _ hI) hg hptw

/-- The split in expectation: `∑ E[DV] = ∑ E[D0] − ∑ E[Bg]`. -/
theorem sum_split_abstract {α ι : Type*} [MeasurableSpace α] {P : Measure α} (S : Finset ι)
    {DV D0 Bg : ι → α → ℝ} (hD0 : ∀ κ ∈ S, Integrable (D0 κ) P)
    (hBg : ∀ κ ∈ S, Integrable (Bg κ) P) (hsplit : ∀ κ, ∀ᵐ X ∂P, DV κ X = D0 κ X - Bg κ X) :
    ∑ κ ∈ S, ∫ X, DV κ X ∂P = ∑ κ ∈ S, ∫ X, D0 κ X ∂P - ∑ κ ∈ S, ∫ X, Bg κ X ∂P := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [integral_congr_ae (hsplit κ), integral_sub (hD0 κ hκ) (hBg κ hκ)]

/-- Final arithmetic. -/
theorem final_abstract {Lh SV SD SB SG TCs KE Err A CT C₂ c₁ X1 X2 X3 X4 Y : ℝ}
    (hcells : Lh ≤ SV + TCs) (hsplit : SV = SD - SB) (hV0 : SD + c₁ * SG ≤ KE)
    (hbg : -SB ≤ c₁ * SG + C₂ * Err) (hTC : TCs ≤ CT * (X3 + Y) + CT * (X4 + X2))
    (hKE : KE ≤ A * X1) (hErr : Err ≤ X1 + X2 + X3 + X4) (hY : Y ≤ X2) (hA : 0 ≤ A)
    (hCT : 0 ≤ CT) (hC₂ : 0 ≤ C₂) (h1 : 0 ≤ X1) (h2 : 0 ≤ X2) (h3 : 0 ≤ X3) (h4 : 0 ≤ X4) :
    Lh ≤ (A + 2 * CT + C₂) * (X1 + X2 + X3 + X4) := by
  have e1 := mul_le_mul_of_nonneg_left hErr hC₂
  have e2 := mul_le_mul_of_nonneg_left hY hCT
  nlinarith [mul_nonneg hA h2, mul_nonneg hA h3, mul_nonneg hA h4, mul_nonneg hCT h1,
    mul_nonneg hCT h2, mul_nonneg hCT h3, mul_nonneg hCT h4]

/-! ### Assembly -/

/-- The fixed-`(N, β, V₀, w, f, j)` step of `pSummedSelection_of_parts`: the pointwise V₀-part
summed with the selection weights (with the reserved gain kept), as an a.e. inequality. -/
theorem v0_ptw {N : ℕ} (hN1 : 1 ≤ N) {s b β B a T ξ q δ CD c₁ c₀ : ℝ} {mexp j : ℕ}
    (hB : 0 ≤ B) (hCD : 0 ≤ CD) (ha : 0 < a) (hu0 : 0 ≤ wholeU (n + 1) s)
    {V₀ : (Eu n) → ℝ} {f : ParticleConfig (n + 1) N → ℝ}
    (Wf : (Fin (n + 1) → ℤ) → (Eu n) → Eu n) (X : ParticleConfig (n + 1) N)
    (hdr : ∀ κ, driftInt V₀ s (s * b * β) ξ q (lamJ mexp j) j (cellCenter j κ) (Wf κ) X +
        c₁ * (b * β / N) * q * pairGain n s ξ c₀ mexp j (cellCenter j κ) X ≤
      CD * ((1 + ‖cellCenter (d := n + 1) j κ‖) * Locc (wholeU (n + 1) s) j X ^ 2 *
          mr N (wholeU (n + 1) s) j * side j ^ δ +
        B * Locc (wholeU (n + 1) s) j X ^ 2 * mr N (wholeU (n + 1) s) j *
          (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU (n + 1) s - s) +
        (JJ j ^ mexp) ^ (-ξ) * mr N (wholeU (n + 1) s) j * Locc (wholeU (n + 1) s) j X)) :
    ∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
        (hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            driftInt V₀ s (s * b * β) ξ q (lamJ mexp j) j (cellCenter j κ) (Wf κ) X +
          c₁ * (hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ((b * β / N) * q * pairGain n s ξ c₀ mexp j (cellCenter j κ) X))) ≤
      f X ^ 2 * (4 * CD * (1 + (|T| + Real.sqrt ((n + 1 : ℕ) : ℝ) + 1 + wholeU (n + 1) s / a)) *
        (mr N (wholeU (n + 1) s) j * (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
          B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU (n + 1) s - s)))) := by
  have hK0j : 0 ≤ JJ j ^ mexp := pow_nonneg (JJ_pos j).le _
  have hsum := sum_wQ_drift_le (d := n + 1) hN1 (u := wholeU (n + 1) s) (a := a) (T := T) hu0 ha
    j X (CD := CD) (B := B) (δ := δ) (ξ := ξ) (s := s) hCD hB hK0j
  refine (Finset.sum_le_sum fun κ hκ => ?_).trans
    ((le_of_eq (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)))
  have e : hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
          driftInt V₀ s (s * b * β) ξ q (lamJ mexp j) j (cellCenter j κ) (Wf κ) X +
        c₁ * (hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
          ((b * β / N) * q * pairGain n s ξ c₀ mexp j (cellCenter j κ) X)) =
      hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
        (driftInt V₀ s (s * b * β) ξ q (lamJ mexp j) j (cellCenter j κ) (Wf κ) X +
          c₁ * (b * β / N) * q * pairGain n s ξ c₀ mexp j (cellCenter j κ) X) := by ring
  rw [e, hQ_sq hκ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdr κ) (wQ_pos hκ X).le)
    (sq_nonneg _)

/-- **`eq:eu-summed-selection` for perturbed local wells** from the V₀-part and the b-part. -/
theorem pSummedSelection_of_parts (hV : PDriftGainStep) (hBg : PBgLocalStep) :
    PSummedSelectionStep := by
  intro d s b B Lam L α hd hs1 hs2 hb hLam hL hα0 hα1 hsα a T η ha hη hηu
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨ξ, mexp, δ, c₀, c₁, hξ1, hξ2, hξα, hmξ, hδ, hc₀, hc₀1, hc₁, hD'⟩ :=
    hV n s b B Lam α hn hs1 hs2 hb hLam hα0 hα1 hsα η hη hηu
  obtain ⟨CW, hCW, hW⟩ := fieldStep (n + 1) hd
  obtain ⟨b₀, hb₀, r₀, hr₀, CD, hCD, hdrift⟩ := hD' CW hCW
  obtain ⟨δ', hδ', r₂, hr₂, C₂, hC₂, hbg⟩ := hBg n s b B Lam L α hn hs1 hs2 hb hLam hL hα0 hα1
    hsα a T η ha hη hηu ξ mexp c₀ c₁ hξ1 hξ2 hξα hmξ hc₀ hc₀1 hc₁ CW hCW b₀ hb₀
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hu0 : 0 ≤ wholeU (n + 1) s := by unfold wholeU; positivity
  have hud : wholeU (n + 1) s < ((n + 1 : ℕ) : ℝ) := by unfold wholeU; linarith
  obtain ⟨CG, hCG, hlog⟩ := WholeRmesoTest.exists_logW_bound (n + 1) hu0
  have hCχ : 0 ≤ WholeRmesoTest.Cchi (n + 1) (wholeU (n + 1) s) := WholeRmesoTest.Cchi_nonneg hud
  have hI : 0 ≤ WholeRmesoTest.I1 (n + 1) ξ := WholeRmesoTest.I1_nonneg (n + 1) ξ
  have hdn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hCT : 0 ≤ 4 * ((2 * CW * √(2 * WholeRmesoTest.Cchi (n + 1) (wholeU (n + 1) s))) +
      (2 * CW * CG) + (b₀ * (8 * ((n + 1 : ℕ) : ℝ) * WholeRmesoTest.I1 (n + 1) ξ) *
        (2 * WholeRmesoTest.Cchi (n + 1) (wholeU (n + 1) s))) +
      (b₀ * (8 * ((n + 1 : ℕ) : ℝ) * WholeRmesoTest.I1 (n + 1) ξ) * (CG ^ 2 / 2))) := by
    positivity
  have hcw : 0 ≤ |T| + Real.sqrt ((n + 1 : ℕ) : ℝ) + 1 + wholeU (n + 1) s / a := by
    have := div_nonneg hu0 ha.le; positivity
  have hA : 0 ≤ 4 * CD * (1 + (|T| + Real.sqrt ((n + 1 : ℕ) : ℝ) + 1 + wholeU (n + 1) s / a)) := by
    positivity
  refine ⟨min δ δ', ξ, mexp, lt_min hδ hδ', hξ0, hmξ, min (min r₀ r₂) 1,
    lt_min (lt_min hr₀ hr₂) one_pos, _ + 2 * _ + C₂, add_nonneg (add_nonneg hA (mul_nonneg
      zero_le_two hCT)) hC₂, ?_⟩
  intro N hN2 β hβ0 hβB V hVw f hf hfc j hlo hhi
  obtain ⟨V₀, w, hV₀, hw, rfl⟩ := hVw
  have hN1 : 1 ≤ N := by omega
  have hB : 0 ≤ B := hβ0.trans hβB
  have hr0 : side j ≤ r₀ := hhi.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : side j ≤ r₂ := hhi.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : side j ≤ 1 := hhi.trans (min_le_right _ _)
  have hVs : ContDiff ℝ ∞ (fun x => V₀ x - w x) := hV₀.1.sub hw.1
  by_cases hint : Integrable fun x => Real.exp (-(fun x => V₀ x - w x) x)
  swap
  · rw [wholeLaw_eq_zero_of_not_integrable hN1 hint]
    simp [PhysicalEnergy]
  have hProb : IsProbabilityMeasure (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) :=
    (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (d := n + 1) (N := N) (by omega) hs0
      (by positivity) _ hint).1
  have hFin : IsFiniteMeasure (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) :=
    ⟨by rw [hProb.measure_univ]; exact ENNReal.one_lt_top⟩
  choose Wf hWf using hW j
  have hTC := WholeRmesoTest.testCost_main hd hN1 hu0 hud a T hCW hb₀ hξ0 mexp hFin hf hfc j
    (fun κ => (hWf κ).1) hCG (fun κ X => hlog hN1 a T j κ X)
  have hlam : 0 < lamJ mexp j := div_pos (pow_pos (JJ_pos j) _) (WholeRmeso.side_pos j)
  -- cells (`eq:first` + frequency limit)
  have hcell := fun κ (hκ : κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j) =>
    cell_step (mexp := mexp) hd hN1 WholeRmesoFreq.frequencyLimitStep hs1 hs2 hb hβ0 hξ1 hξ2
      hb₀ hVs hf hfc hκ (hWf κ).1.1 (hWf κ).2 hFin
  -- collisions are null
  have hae : ∀ᵐ X ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x),
      β = 0 ∨ X ∉ CollisionSet (n + 1) N := by
    rcases hβ0.eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun X => Or.inl h0.symm
    · have h0 : wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) (CollisionSet (n + 1) N) = 0 :=
        gibbsLaw_collisionSet_eq_zero (by omega) hs0 (by positivity) _ hVs.continuous
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with X hX using Or.inr hX
  have hcpl : ∀ X : ParticleConfig (n + 1) N, (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
      (s * b * β = 0 ∨ X ∉ CollisionSet (n + 1) N) := by
    intro X hX; rcases hX with h0 | h0
    · left; rw [h0]; ring
    · right; exact h0
  -- the split `DV = D0 − Bg`
  have hsplit : ∀ κ, ∀ᵐ X ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x),
      hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * driftInt (fun x => V₀ x - w x) s (s * b * β) ξ
          (b₀ * side j ^ (2 - ξ)) (lamJ mexp j) j (cellCenter j κ) (Wf κ) X =
        hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * driftInt V₀ s (s * b * β) ξ
          (b₀ * side j ^ (2 - ξ)) (lamJ mexp j) j (cellCenter j κ) (Wf κ) X -
        hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * bgCell n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ))
          j (cellCenter j κ) w (Wf κ) X := by
    intro κ
    filter_upwards [hae] with X hX
    rw [← mul_sub]
    congr 1
    exact drift_sub hn hξ0 hξ2 hlam j (cellCenter j κ) (hV₀.1.of_le (by norm_cast))
      (hw.1.of_le (by norm_cast)) hs0 (s * b * β) _ (Wf κ) (hcpl X hX)
  have hBgI : ∀ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j, Integrable (fun X =>
      hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * bgCell n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ))
          j (cellCenter j κ) w (Wf κ) X) (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) :=
    fun κ hκ => integrable_sq_mul_cont hFin (contDiff_hQ hκ hf).continuous
      (hasCompactSupport_hQ _ a T j κ hfc)
      (continuous_bgCell ξ (lamJ mexp j) _ j (cellCenter j κ) hw.1 (hWf κ).1.1.continuous)
  have hD0I : ∀ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j, Integrable (fun X =>
      hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * driftInt V₀ s (s * b * β) ξ
          (b₀ * side j ^ (2 - ξ)) (lamJ mexp j) j (cellCenter j κ) (Wf κ) X)
        (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) := fun κ hκ =>
    ((hcell κ hκ).1.add (hBgI κ hκ)).congr ((hsplit κ).mono fun X hX => by
      simp only [Pi.add_apply]; unfold driftInt at hX ⊢; rw [hX]; ring)
  have hf2 : Integrable (fun X => f X ^ 2) (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) := by
    have := integrable_sq_mul_cont hFin hf.continuous hfc (continuous_const (y := (1 : ℝ)))
    simpa using this
  -- V₀-part, integrated (with domination of the gain)
  obtain ⟨-, hV0int⟩ := sum_gain_abstract (P := wholeLaw (n + 1) N s b β (fun x => V₀ x - w x))
    (cands (n + 1) (wholeU (n + 1) s) a T j) hc₁ hD0I
    (Gn := fun κ X => hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
      ((b * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j (cellCenter j κ) X))
    (fun κ hκ => (((contDiff_hQ hκ hf).continuous.pow 2).measurable.mul
      (measurable_const.mul (measurable_pairGain s ξ c₀ mexp j (cellCenter j κ)))).aestronglyMeasurable)
    (fun κ X => by
      have := pairGain_nonneg (N := N) s ξ c₀ mexp j (cellCenter j κ) X
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have := Real.rpow_nonneg (WholeRmeso.side_pos j).le (2 - ξ)
      positivity)
    (hf2.mul_const _)
    (by
      filter_upwards [hae] with X hX
      exact v0_ptw (n := n) hN1 hB hCD ha hu0 Wf X fun κ =>
        hdrift N hN2 β hβ0 hβB V₀ hV₀ j hlo hr0 (cellCenter j κ) (Wf κ) (hWf κ).1 X hX)
  -- b-part
  have hbg' := hbg N hN2 β hβ0 hβB V₀ w hV₀ hw f hf hfc j hlo hr2 Wf fun κ => (hWf κ).1
  have hsplitI := sum_split_abstract (cands (n + 1) (wholeU (n + 1) s) a T j) hD0I hBgI hsplit
  have hcells : ∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
        ∫ X, f X ^ 2 * (wQ (wholeU (n + 1) s) a T j κ X * nQ j κ X)
          ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) ≤
      ∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j, ∫ X,
          hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * driftInt (fun x => V₀ x - w x) s (s * b * β) ξ
            (b₀ * side j ^ (2 - ξ)) (lamJ mexp j) j (cellCenter j κ) (Wf κ) X
          ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
        ∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
          (2 * |∫ X, hQ (wholeU (n + 1) s) a T j κ f X *
            dD (hQ (wholeU (n + 1) s) a T j κ f) (commonField (Wf κ)) X
              ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)| +
          b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
            dD (hQ (wholeU (n + 1) s) a T j κ f)
              (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
              ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun κ hκ => (hcell κ hκ).2
  -- final arithmetic
  have hE00 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) :=
    integral_nonneg fun X => sq_nonneg _
  have hEn0 : 0 ≤ PhysicalEnergy (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) f :=
    integral_nonneg fun X => sq_nonneg _
  have hJ := one_le_JJ j
  have hm0 : 0 ≤ mr N (wholeU (n + 1) s) j := mr_nonneg _ _ _
  have hr := WholeRmeso.side_pos j
  have hK0j : 0 ≤ JJ j ^ mexp := pow_nonneg (JJ_pos j).le _
  have hKξ : 0 ≤ (JJ j ^ mexp) ^ (-ξ) := Real.rpow_nonneg hK0j _
  have hKs : 0 ≤ (JJ j ^ mexp) ^ (s + 2) := Real.rpow_nonneg hK0j _
  have hrus : 0 ≤ side j ^ (wholeU (n + 1) s - s) := Real.rpow_nonneg hr.le _
  have hrm : 0 ≤ side j ^ min δ δ' := Real.rpow_nonneg hr.le _
  have hJ0 := JJ_pos j
  have hmono : ∀ δ₁ : ℝ, min δ δ' ≤ δ₁ →
      mr N (wholeU (n + 1) s) j * (JJ j * side j ^ δ₁ + (JJ j ^ mexp) ^ (-ξ) +
          B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU (n + 1) s - s)) *
        ∫ X, f X ^ 2 ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) ≤
      mr N (wholeU (n + 1) s) j * (JJ j * side j ^ min δ δ' + (JJ j ^ mexp) ^ (-ξ) +
          B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU (n + 1) s - s)) *
        ∫ X, f X ^ 2 ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) := by
    intro δ₁ hδ₁
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hm0) hE00
    have := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 hδ₁) (JJ_pos j).le
    linarith
  refine final_abstract hcells hsplitI hV0int hbg' hTC ?_ ?_
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ (by norm_num : 3 ≤ 6)) hE00) hA hCT hC₂
    (by positivity) (by positivity) (mul_nonneg hr.le (Real.sqrt_nonneg _)) (by positivity)
  · rw [integral_mul_const, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono δ (min_le_left _ _)) hA
  · have := hmono δ' (min_le_right _ _)
    linarith

/-- **`PRmesoStmt`** (`eq:Rmeso` for `V = V₀ − b`) from the V₀-part and the b-part. -/
theorem pRmeso_of_parts (hV : PDriftGainStep) (hBg : PBgLocalStep) : PRmesoStmt :=
  pRmeso_of_pSummedSelection (pSummedSelection_of_parts hV hBg)

/-- `V₀ = 0` is a standing local well (`Λ ≥ 0`), so `PBgLocalStep` specialises to `V₀ = 0`
(the BP lane I-C case, source L4106–L4119). -/
lemma rlocalWell_zero {d : ℕ} {Lam : ℝ} (hLam : 0 ≤ Lam) :
    RlocalWell d Lam (fun _ => (0 : ℝ)) := by
  have h0 : ∀ x, fderiv ℝ (fun _ : OneParticle d => (0 : ℝ)) x = 0 := fun x =>
    fderiv_const_apply 0
  have h0' : fderiv ℝ (fun _ : OneParticle d => (0 : ℝ)) = fun _ => 0 := funext h0
  refine ⟨contDiff_const, fun x u => ?_, fun x => ?_⟩
  · rw [h0', fderiv_const_apply]
    simp only [ContinuousLinearMap.zero_apply]
    positivity
  · have hb : 0 ≤ bracket x := Real.sqrt_nonneg _
    rw [gradient, h0, map_zero, norm_zero]
    positivity

end RieszPoincare.Providers.BgIbp
