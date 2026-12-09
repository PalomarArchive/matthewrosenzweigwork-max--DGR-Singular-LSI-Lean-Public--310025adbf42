module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Weights
public import UniformLSI.Lib.LSI.Entropy

/-!
# Transfer through one tilted law

For a probability `r` on the torus, `P = e^{-F_r} Q_r / Q_r(e^{-F_r})`. Applying the defective
inequality of `Q_r` to `w = u e^{-F_r/2} / √Z` and using the entropy conjugation identity gives
`Ent_P(u²) ≤ (1+η) A 𝓔_P(u) + D P(u²) + (1 + (1+η⁻¹) A β L² / 2) P(u² F_r)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState UniformLSI.Lib.LSI

variable {d N : ℕ}

/-! ### Two inequalities in inner product spaces -/

theorem norm_sq_weighted_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (lam a : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j) (w : ι → E) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hw : ∀ v, ∑ j, lam j * inner ℝ (w j) v ^ 2 ≤ Λ * ‖v‖ ^ 2) :
    ‖∑ j, (lam j * a j) • w j‖ ^ 2 ≤ Λ * ∑ j, lam j * a j ^ 2 := by
  set V := ∑ j, (lam j * a j) • w j with hV
  have hS0 : 0 ≤ ∑ j, lam j * a j ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (sq_nonneg _)
  have h1 : ‖V‖ ^ 2 = ∑ j, lam j * a j * inner ℝ (w j) V := by
    calc ‖V‖ ^ 2 = inner ℝ V V := (real_inner_self_eq_norm_sq V).symm
      _ = inner ℝ (∑ j, (lam j * a j) • w j) V := rfl
      _ = _ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left]
        simp
  have h2 : (∑ j, lam j * a j * inner ℝ (w j) V) ^ 2 ≤
      (∑ j, lam j * a j ^ 2) * ∑ j, lam j * inner ℝ (w j) V ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun j _ => mul_nonneg (hlam j) (sq_nonneg _)) (fun j _ => mul_nonneg (hlam j) (sq_nonneg _))
      fun j _ => le_of_eq (by ring)
  have h3 := hw V
  rcases eq_or_lt_of_le (sq_nonneg ‖V‖) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hΛ hS0
  · have h4 : (‖V‖ ^ 2) ^ 2 ≤ (∑ j, lam j * a j ^ 2) * (Λ * ‖V‖ ^ 2) := by
      rw [h1] at hpos ⊢
      calc _ ≤ _ := h2
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← h1]; exact h3) hS0
    have : ‖V‖ ^ 2 * ‖V‖ ^ 2 ≤ (Λ * ∑ j, lam j * a j ^ 2) * ‖V‖ ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos

theorem norm_add_sq_le_eta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {η : ℝ} (hη : 0 < η) :
    ‖x + y‖ ^ 2 ≤ (1 + η) * ‖x‖ ^ 2 + (1 + η⁻¹) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real]
  have h1 := real_inner_le_norm x y
  have h2 : 2 * (‖x‖ * ‖y‖) ≤ η * ‖x‖ ^ 2 + η⁻¹ * ‖y‖ ^ 2 := by
    have : 0 ≤ η⁻¹ * (η * ‖x‖ - ‖y‖) ^ 2 := mul_nonneg (inv_nonneg.2 hη.le) (sq_nonneg _)
    have e : η⁻¹ * (η * ‖x‖ - ‖y‖) ^ 2 = η * ‖x‖ ^ 2 + η⁻¹ * ‖y‖ ^ 2 - 2 * (‖x‖ * ‖y‖) := by
      field_simp; ring
    linarith
  nlinarith

/-! ### The transfer through one tilted law -/

theorem tiltRef_nonneg {K : Torus d → ℝ} (hKc : Continuous K) (β : ℝ) {q : Fin N → Torus d → ℝ}
    (hq0 : ∀ i x, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    (r : Measure (Torus d)) [IsProbabilityMeasure r] (i : Fin N) (x : Torus d) :
    0 ≤ tiltRef K β q r i x := by
  unfold tiltRef
  exact div_nonneg (mul_nonneg (hq0 i x) (Real.exp_pos _).le)
    (tiltZ_pos hKc β (fun i => ae_of_all _ (hq0 i)) hq1 r i).le

theorem bm_tiltPot {ι : Type*} [Fintype ι] (β : ℝ) (lam : ι → ℝ) {φ : ι → Torus d → ℝ}
    (hφc : ∀ j, Continuous (φ j)) (ρ : ι → ℝ) : BM (tiltPot (N := N) β lam φ ρ) := by
  unfold tiltPot
  exact (BM.sum Finset.univ fun j _ =>
    ((BM.sub (bm_featSum hφc j) (BM.const _)).pow 2).const_mul (lam j)).const_mul _

theorem tiltPot_nonneg {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 ≤ β) {lam : ι → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (φ : ι → Torus d → ℝ) (ρ : ι → ℝ) (X : Config d N) :
    0 ≤ tiltPot β lam φ ρ X :=
  mul_nonneg (div_nonneg hβ (by positivity))
    (Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (sq_nonneg _))

theorem bm_sq {f : Config d N → ℝ} (hf : BM f) : BM (fun X => f X ^ 2) := hf.pow 2

theorem bm_mul_log {f : Config d N → ℝ} (hf : BM f) :
    BM (fun X => f X ^ 2 * Real.log (f X ^ 2)) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C ^ 2)).exists_bound_of_continuousOn
    (f := fun y : ℝ => y * Real.log y) Real.continuous_mul_log.continuousOn
  refine ⟨(hm.pow_const 2).mul ((hm.pow_const 2).log), B, fun X => ?_⟩
  have hX : f X ^ 2 ∈ Set.Icc (0 : ℝ) (C ^ 2) := ⟨sq_nonneg _, by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC X) 2⟩
  simpa [Real.norm_eq_abs] using hB _ hX

/-- **Transfer through one tilted law.** -/
theorem tilt_transfer (hN : 0 < N) {S K : Torus d → ℝ} (hSm : Measurable S)
    (hKc : Continuous K) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) {φ : ι → Torus d → ℝ}
    (hφc : ∀ j, Continuous (φ j)) {c₀ : ℝ}
    (hK : ∀ x x', K (x - x') = c₀ + ∑ j, lam j * φ j x * φ j x')
    (hs : ∀ j, IsSmoothTest (featSum (N := N) φ j)) {L : ℝ}
    (hL : ∀ X v, ∑ j, lam j * inner ℝ (labeledGradient _ (hs j) X) v ^ 2 ≤ N * L ^ 2 * ‖v‖ ^ 2)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) {η : ℝ} (hη : 0 < η)
    (r : Measure (Torus d)) [IsProbabilityMeasure r]
    [hQ : IsProbabilityMeasure (tiltLaw S K β q r)]
    (hLSI : ∀ (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β q r))
    [hP : IsProbabilityMeasure (repLaw (fun z => S z + K z) β q)]
    (u : Config d N → ℝ) (hu : IsSmoothTest u) :
    entR (repLaw (fun z => S z + K z) β q) (fun X => u X ^ 2) ≤
      (1 + η) * A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂repLaw (fun z => S z + K z) β q +
        D * ∫ X, u X ^ 2 ∂repLaw (fun z => S z + K z) β q +
        (1 + (1 + η⁻¹) * A * β * L ^ 2 / 2) *
          ∫ X, u X ^ 2 * tiltPot β lam φ (fun j => ∫ y, φ j y ∂r) X
            ∂repLaw (fun z => S z + K z) β q := by
  -- notation
  set P := repLaw (fun z => S z + K z) β q with hPdef
  set Q := tiltLaw S K β q r with hQdef
  have : IsProbabilityMeasure (repLaw S β (tiltRef K β q r)) := hQ
  set ρ : ι → ℝ := fun j => ∫ y, φ j y ∂r with hρ
  set F : Config d N → ℝ := tiltPot β lam φ ρ with hFdef
  have hFbm : BM F := bm_tiltPot β lam hφc ρ
  have hF0 : ∀ X, 0 ≤ F X := tiltPot_nonneg hβ hlam φ ρ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- reweighting
  obtain ⟨C, hC⟩ := gibbsWeight_factor (S := S) hN hKc β hq0 hq1 hK hφc r
  have hW₁m : Measurable (gibbsWeight (fun z => S z + K z) β q) :=
    Gibbs.measurable_gibbsWeight (hSm.add hKc.measurable) β hqm
  have hW₂m : Measurable (gibbsWeight S β (tiltRef K β q r)) :=
    Gibbs.measurable_gibbsWeight hSm β (measurable_tiltRef hKc β hqm r)
  have hrw : ∀ G : Config d N → ℝ, ∫ X, G X ∂P =
      (∫ X, G X * Real.exp (-F X) ∂Q) / ∫ X, Real.exp (-F X) ∂Q := fun G =>
    integral_repLaw_reweight hW₁m (gibbsWeight_nonneg hq0) hW₂m
      (gibbsWeight_nonneg (tiltRef_nonneg hKc β hq0 hq1 r)) hC G
  set Zt := ∫ X, Real.exp (-F X) ∂Q with hZt
  have hexpi : Integrable (fun X => Real.exp (-F X)) Q := by
    obtain ⟨hm, B, -⟩ := hFbm
    refine Integrable.of_bound (hm.neg.exp.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [hF0 X]
  have hZpos : 0 < Zt := integral_exp_pos hexpi
  have hZle : Zt ≤ 1 := by
    calc Zt ≤ ∫ _X, (1 : ℝ) ∂Q := integral_mono hexpi (integrable_const 1) fun X => by
          rw [Real.exp_le_one_iff]; linarith [hF0 X]
      _ = 1 := by simp
  have hlogZ : Real.log Zt ≤ 0 := Real.log_nonpos hZpos.le hZle
  have hrw' : ∀ G : Config d N → ℝ,
      ∫ X, G X ∂P = ∫ X, Real.exp (-F X) / Zt * G X ∂Q := fun G => by
    rw [hrw G, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun X => by simp only; ring)
  -- the conjugated test
  set a : ι → ℝ := fun j => -(β / (4 * N)) * lam j with ha
  set e : ι → ℝ := fun j => N * ρ j with he
  set c : ℝ := -(Real.log Zt / 2) with hc
  have hGs := isSmoothTest_quad hs c a (fun _ => 1) e
  set G : Config d N → ℝ := fun X => c + ∑ j, a j * ((fun _ => (1 : ℝ)) j * featSum φ j X - e j) ^ 2
    with hGdef
  have hG : ∀ X, G X = -F X / 2 - Real.log Zt / 2 := fun X => by
    have h1 : ∑ j, a j * ((fun _ => (1 : ℝ)) j * featSum φ j X - e j) ^ 2 = -(F X) / 2 := by
      simp only [hFdef, tiltPot, ha, he, one_mul]
      rw [Finset.mul_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    show c + ∑ j, a j * ((fun _ => (1 : ℝ)) j * featSum φ j X - e j) ^ 2 = _
    rw [h1, hc]
    ring
  have hws := isSmoothTest_mul_exp hu hGs
  set w : Config d N → ℝ := fun X => u X * Real.exp (G X) with hwdef
  have hexpG : ∀ X, Real.exp (G X) ^ 2 = Real.exp (-F X) / Zt := fun X => by
    rw [← Real.exp_nat_mul, hG X]
    rw [show ((2 : ℕ) : ℝ) * (-F X / 2 - Real.log Zt / 2) = -F X - Real.log Zt by push_cast; ring,
      Real.exp_sub, Real.exp_log hZpos]
  have hw2 : ∀ X, w X ^ 2 = Real.exp (-F X) / Zt * u X ^ 2 := fun X => by
    simp only [hwdef]; rw [mul_pow, hexpG]; ring
  -- gradients
  set gG : Config d N → Cover d N := fun X =>
    ∑ j, (lam j * (-(β / (2 * N)) * (featSum φ j X - N * ρ j))) • labeledGradient _ (hs j) X
    with hgG
  have hgradG : ∀ X, labeledGradient G hGs X = gG X := fun X => by
    rw [labeledGradient_quad hs c a (fun _ => 1) e X]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [ha, he]
    field_simp
    ring
  set V : Config d N → Cover d N := fun X => labeledGradient u hu X + u X • gG X with hVdef
  have hgradw : ∀ X, ‖labeledGradient w hws X‖ ^ 2 = Real.exp (-F X) / Zt * ‖V X‖ ^ 2 :=
    fun X => by
      rw [labeledGradient_mul_exp hu hGs X, hgradG X, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, hexpG]
  have hgG_le : ∀ X, ‖gG X‖ ^ 2 ≤ β / 2 * L ^ 2 * F X := fun X => by
    have h := norm_sq_weighted_sum_le lam (fun j => -(β / (2 * N)) * (featSum φ j X - N * ρ j))
      hlam (fun j => labeledGradient _ (hs j) X) (by positivity) (hL X)
    refine h.trans (le_of_eq ?_)
    simp only [hFdef, tiltPot]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hV_le : ∀ X, ‖V X‖ ^ 2 ≤ (1 + η) * ‖labeledGradient u hu X‖ ^ 2 +
      (1 + η⁻¹) * (β / 2 * L ^ 2) * (u X ^ 2 * F X) := fun X => by
    refine (norm_add_sq_le_eta _ _ hη).trans ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have := mul_le_mul_of_nonneg_left (hgG_le X) (sq_nonneg (u X))
    have hη' : 0 ≤ 1 + η⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hη']
  -- bounded measurable pieces
  have hubm : BM u := bm_of_isSmoothTest hu
  have hu2 : BM (fun X => u X ^ 2) := bm_sq hubm
  have hulog : BM (fun X => u X ^ 2 * Real.log (u X ^ 2)) := bm_mul_log hubm
  have huF : BM (fun X => u X ^ 2 * F X) := hu2.mul hFbm
  have hgu : BM (fun X => ‖labeledGradient u hu X‖ ^ 2) := bm_normSq_labeledGradient hu
  have hVbm : BM (fun X => ‖V X‖ ^ 2) := by
    obtain ⟨Cu, hCu⟩ := exists_bound_labeledGradient hu
    obtain ⟨hum, Bu, hBu⟩ := hubm
    have hgGm : Measurable gG := by
      refine Finset.measurable_sum _ fun j _ => ?_
      exact ((measurable_const.mul (measurable_const.mul
        ((bm_featSum hφc j).1.sub measurable_const))).smul
        (measurable_labeledGradient (hs j)))
    refine ⟨((measurable_labeledGradient hu).add (hum.smul hgGm)).norm.pow_const 2, ?_⟩
    obtain ⟨hFm, BF, hBF⟩ := hFbm
    refine ⟨(1 + η) * Cu ^ 2 + (1 + η⁻¹) * (β / 2 * L ^ 2) * (Bu ^ 2 * BF), fun X => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (hV_le X).trans ?_
    have h1 : ‖labeledGradient u hu X‖ ^ 2 ≤ Cu ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hCu X) 2
    have h2 : u X ^ 2 * F X ≤ Bu ^ 2 * BF := by
      have hu' : u X ^ 2 ≤ Bu ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBu X) 2
      have hF' : F X ≤ BF := (le_abs_self _).trans (hBF X)
      exact mul_le_mul hu' hF' (hF0 X) ((sq_nonneg _).trans hu')
    have hη' : 0 ≤ 1 + η⁻¹ := by positivity
    have hβL : 0 ≤ β / 2 * L ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + η),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hη' hβL)]
  -- E1: masses
  have hE1 : ∫ X, w X ^ 2 ∂Q = ∫ X, u X ^ 2 ∂P := by
    rw [hrw' (fun X => u X ^ 2)]
    exact integral_congr_ae (ae_of_all _ fun X => hw2 X)
  -- E2: entropy integrand
  have hE2 : ∫ X, w X ^ 2 * Real.log (w X ^ 2) ∂Q =
      ∫ X, u X ^ 2 * Real.log (u X ^ 2) ∂P - ∫ X, u X ^ 2 * F X ∂P -
        Real.log Zt * ∫ X, u X ^ 2 ∂P := by
    have hpt : ∀ X, w X ^ 2 * Real.log (w X ^ 2) = Real.exp (-F X) / Zt *
        (u X ^ 2 * Real.log (u X ^ 2) - u X ^ 2 * F X - Real.log Zt * u X ^ 2) := fun X => by
      rw [hw2 X]
      by_cases hu0 : u X = 0
      · simp [hu0]
      · have h1 : u X ^ 2 ≠ 0 := pow_ne_zero 2 hu0
        rw [Real.log_mul (div_ne_zero (Real.exp_pos _).ne' hZpos.ne') h1,
          Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
        ring
    rw [integral_congr_ae (ae_of_all _ hpt), ← hrw', integral_sub, integral_sub,
      integral_const_mul]
    · exact hulog.integrable
    · exact huF.integrable
    · exact hulog.integrable.sub huF.integrable
    · exact hu2.integrable.const_mul _
  -- E4: energies
  have hE4 : ∫ X, ‖labeledGradient w hws X‖ ^ 2 ∂Q = ∫ X, ‖V X‖ ^ 2 ∂P := by
    rw [hrw' (fun X => ‖V X‖ ^ 2)]
    exact integral_congr_ae (ae_of_all _ fun X => hgradw X)
  -- E5: the assumed inequality for `w`
  have hwbm : BM w := bm_of_isSmoothTest hws
  obtain ⟨Bw, hBw⟩ := hwbm.2
  have hw2le : ∀ X, w X ^ 2 ≤ Bw ^ 2 := fun X => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBw X) 2
  have hE5 : entR Q (fun X => w X ^ 2) ≤
      A * ∫ X, ‖labeledGradient w hws X‖ ^ 2 ∂Q + D * ∫ X, w X ^ 2 ∂Q := by
    have h := hLSI w hws
    rw [entropyExt_eq_ofReal_entR Q (fun X => w X ^ 2) (hwbm.1.pow_const 2)
      (fun X => sq_nonneg _) hw2le] at h
    refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h
    exact add_nonneg (mul_nonneg hA (integral_nonneg fun X => sq_nonneg _))
      (mul_nonneg hD (integral_nonneg fun X => sq_nonneg _))
  -- E3: conjugation identity
  have hE3 : entR P (fun X => u X ^ 2) = entR Q (fun X => w X ^ 2) +
      ∫ X, u X ^ 2 * F X ∂P + Real.log Zt * ∫ X, u X ^ 2 ∂P := by
    unfold entR
    rw [hE2, hE1]
    ring
  -- assemble
  have hVint : ∫ X, ‖V X‖ ^ 2 ∂P ≤ (1 + η) * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂P +
      (1 + η⁻¹) * (β / 2 * L ^ 2) * ∫ X, u X ^ 2 * F X ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · exact integral_mono hVbm.integrable
        ((hgu.integrable.const_mul _).add (huF.integrable.const_mul _)) hV_le
    · exact hgu.integrable.const_mul _
    · exact huF.integrable.const_mul _
  have hu2P : 0 ≤ ∫ X, u X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  rw [hE3]
  rw [hE4, hE1] at hE5
  have hlz : Real.log Zt * ∫ X, u X ^ 2 ∂P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlogZ hu2P
  have hAV := mul_le_mul_of_nonneg_left hVint hA
  have hFP : 0 ≤ ∫ X, u X ^ 2 * F X ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (hF0 X)
  have key : A * ((1 + η⁻¹) * (β / 2 * L ^ 2) * ∫ X, u X ^ 2 * F X ∂P) =
      (1 + η⁻¹) * A * β * L ^ 2 / 2 * ∫ X, u X ^ 2 * F X ∂P := by ring
  nlinarith [key]

end UniformLSI.Lib.SmoothTransfer
