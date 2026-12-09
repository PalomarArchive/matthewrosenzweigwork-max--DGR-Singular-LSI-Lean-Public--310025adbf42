module

public import Mathlib
public import UniformLSI.Lib.Replace.SplitForm
public import UniformLSI.Lib.UpperLap.Main
public import UniformLSI.Lib.LSI.Haar

/-!
# The split source criterion (`prop:regular-source-criterion#split`)

If `G = G₁ + G₂` with `G₁` satisfying the split form bound (4.1) against `-ΔG + M m`, the one-site
law `ν = condRef b (G * η)` satisfies
`Ent_ν(f²) ≤ C ν|∇f|² + (b_hi / b_lo) ν((G₂ * η)(f - ν f)²)`,
with `C` depending only on the form constants and the bounds `η(𝕋^d) ≤ B`, `∫G ≤ G_m`,
`b_hi ≤ κ b_lo`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap
  UniformLSI.Lib.Regular

noncomputable section

section Compare

variable {Ω : Type*} [MeasurableSpace Ω] {ρ ν : Measure Ω}

theorem integral_le_smul_of_le {b : ℝ≥0} (h : ν ≤ b • ρ) {g : Ω → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g ρ) : ∫ x, g x ∂ν ≤ b * ∫ x, g x ∂ρ := by
  have h1 := integral_mono_measure h (ae_of_all _ hg0) (hg.smul_measure ENNReal.coe_ne_top)
  rw [show b • ρ = (b : ℝ≥0∞) • ρ from rfl] at h1
  rwa [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at h1

theorem smul_integral_le_of_smul_le {a : ℝ≥0} (h : a • ρ ≤ ν) {g : Ω → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g ν) : a * ∫ x, g x ∂ρ ≤ ∫ x, g x ∂ν := by
  have h1 := integral_mono_measure h (ae_of_all _ hg0) hg
  rw [show a • ρ = (a : ℝ≥0∞) • ρ from rfl] at h1
  rwa [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at h1

/-- The mean minimizes the quadratic deviation. -/
theorem integral_sub_mean_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) (t : ℝ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤ ∫ x, (f x - t) ^ 2 ∂μ := by
  set m := ∫ y, f y ∂μ with hm
  have hi : Integrable f μ := hf.integrable one_le_two
  have h1 : Integrable (fun x => (f x - m) ^ 2) μ := (hf.sub (memLp_const m)).integrable_sq
  have e : ∫ x, (f x - t) ^ 2 ∂μ = ∫ x, (f x - m) ^ 2 ∂μ + (m - t) ^ 2 := by
    have : ∀ x, (f x - t) ^ 2 = (f x - m) ^ 2 + (2 * (m - t) * f x + (t ^ 2 - m ^ 2)) :=
      fun x => by ring
    have i2 : Integrable (fun x => 2 * (m - t) * f x + (t ^ 2 - m ^ 2)) μ :=
      (hi.const_mul _).add (integrable_const _)
    simp_rw [this]
    rw [integral_add h1 i2,
      integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      ← hm]
    simp only [probReal_univ, one_smul]
    ring
  rw [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Compare

variable {d : ℕ}

theorem bddMeas_integrable {F : Config d 1 → ℝ} (hF : BddMeas F)
    (μ : Measure (Config d 1)) [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨C, _, hC⟩ := exists_bound_bddMeas hF
  exact Integrable.of_bound hF.1.aestronglyMeasurable C
    (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hC X)

/-- **`prop:regular-source-criterion#split`** (positive heat): for a smooth kernel
`G = G₁ + G₂` (standing for `G_ε`, `ε > 0`) with `G₁, G₂ ≥ 0` measurable, `∫ G ≤ Gm`,
`μ = -ΔG + M m ≥ 0` and `G₁` satisfying (4.1) against `μ`, the law `ν ∝ b e^{-G * η} m` with
`0 < b₋ ≤ b ≤ b₊`, `b₊ ≤ κ b₋`, and point charges `η` of mass at most `B` satisfies
`Ent_ν(f²) ≤ C ν|∇f|² + (b₊/b₋) ν(U₂ (f - ν f)²)`, `U₂ = G₂ * η`, with `C` depending only on
`d, B, Gm, M, A, θ, C₀, κ`. -/
theorem split_source_lsi (d : ℕ) {M A θ C₀ : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (hC₀ : 0 ≤ C₀) (B Gm κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G G₁ G₂ : Torus d → ℝ),
      IsSmoothTest (fun Y : Config d 1 => G (Y 0)) → Measurable G₁ → Measurable G₂ →
      (∀ x, 0 ≤ G₁ x) → (∀ x, 0 ≤ G₂ x) → (∀ x, G x = G₁ x + G₂ x) →
      ∫ x, G x ∂torusHaar d ≤ Gm →
      (∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
        ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ M * ∫ X, φ X ∂configHaar d 1) →
      SplitSourceForm G₁ G M A θ C₀ →
      ∀ {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d), (∑ l, (γ l : ℝ)) ≤ B →
      ∀ (b : Torus d → ℝ) (blo bhi : ℝ), Measurable b → 0 < blo →
        (∀ z, blo ≤ b z ∧ b z ≤ bhi) → bhi ≤ κ * blo →
      ∀ [IsProbabilityMeasure (condRef b (pointPot G γ pin))]
        (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
        entropyExt (condRef b (pointPot G γ pin)) (fun X => (f X ^ 2).toNNReal)
            ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
          ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂condRef b (pointPot G γ pin) +
            bhi / blo * ∫ X, pointPot G₂ γ pin (X 0) *
              (f X - ∫ Y, f Y ∂condRef b (pointPot G γ pin)) ^ 2
                ∂condRef b (pointPot G γ pin)) := by
  obtain ⟨CH, hCH, hLSI⟩ := LSI.lsi_configHaar
  have hB'0 : 0 ≤ max B 0 := le_max_right _ _
  obtain ⟨C0, hC00, hPI⟩ :=
    torus_upper_laplacian_pi d 1 (max B 0 * max Gm 0) (max B 0 * M)
  have hκ'0 : 0 ≤ max κ 0 := le_max_right _ _
  obtain ⟨D, hD⟩ : ∃ D, D = CH + max B 0 * A + 2 * θ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = D * (max B 0 * M) / 2 + max B 0 * C₀ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨max κ 0 * D + (max κ 0 * E + 2) * max κ 0 * C0, by positivity, ?_⟩
  intro G G₁ G₂ hG hG₁m hG₂m hG₁0 hG₂0 hsum hGint hμ hF ι _ γ pin hγB b blo bhi hbm hblo hbb
    hκb hν f hf
  set B' := max B 0 with hB'
  set κ' := max κ 0 with hκ'
  set U := pointPot G γ pin with hU
  set V : Config d 1 → ℝ := fun X => U (X 0) with hV
  have hVs : IsSmoothTest V := isSmoothTest_pointPot hG γ pin
  have hG0 : ∀ x, 0 ≤ G x := fun x => by rw [hsum]; exact add_nonneg (hG₁0 x) (hG₂0 x)
  have hU0 : ∀ z, 0 ≤ U z := pointPot_nonneg hG0 γ pin
  have hV0 : ∀ X, 0 ≤ V X := fun X => hU0 _
  set Γ := ∑ l, (γ l : ℝ) with hΓ
  have hΓB : Γ ≤ B' := hγB.trans (le_max_left _ _)
  have hVL : ∀ X, covLap V X ≤ B' * M := fun X =>
    (covLap_pointPot_le hG hμ γ pin X).trans (mul_le_mul_of_nonneg_right hΓB hM)
  have bLV : BddMeas (covLap V) := BddMeas.of_liftCont (liftCont_covLap hVs)
  -- the form bound with constants uniform in `Γ ≤ B'`
  have hFB : ∀ (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ),
      ∫ X, V X * ψ X ^ 2 ∂configHaar d 1 ≤
        B' * A * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
        θ * ∫ X, (B' * M - covLap V X) * ψ X ^ 2 ∂configHaar d 1 +
        B' * C₀ * ∫ X, ψ X ^ 2 ∂configHaar d 1 +
        ∫ X, pointPot G₂ γ pin (X 0) * ψ X ^ 2 ∂configHaar d 1 := by
    intro ψ hψ
    have h := split_fb hG hG₁m hG₂m hG₁0 hG₂0 hsum hF γ pin ψ hψ
    have hE0 : 0 ≤ ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 :=
      integral_nonneg fun _ => sq_nonneg _
    have hQ0 : 0 ≤ ∫ X, ψ X ^ 2 ∂configHaar d 1 := integral_nonneg fun _ => sq_nonneg _
    have b2 : BddMeas (fun X => ψ X ^ 2) := bddMeas_of_isSmoothTest (Seeds.isSmoothTest_sq hψ)
    have hmono : ∫ X, (Γ * M - covLap V X) * ψ X ^ 2 ∂configHaar d 1 ≤
        ∫ X, (B' * M - covLap V X) * ψ X ^ 2 ∂configHaar d 1 :=
      integral_mono (((BddMeas.const _).sub bLV).mul b2).integrable
        (((BddMeas.const _).sub bLV).mul b2).integrable fun X =>
          mul_le_mul_of_nonneg_right
            (sub_le_sub_right (mul_le_mul_of_nonneg_right hΓB hM) _) (sq_nonneg _)
    have t1 := mul_le_mul_of_nonneg_left hmono hθ
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓB hA) hE0
    have t3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓB hC₀) hQ0
    linarith
  -- the Poincaré inequality for `ρ_V`
  have hGmeas : Measurable G := (measurable_of_isSmoothTest hG).comp
    (measurable_pi_iff.2 fun _ => measurable_id : Measurable fun x : Torus d => fun _ : Fin 1 => x)
  obtain ⟨CG, hCG⟩ := exists_bound_of_isSmoothTest hG
  have hGi : Integrable G (torusHaar d) :=
    Integrable.of_bound hGmeas.aestronglyMeasurable CG
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCG (fun _ => x))
  have hVint : ∫ X, V X ∂configHaar d 1 ≤ B' * max Gm 0 := by
    rw [hV, hU, integral_pointPot hGi]
    exact mul_le_mul hΓB (hGint.trans (le_max_left _ _)) (integral_nonneg hG0) hB'0
  have hPIf := hPI V hVs hV0 hVint hVL f hf
  -- the reference laws
  have hρP := torusGroundRef_isProbability hVs
  set ρ := torusGroundRef V with hρ
  set ν := condRef b U with hνdef
  have hZ := torusGroundZ_pos hVs
  set Z := torusGroundZ V
  have hVm : Measurable V := measurable_of_isSmoothTest hVs
  have hZq : 0 < condZ b U := (weight_facts (V := U) hVm hU0 hbm hblo hbb).2.2
  set Zq := condZ b U
  have hbhi : 0 < bhi := hblo.trans_le ((hbb 0).1.trans (hbb 0).2)
  set kb : ℝ≥0 := ⟨bhi * Z / Zq, by positivity⟩ with hkb
  set ka : ℝ≥0 := ⟨blo * Z / Zq, by positivity⟩ with hka
  have hdens : ∀ (r : ℝ≥0), (r : ℝ≥0∞) • ρ = (configHaar d 1).withDensity
      (fun X => ENNReal.ofReal ((r : ℝ) * (Real.exp (-V X) / Z))) := by
    intro r
    rw [hρ, torusGroundRef, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
    congr 1
    funext X
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]
  have hb' : ν ≤ kb • ρ := by
    rw [show kb • ρ = (kb : ℝ≥0∞) • ρ from rfl, hdens, hνdef, condRef]
    refine withDensity_mono (Eventually.of_forall fun X => ENNReal.ofReal_le_ofReal ?_)
    show b (X 0) * Real.exp (-U (X 0)) / Zq ≤ bhi * Z / Zq * (Real.exp (-U (X 0)) / Z)
    rw [show bhi * Z / Zq * (Real.exp (-U (X 0)) / Z) = bhi * Real.exp (-U (X 0)) / Zq by
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbb _).2 (Real.exp_pos _).le)
      hZq.le
  have ha' : ka • ρ ≤ ν := by
    rw [show ka • ρ = (ka : ℝ≥0∞) • ρ from rfl, hdens, hνdef, condRef]
    refine withDensity_mono (Eventually.of_forall fun X => ENNReal.ofReal_le_ofReal ?_)
    show blo * Z / Zq * (Real.exp (-U (X 0)) / Z) ≤ b (X 0) * Real.exp (-U (X 0)) / Zq
    rw [show blo * Z / Zq * (Real.exp (-U (X 0)) / Z) = blo * Real.exp (-U (X 0)) / Zq by
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbb _).1 (Real.exp_pos _).le)
      hZq.le
  set k := bhi / blo with hk
  have hk0 : 0 ≤ k := div_nonneg (hblo.le.trans ((hbb 0).1.trans (hbb 0).2)) hblo.le
  have hkκ : k ≤ κ' := ((div_le_iff₀ hblo).2 hκb).trans (le_max_left _ _)
  have hba : (kb : ℝ) = k * ka := by
    show bhi * Z / Zq = bhi / blo * (blo * Z / Zq)
    field_simp
  -- Rothaus and the ground-state bound for `w = f - ν f`
  have hfm := measurable_of_isSmoothTest hf
  set c := ∫ X, f X ∂ν with hc
  have hw := Completion.isSmoothTest_sub_const hf c
  have hwm := measurable_of_isSmoothTest hw
  have hent := ent_le_of_le_smul ha' hb' hwm
  have hgd := ground_defective_split hCH (fun f hf => hLSI f hf) hVs hV0 (mul_nonneg hB'0 hA)
    hθ hVL hFB (fun X => f X - c) hw
  rw [← hD, ← hE] at hgd
  have h1 := memLp_two_of_isSmoothTest hf ν
  have hR := GroundState.rothaus h1
  set Wν := ∫ X, (f X - c) ^ 2 ∂ν with hWν
  have hvar : evariance f ν = ENNReal.ofReal Wν := by
    rw [← ofReal_variance h1, variance_eq_integral h1.aestronglyMeasurable.aemeasurable]
  rw [hvar] at hR
  -- bounded integrands
  have bf : BddMeas f := bddMeas_of_isSmoothTest hf
  have bw : BddMeas (fun X => (f X - c) ^ 2) := (bf.sub (BddMeas.const c)).pow 2
  have bg : BddMeas (fun X => ‖labeledGradient f hf X‖ ^ 2) :=
    BddMeas.of_liftCont ((liftCont_norm_labeledGradient hf).pow 2)
  have hG₂B : ∀ x, G₂ x ≤ G x := fun x => by rw [hsum]; linarith [hG₁0 x]
  have bV₂ : BddMeas (fun X : Config d 1 => pointPot G₂ γ pin (X 0)) := by
    refine ⟨(measurable_pointPot hG₂m γ pin).comp (measurable_pi_apply 0), Γ * CG, fun X => ?_⟩
    rw [abs_of_nonneg (pointPot_nonneg hG₂0 γ pin _)]
    unfold pointPot
    rw [hΓ, Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      ((hG₂B _).trans ((le_abs_self _).trans (hCG (fun _ => _)))) (NNReal.coe_nonneg _)
  have bR : BddMeas (fun X => pointPot G₂ γ pin (X 0) * (f X - c) ^ 2) := bV₂.mul bw
  have hR0 : ∀ X : Config d 1, 0 ≤ pointPot G₂ γ pin (X 0) * (f X - c) ^ 2 := fun X =>
    mul_nonneg (pointPot_nonneg hG₂0 γ pin _) (sq_nonneg _)
  -- comparison of the energies
  set Gν := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂ν with hGν
  set Gρ := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂ρ with hGρ
  set Wρ := ∫ X, (f X - c) ^ 2 ∂ρ with hWρ
  set Rν := ∫ X, pointPot G₂ γ pin (X 0) * (f X - c) ^ 2 ∂ν with hRν
  set Rρ := ∫ X, pointPot G₂ γ pin (X 0) * (f X - c) ^ 2 ∂ρ with hRρ
  have hGν0 : 0 ≤ Gν := integral_nonneg fun _ => sq_nonneg _
  have hWν0 : 0 ≤ Wν := integral_nonneg fun _ => sq_nonneg _
  have haG : (ka : ℝ) * Gρ ≤ Gν :=
    smul_integral_le_of_smul_le ha' (fun _ => sq_nonneg _) (bddMeas_integrable bg ν)
  have haW : (ka : ℝ) * Wρ ≤ Wν :=
    smul_integral_le_of_smul_le ha' (fun _ => sq_nonneg _) (bddMeas_integrable bw ν)
  have haR : (ka : ℝ) * Rρ ≤ Rν :=
    smul_integral_le_of_smul_le ha' hR0 (bddMeas_integrable bR ν)
  have hWP : Wν ≤ k * C0 * Gν := by
    have s1 : Wν ≤ ∫ X, (f X - ∫ Y, f Y ∂ρ) ^ 2 ∂ν := integral_sub_mean_sq_le h1 _
    have s2 : ∫ X, (f X - ∫ Y, f Y ∂ρ) ^ 2 ∂ν ≤ kb * ∫ X, (f X - ∫ Y, f Y ∂ρ) ^ 2 ∂ρ :=
      integral_le_smul_of_le hb' (fun _ => sq_nonneg _)
        (bddMeas_integrable ((bf.sub (BddMeas.const _)).pow 2) ρ)
    have s3 := mul_le_mul_of_nonneg_left hPIf (NNReal.coe_nonneg kb)
    have s4 : (kb : ℝ) * (C0 * Gρ) ≤ k * C0 * Gν := by
      rw [hba, show k * ka * (C0 * Gρ) = k * C0 * (ka * Gρ) by ring]
      exact mul_le_mul_of_nonneg_left haG (mul_nonneg hk0 hC00)
    linarith
  have hgw : ∫ X, ‖labeledGradient (fun X => f X - c) hw X‖ ^ 2 ∂ρ = Gρ := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [Completion.labeledGradient_sub_const hf c X]
  have hRρ' : ∫ X, (f X - c) ^ 2 * pointPot G₂ γ pin (X 0) ∂ρ = Rρ :=
    integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _)
  rw [hgw, hRρ'] at hgd
  have hGρ0 : 0 ≤ Gρ := integral_nonneg fun _ => sq_nonneg _
  have hWρ0 : 0 ≤ Wρ := integral_nonneg fun _ => sq_nonneg _
  have hRρ0 : 0 ≤ Rρ := integral_nonneg hR0
  -- the final arithmetic
  have harith : (kb : ℝ) * (D * Gρ + E * Wρ + Rρ) + 2 * Wν ≤
      (κ' * D + (κ' * E + 2) * κ' * C0) * Gν + k * Rν := by
    rw [hba, show k * ka * (D * Gρ + E * Wρ + Rρ) =
      k * (D * (ka * Gρ) + E * (ka * Wρ) + ka * Rρ) by ring]
    have s2 : D * (ka * Gρ) + E * (ka * Wρ) + ka * Rρ ≤ D * Gν + E * Wν + Rν :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left haG hD0)
        (mul_le_mul_of_nonneg_left haW hE0)) haR
    have s3 := mul_le_mul_of_nonneg_left s2 hk0
    have s4 : (k * E + 2) * Wν ≤ (k * E + 2) * (k * C0 * Gν) :=
      mul_le_mul_of_nonneg_left hWP (by positivity)
    have s5 : k * D * Gν ≤ κ' * D * Gν :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkκ hD0) hGν0
    have s6 : (k * E + 2) * k ≤ (κ' * E + 2) * κ' :=
      mul_le_mul (by nlinarith) hkκ hk0 (by positivity)
    have s7 := mul_le_mul_of_nonneg_right s6 (mul_nonneg hC00 hGν0)
    linarith
  calc entropyExt ν (fun X => (f X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable
      ≤ entropyExt ν (fun x => ((f x - ∫ y, f y ∂ν) ^ 2).toNNReal)
          ((h1.aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).real_toNNReal +
          2 * ENNReal.ofReal Wν := hR
    _ ≤ (kb : ℝ≥0∞) * ENNReal.ofReal (D * Gρ + E * Wρ + Rρ) + ENNReal.ofReal (2 * Wν) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        exact add_le_add (hent.trans (by gcongr)) le_rfl
    _ = ENNReal.ofReal ((kb : ℝ) * (D * Gρ + E * Wρ + Rρ) + 2 * Wν) := by
        rw [ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg _) (add_nonneg (add_nonneg
          (mul_nonneg hD0 hGρ0) (mul_nonneg hE0 hWρ0)) hRρ0)) (mul_nonneg zero_le_two hWν0),
          ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := ENNReal.ofReal_le_ofReal harith

end

end UniformLSI.Lib.Replace

end
