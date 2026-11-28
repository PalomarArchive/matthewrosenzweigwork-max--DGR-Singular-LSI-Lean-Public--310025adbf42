import RieszPoincare.Providers.WSLarge.Interfaces
import RieszPoincare.Providers.EuclidBulkCore.Basic
import RieszPoincare.Providers.EuclidCondVar.LocalCount
import RieszPoincare.Providers.BoundedProfile.FailingTest
import RieszPoincare.Providers.BoundedProfile.Converse
import RieszPoincare.Providers.TagEuclid.Marginal

/-!
# Assembly (L5) of `WSCenteredLargeNStmt` from the lane Props (E-39)

Source: L3700–L3710 and the last paragraph of the proof of `pr:euclidean-bulk` (L2499–L2511),
with `Ω = ℝ^d` (so no `P(Ω_N^N)` factor and no small-`N` branch: `WSCenteredLargeNStmt` only asks
for `N ≥ N₀`).

* `wsCondVarParam_of_lanes`: L3 (grid increments) + L4 (mobile blocks) give the parametric
  conditional-variance sum `WSCondVarParamStmt`.
* `fixedNCondVar_of_lanes`: its instance `J = 0`, `M₁ = n`, `Cr = 1` (every exterior of an
  `n`-configuration has these local bounds) is `FixedNCondVarStmt` (L3748–L3753).
* `wsCenteredLargeN_of_lanes`: for `N ≥ N₀`,
  `∫_{𝒜} |f - E[f|𝒜]|² dP = p Var_{P*} f ≤ p C_gap J(f) ≤ C_gap ∑_i E_P[1{Y adm} Z_Y Var_{ν_Y} f]
    ≤ C_gap ∑_i E_P[1{Y local bounds at h_N} Var_{ν_Y} f] ≤ C_gap C_cv ℰ_P(f)`,
  using `Z_Y ≤ 1` and the admissible local bounds (`EuclidCondVar.admissible_local_counts`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSLarge

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg admPi extAdm side gridLevel cfgEquiv
  measurable_ofCfg continuous_cfgOf setIntegral_centered_eq)
open RieszPoincare.Providers.WholeMain (wholeU)

variable {d : ℕ}

/-! ### Elementary bounds -/

/-- `σ = q dx` is a probability measure under the class normalisation `∫ e^b = 1`. -/
lemma bpRef_isProbability {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) :
    IsProbabilityMeasure (bpRef b) := by
  rw [bpRef_eq_referenceLaw]
  exact TagEuclid.referenceLaw_isProbability _ (fun x => (Real.exp_pos _).le) hint

/-- `U_{X,i} ≥ 0`. -/
lemma wsTagPot_nonneg {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β) (i : Fin N)
    (X : ParticleConfig d N) (z : OneParticle d) : 0 ≤ wsTagPot s bds β i X z :=
  mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg hbds (Real.rpow_nonneg (norm_nonneg _) _))

/-- `Z_{X,i} ≤ 1` (L2321: `1 ≥ Z_Y`). -/
lemma wsTagZ_le_one {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β)
    {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) (i : Fin N)
    (X : ParticleConfig d N) : wsTagZ s bds β b i X ≤ 1 := by
  have := bpRef_isProbability hint
  calc wsTagZ s bds β b i X ≤ ∫ _z, (1 : ℝ) ∂bpRef b :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)
          (integrable_const _) (Filter.Eventually.of_forall fun z =>
            Real.exp_le_one_iff.2 (by linarith [wsTagPot_nonneg (s := s) hbds hβ i X z]))
    _ = 1 := by simp

/-- At mesh `h = 1` (`J = 0`) every exterior of an `N`-configuration has `≤ N` sites per ball and
truncated row sum `≤ 1` (L3748–L3749: "for fixed `n` all exteriors have at most `n` sites in a
mesh ball and a bounded truncated row sum"). -/
lemma wsLocalBounds_zero {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (hN : 1 ≤ N) (i : Fin N)
    (X : ParticleConfig d N) : WSLocalBounds s 0 N 1 i X := by
  have hside : side 0 = 1 := by simp [side]
  refine ⟨fun x => (Finset.card_filter_le _ _).trans (by simp), fun x => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ l ∈ Finset.univ.erase i,
      (max ‖x - ParticlePosition X l‖ (side 0)) ^ (-s) ≤ 1 := fun l _ => by
    rw [hside]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith)
  have hsum : ∑ l ∈ Finset.univ.erase i, (max ‖x - ParticlePosition X l‖ (side 0)) ^ (-s) ≤ N :=
    calc _ ≤ ∑ _l ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) := by simp
      _ ≤ N := by exact_mod_cast (Finset.card_erase_le.trans (by simp))
  calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hNr.ne'

/-! ### L3 + L4: the parametric conditional-variance sum -/

/-- **Parametric conditional-variance sum** from the grid increments (L3) and the mobile blocks
(L4): `∑_i E_P[1{local bounds} Var_{ν_Y} f] ≤ C l^{-2} · C' l² ℰ_P(f)`. -/
theorem wsCondVarParam_of_lanes (h3 : WSGridIncrementsStmt) (h4 : WSMobileBlockStmt) :
    WSCondVarParamStmt := by
  intro d s bds hP B L C₁ κ α M₁ Cr
  obtain ⟨D, C4, hC4, h4'⟩ := h4 d s bds hP B L C₁ κ α M₁ Cr
  obtain ⟨C3, hC3, h3'⟩ := h3 d s bds hP B L C₁ κ α M₁ Cr D
  refine ⟨C3 * C4, mul_nonneg hC3 hC4, fun N hN J hJ β hβ hβB b hb F hF hFc => ?_⟩
  set l := side (J + D) with hl_def
  have hl : 0 < l := by simp only [hl_def, side]; positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (C3 * l⁻¹ ^ 2) with hc_def
  have hpt : ∀ (i : Fin N) (X : ParticleConfig d N),
      ENNReal.ofReal ({X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
          (wsTagVar s bds β b F i) X) ≤
        c * {X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
          (fun X => wsGridSum s bds β b F i X (J + D)) X := by
    intro i X
    by_cases hX : WSLocalBounds s J M₁ Cr i X
    · rw [Set.indicator_of_mem (show X ∈ {X | WSLocalBounds s J M₁ Cr i X} from hX),
        Set.indicator_of_mem (show X ∈ {X | WSLocalBounds s J M₁ Cr i X} from hX)]
      exact h3' N hN J hJ β hβ hβB b hb F hF hFc i X hX
    · rw [Set.indicator_of_notMem (show X ∉ {X | WSLocalBounds s J M₁ Cr i X} from hX),
        ENNReal.ofReal_zero]
      exact zero_le
  have hE0 : 0 ≤ PhysicalEnergy (bpLaw d N s bds β b) F := physicalEnergy_nonneg _ _
  calc ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal
          ({X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
            (wsTagVar s bds β b F i) X) ∂bpLaw d N s bds β b
      ≤ ∑ i : Fin N, ∫⁻ X, c * {X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
          (fun X => wsGridSum s bds β b F i X (J + D)) X ∂bpLaw d N s bds β b :=
        Finset.sum_le_sum fun i _ => lintegral_mono fun X => hpt i X
    _ = c * ∑ i : Fin N, ∫⁻ X, {X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
          (fun X => wsGridSum s bds β b F i X (J + D)) X ∂bpLaw d N s bds β b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * ENNReal.ofReal (C4 * l ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) F) :=
        mul_le_mul_right (h4' N hN J hJ β hβ hβB b hb F hF hFc) c
    _ = ENNReal.ofReal (C3 * C4 * PhysicalEnergy (bpLaw d N s bds β b) F) := by
        rw [hc_def, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **`FixedNCondVarStmt`** (L3748–L3753) from L3 and L4: the instance `J = 0` (`h = 1`),
`M₁ = n`, `Cr = 1` of the parametric conditional-variance sum. -/
theorem fixedNCondVar_of_lanes (h3 : WSGridIncrementsStmt) (h4 : WSMobileBlockStmt) :
    FixedNCondVarStmt := by
  intro d s bds hP B L C₁ κ α n hn
  have hs : 0 ≤ s := by
    obtain ⟨hd, hs2, -, -⟩ := hP
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C, hC, hcv⟩ := wsCondVarParam_of_lanes h3 h4 d s bds hP B L C₁ κ α n 1
  refine ⟨C, hC, fun β hβ hβB b hb f hf hfc => ?_⟩
  have h1 : ((2 : ℝ) ^ s) ^ (0 : ℕ) ≤ n := by
    rw [pow_zero]; exact_mod_cast (show 1 ≤ n by omega)
  refine le_trans (le_of_eq ?_) (hcv n hn 0 h1 β hβ hβB b hb f hf hfc)
  refine Finset.sum_congr rfl fun i _ => lintegral_congr fun X => ?_
  rw [Set.indicator_of_mem (show X ∈ {X | WSLocalBounds s 0 n 1 i X} from
    wsLocalBounds_zero hs (by omega) i X)]

/-! ### L5: the large-`N` centered bulk inequality -/

/-- **L5 assembly**: `WSCenteredLargeNStmt` from the four lanes. -/
theorem wsCenteredLargeN_of_lanes (h1 : WSReplacementGapStmt) (h2 : WSJComparisonStmt)
    (h3 : WSGridIncrementsStmt) (h4 : WSMobileBlockStmt) : WSCenteredLargeNStmt := by
  intro d s bds hP B L C₁ κ α
  have hP' := hP
  obtain ⟨hd, hs2, hsd, hbds⟩ := hP'
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hsu : s < wholeU d s := by simp only [wholeU]; linarith
  obtain ⟨K₁, M₀, hg⟩ := h1 d s bds hP B L C₁ κ α
  refine ⟨max K₁ 1, M₀, fun K hK M hM => ?_⟩
  have hKpos : 0 < K := zero_lt_one.trans_le ((le_max_right _ _).trans hK)
  obtain ⟨Cg, Ng, hCg, hgK⟩ := hg K ((le_max_left _ _).trans hK) M hM
  obtain ⟨Ml, Cr, hloc⟩ := EuclidCondVar.admissible_local_counts (d := d) hs hsu hKpos M
  obtain ⟨Ccv, hCcv, hcv⟩ := wsCondVarParam_of_lanes h3 h4 d s bds hP B L C₁ κ α Ml Cr
  refine ⟨Cg * Ccv, Ng, mul_nonneg hCg hCcv, fun N hN hN2 β hβ hβB b hb F hF hFc => ?_⟩
  have hint : ∫ x, Real.exp (b x) = 1 := hb.2.1.2.2.1
  have hPprob : IsProbabilityMeasure (bpLaw d N s bds β b) :=
    bpLaw_isProbability (by omega) hs (mul_nonneg (mul_nonneg hs.le hbds.le) hβ) hint
  set P := bpLaw d N s bds β b with hPdef
  set Pπ := wsPiLaw d N s bds β b with hPπdef
  have hPπ : IsProbabilityMeasure Pπ :=
    Measure.isProbabilityMeasure_map measurable_ofCfg.aemeasurable
  set u := wholeU d s with hu_def
  set A := admPi d N s K u M with hA_def
  set f : (Fin N → OneParticle d) → ℝ := F ∘ cfgOf with hfdef
  have hfm : Measurable f := (hF.continuous.comp continuous_cfgOf).measurable
  obtain ⟨cF, hcF⟩ := hF.continuous.bounded_above_of_compact_support hFc
  have hFb : ∃ c : ℝ, ∀ X, |F X| ≤ c := ⟨cF, fun X => by rw [← Real.norm_eq_abs]; exact hcF X⟩
  have hfb : ∃ c : ℝ, ∀ X, |f X| ≤ c := ⟨cF, fun X => by rw [← Real.norm_eq_abs]; exact hcF _⟩
  have hE : 0 ≤ PhysicalEnergy P F := physicalEnergy_nonneg _ _
  -- the left side on labelled positions
  have hpre : (cfgEquiv d N) ⁻¹' A = admissible d s K u M N := Set.ext fun _ => Iff.rfl
  have hPπe : Pπ = P.map (cfgEquiv d N) := rfl
  have hLHS : ∫ X in admissible d s K u M N,
        (F X - (∫ Y in admissible d s K u M N, F Y ∂P) / P.real (admissible d s K u M N)) ^ 2
          ∂P =
      ∫ Y in A, (f Y - (∫ Z in A, f Z ∂Pπ) / Pπ.real A) ^ 2 ∂Pπ := by
    have hreal : Pπ.real A = P.real (admissible d s K u M N) := by
      rw [hPπe, measureReal_def, measureReal_def, MeasurableEquiv.map_apply, hpre]
    rw [hreal, hPπe, setIntegral_map_equiv, setIntegral_map_equiv, hpre]
    rfl
  rw [hLHS, setIntegral_centered_eq Pπ A hfm]
  change Pπ.real A * Var[f; wsStarLaw d N s bds β K M b] ≤ _
  set p := Pπ.real A with hp_def
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hgap := hgK N hN β hβ hβB b hb f hfm hfb
  have hJ := h2 d s bds hP B L C₁ κ α K hKpos M N hN2 β hβ hβB b hb F hF.continuous.measurable hFb
  have hmid : ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal
        ({X : ParticleConfig d N | extAdm s K u M i (ofCfg X)}.indicator
          (fun X => wsTagZ s bds β b i X * wsTagVar s bds β b F i X) X) ∂P ≤
      ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal
        ({X : ParticleConfig d N | WSLocalBounds s (gridLevel s N) Ml Cr i X}.indicator
          (wsTagVar s bds β b F i) X) ∂P := by
    refine Finset.sum_le_sum fun i _ => lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
    by_cases hX : extAdm s K u M i (ofCfg X)
    · have hX' : WSLocalBounds s (gridLevel s N) Ml Cr i X := hloc N hN2 i (ofCfg X) hX
      rw [Set.indicator_of_mem (show X ∈ {X : ParticleConfig d N | extAdm s K u M i (ofCfg X)}
          from hX),
        Set.indicator_of_mem (show X ∈ {X | WSLocalBounds s (gridLevel s N) Ml Cr i X} from hX')]
      exact mul_le_of_le_one_left (variance_nonneg _ _) (wsTagZ_le_one hbds.le hβ hint i X)
    · rw [Set.indicator_of_notMem (show X ∉ {X : ParticleConfig d N | extAdm s K u M i (ofCfg X)}
          from hX)]
      exact Set.indicator_nonneg (fun X _ => variance_nonneg _ _) X
  have hcv1 := hcv N hN2 (gridLevel s N)
    (EuclidCondVar.two_rpow_pow_gridLevel_le hs (by omega)) β hβ hβB b hb F hF hFc
  have hpJ : p * wsReplJ d N s bds β K M b f ≤ Ccv * PhysicalEnergy P F := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCcv hE)]
    exact hJ.trans (hmid.trans hcv1)
  calc p * Var[f; wsStarLaw d N s bds β K M b]
      ≤ p * (Cg * wsReplJ d N s bds β K M b f) := mul_le_mul_of_nonneg_left hgap hp0
    _ = Cg * (p * wsReplJ d N s bds β K M b f) := by ring
    _ ≤ Cg * (Ccv * PhysicalEnergy P F) := mul_le_mul_of_nonneg_left hpJ hCg
    _ = Cg * Ccv * PhysicalEnergy P F := by ring

end RieszPoincare.Providers.WSLarge
