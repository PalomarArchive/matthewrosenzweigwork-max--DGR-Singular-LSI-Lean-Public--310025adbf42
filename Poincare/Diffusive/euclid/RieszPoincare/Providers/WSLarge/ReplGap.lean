import RieszPoincare.Providers.WSLarge.Interfaces
import RieszPoincare.Providers.EuclidReplGap.Gap
import RieszPoincare.Providers.BoundedProfile.Converse
import RieszPoincare.Providers.BoundedProfile.FailingTest

/-!
# L1: the replacement gap on all of `ℝ^d` (E-39)

Source: L3683–L3687 ("Use the proof of `pr:euclidean-bulk` with `Ω = ℝ^d` and `σ = q dx`. The
common density bound gives the same uniform row integral for the Riesz kernel and the same Mayer
remainder") and `pr:euclidean-bulk#replacement-gap`, L2407–L2430.

`wsReplacementGap : WSReplacementGapStmt`.  The generic core `EuclidReplGap.Core.eu_gap_core`
(abstract `σ`: probability, `σ ≤ Q dx`, `aG` positive semidefinite on `L²(σ)`) is used as is with
`σ = bpRef b = e^b dx` and `Q = densityBound d L` (`#density-sup-bound`, `exp_le_densityBound`);
positive semidefiniteness is `EuclidKernelPSD.riesz_kernel_psd_L2`.


of `wsReplacementGap` are adapted from `RieszPoincare/Providers/EuclidReplGap/Gap.lean`
(sha256 `e7bda3c038cccd1a1bb7105a1fc8df4d52e0466610b90739524636733f4dcaf1`, identical in
`frozen/euclid`), declarations `starLaw_eq_Pstar`, `replJ_eq_form`, `replacementGap`.
Substitutions: `bulkSigma d N q ↦ bpRef b`; `cubeLaw ↦ wsPiLaw` (Gibbs form from
`EuclidBulkCore.piLaw_eq_withDensity` via `bpRef_eq_referenceLaw`, instead of `cubeLaw_eq_smul`);
`starLaw ↦ wsStarLaw`; `replJ ↦ wsReplJ`; `q ↦ e^b`, `b ↦ bds`, `u ↦ wholeU d s`;
`Q = max qh 0 / m ↦ densityBound d L`; `sigDens ↦ e^b`; the family hypotheses
`BulkSetting`/`BulkReferenceFamily` ↦ `BPParams` and `SmoothBPClass`.
-/

set_option autoImplicit false

open MeasureTheory Set Finset ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.WSLarge

open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.EuclidReplGap
open RieszPoincare.Providers.EuclidBulk (dyadicIndex bulkCap refLaw)
open RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.EuclidBulkCore (euG gridLevel admPi insRate euAdm cfgOf ofCfg
  measurableSet_admPi measurable_gasW' piLaw piLaw_eq_withDensity measurable_ofCfg)
open RieszPoincare.Providers.WholeMain (wholeU)

attribute [local instance] occDec

variable {d N : ℕ}

/-! ### One-body facts for `σ = e^b dx` -/

/-- `σ = e^b dx` as a density measure (class normalisation `∫ e^b = 1`). -/
lemma bpRef_eq_dens {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) :
    bpRef b = volume.withDensity fun x => ENNReal.ofReal (Real.exp (b x)) := by
  unfold bpRef ReferenceLaw ReferencePartition
  simp [hint]

lemma bpRef_isProb {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) :
    IsProbabilityMeasure (bpRef b) := by
  rw [bpRef_eq_referenceLaw]
  exact TagEuclid.referenceLaw_isProbability _ (fun x => (Real.exp_pos _).le) hint

/-- `P` on labelled positions is `Z^{-1} gasW · σ^{⊗N}`, `σ = bpRef b`. -/
lemma wsPiLaw_eq_withDensity (hd : 1 ≤ d) {s bds β : ℝ} (hs : 0 < s) (hbds : 0 < bds)
    (hβ : 0 ≤ β) {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) :
    ∃ κ : ℝ≥0∞, κ ≠ ∞ ∧ wsPiLaw d N s bds β b =
      κ • (Measure.pi fun _ : Fin N => bpRef b).withDensity
        (TagEuclid.gasW (TagEuclid.rieszG s bds) (β / N)) := by
  have h1 : wsPiLaw d N s bds β b = piLaw d N s bds β (fun x => Real.exp (b x)) := by
    show (GibbsLaw (N := N) (bpRef b) s (s * bds * β) 0).map ofCfg = _
    rw [bpRef_eq_referenceLaw]
    rfl
  have h2 := piLaw_eq_withDensity (N := N) hd hs hbds hβ (q := fun x => Real.exp (b x))
    (fun x => (Real.exp_pos _).le) hint
  have hσ : refLaw (fun x => Real.exp (b x)) = bpRef b := (bpRef_eq_referenceLaw b).symm
  set Z := GibbsPartition (N := N) (bpRef b) s (s * bds * β) 0
  have h3 : wsPiLaw d N s bds β b = (Measure.pi fun _ : Fin N => bpRef b).withDensity fun Y =>
      ENNReal.ofReal Z⁻¹ * TagEuclid.gasW (TagEuclid.rieszG s bds) (β / N) Y := by
    rw [h1, h2, hσ]
  refine ⟨ENNReal.ofReal Z⁻¹, ENNReal.ofReal_ne_top, ?_⟩
  rw [h3]
  have hfun : (fun Y => ENNReal.ofReal Z⁻¹ * TagEuclid.gasW (TagEuclid.rieszG s bds) (β / N) Y) =
      ENNReal.ofReal Z⁻¹ • TagEuclid.gasW (TagEuclid.rieszG (d := d) s bds) (β / N) (n := N) := rfl
  rw [hfun, withDensity_smul _ (measurable_gasW' s bds _)]

/-! ### Bridges (copy-adapted from `EuclidReplGap/Gap.lean`) -/

/-- **`P*` in Gibbs form**: `P* = P(· | 𝒜_N) = c e^{-aE} 1{adm} σ^{⊗N}` for some `c > 0`
(adapted from `EuclidReplGap.starLaw_eq_Pstar`). -/
lemma wsStarLaw_eq_Pstar (hd : 1 ≤ d) (hN : 1 ≤ N) {s bds β K : ℝ} {M : ℕ} (hs : 0 < s)
    (hbds : 0 < bds) (hβ : 0 ≤ β) {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1)
    (hA : wsPiLaw d N s bds β b (admPi d N s K (wholeU d s) M) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ wsStarLaw d N s bds β K M b =
      Pstar (bpRef b) fun X => c * gibbsRho (euG s bds) (β / N)
        (eadm d s K (wholeU d s) M N) X := by
  obtain ⟨κ, hκtop, hκ⟩ := wsPiLaw_eq_withDensity (N := N) hd hs hbds hβ hint
  set u := wholeU d s
  set W := (Measure.pi fun _ : Fin N => bpRef b).withDensity
    (TagEuclid.gasW (TagEuclid.rieszG s bds) (β / N)) with hW
  set A := admPi d N s K u M with hAdef
  have hAm : MeasurableSet A := measurableSet_admPi s K u M
  have hWA : W A ≠ 0 := by
    intro h; apply hA; rw [hκ, Measure.smul_apply, h, smul_zero]
  have hκ0 : κ ≠ 0 := by
    intro h; apply hA; simp [hκ, h]
  have hPπ : IsFiniteMeasure (wsPiLaw d N s bds β b) := by
    have := bpLaw_isProbability_aux (N := N) hd hs hbds hβ hint
    unfold wsPiLaw; infer_instance
  set C := (wsPiLaw d N s bds β b A)⁻¹ * κ with hCdef
  have hCtop : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA) hκtop
  have hC0 : C ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hκ0
  refine ⟨C.toReal, ENNReal.toReal_pos hC0 hCtop, ?_⟩
  have hgm : Measurable (A.indicator (TagEuclid.gasW (TagEuclid.rieszG (d := d) s bds) (β / N)
      (n := N))) := (measurable_gasW' s bds _).indicator hAm
  have h1 : wsStarLaw d N s bds β K M b = (Measure.pi fun _ : Fin N => bpRef b).withDensity
      (C • A.indicator (TagEuclid.gasW (TagEuclid.rieszG s bds) (β / N))) := by
    rw [withDensity_smul C hgm, withDensity_indicator hAm, ← restrict_withDensity hAm, ← hW,
      wsStarLaw, ProbabilityTheory.cond, ← hAdef,
      show (wsPiLaw d N s bds β b).restrict A = κ • W.restrict A by
        rw [hκ, Measure.restrict_smul], smul_smul]
  rw [h1, Pstar]
  congr 1
  funext X
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hX : X ∈ A
  · have hX' : eadm d s K u M N N X := (eadm_iff hs K u M hN X).2 hX
    rw [Set.indicator_of_mem hX, gibbsRho, if_pos hX', mul_one,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCtop, TagEuclid.gasW,
      pairEnergy_eq_pairSum _ (euG_symm s bds), neg_mul]
    rfl
  · have hX' : ¬ eadm d s K u M N N X := fun h => hX ((eadm_iff hs K u M hN X).1 h)
    rw [Set.indicator_of_notMem hX, gibbsRho, if_neg hX', mul_zero, mul_zero, mul_zero,
      ENNReal.ofReal_zero]
where
  bpLaw_isProbability_aux {N : ℕ} (hd : 1 ≤ d) {s bds β : ℝ} (hs : 0 < s) (hbds : 0 < bds)
      (hβ : 0 ≤ β) {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) :
      IsProbabilityMeasure (bpLaw d N s bds β b) :=
    bpLaw_isProbability (by omega) hs (mul_nonneg (mul_nonneg hs.le hbds.le) hβ) hint

/-- **`J(f)` as the Dirichlet form** `∑_i ½ ∫ ρ b (f(X^{i→z}) - f(X))² d(σ^{⊗N} ⊗ σ)`
(adapted from `EuclidReplGap.replJ_eq_form`). -/
lemma wsReplJ_eq_form (hN : 1 ≤ N) {s bds β K : ℝ} {M : ℕ} (hs : 0 < s) (hbds : 0 ≤ bds)
    (hβ : 0 ≤ β) {b : OneParticle d → ℝ} [IsProbabilityMeasure (bpRef b)]
    (c : ℝ) (hc : 0 < c)
    (hstar : wsStarLaw d N s bds β K M b =
      Pstar (bpRef b) fun X => c * gibbsRho (euG s bds) (β / N) (eadm d s K (wholeU d s) M N) X)
    (f : (Fin N → OneParticle d) → ℝ) (hfm : Measurable f) (C : ℝ) (hC : ∀ X, |f X| ≤ C) :
    wsReplJ d N s bds β K M b f =
      ∑ i, (1 / 2) * ∫ p, (c * gibbsRho (euG s bds) (β / N) (eadm d s K (wholeU d s) M N) p.1) *
        gibbsB (euG s bds) (β / N) (eadm d s K (wholeU d s) M N) p *
          (f (Function.update p.1 i p.2) - f p.1) ^ 2
        ∂((Measure.pi fun _ : Fin N => bpRef b).prod (bpRef b)) := by
  set u := wholeU d s
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ β / N := div_nonneg hβ hNr.le
  have hadm : ∀ n, MeasurableSet {Y : Fin n → OneParticle d | eadm d s K u M N n Y} :=
    fun n => measurableSet_eadm s K u M N n
  have hGm := measurable_euG (d := d) s bds
  have hρm := measurable_gibbsRho (euG s bds) (β / N) (eadm d s K u M N) hGm hadm c (N := N)
  have hbm := measurable_gibbsB (euG s bds) (β / N) (eadm d s K u M N) hGm hadm (N := N)
  have hρ0 : ∀ X : Fin N → OneParticle d,
      0 ≤ c * gibbsRho (euG s bds) (β / N) (eadm d s K u M N) X :=
    fun X => gibbsRho_nonneg _ _ _ c hc.le X
  have hb0 := gibbsB_nonneg (euG s bds) (β / N) (eadm d s K u M N) (N := N)
  have hb1 : ∀ p : (Fin N → OneParticle d) × OneParticle d,
      gibbsB (euG s bds) (β / N) (eadm d s K u M N) p ≤ 1 :=
    fun p => gibbsB_le_one _ _ _ ha (fun x y => euG_nonneg hbds x y) p
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 0))
  rw [wsReplJ, hstar]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hupd : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      f (Function.update p.1 i p.2) := hfm.comp (measurable_exch i).fst
  have hint : Integrable (fun p : (Fin N → OneParticle d) × OneParticle d =>
      (c * gibbsRho (euG s bds) (β / N) (eadm d s K u M N) p.1) *
        gibbsB (euG s bds) (β / N) (eadm d s K u M N) p *
          (f (Function.update p.1 i p.2) - f p.1) ^ 2)
      ((Measure.pi fun _ : Fin N => bpRef b).prod (bpRef b)) := by
    refine Integrable.of_bound ((((hρm.comp measurable_fst).mul hbm).mul
      ((hupd.sub (hfm.comp measurable_fst)).pow_const 2))).aestronglyMeasurable
      (c * (2 * C) ^ 2) (Eventually.of_forall fun p => ?_)
    have h1 : c * gibbsRho (euG s bds) (β / N) (eadm d s K u M N) p.1 ≤ c := by
      have := mul_le_mul_of_nonneg_left (gibbsRho_le_one (s := s) hbds ha K u M p.1) hc.le
      rwa [mul_one] at this
    have h2 : (f (Function.update p.1 i p.2) - f p.1) ^ 2 ≤ (2 * C) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := abs_sub (f (Function.update p.1 i p.2)) (f p.1)
      linarith [hC (Function.update p.1 i p.2), hC p.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (sq_nonneg _))]
    calc _ ≤ c * 1 * (2 * C) ^ 2 :=
          mul_le_mul (mul_le_mul h1 (hb1 p) (hb0 p) hc.le) h2 (sq_nonneg _) (by positivity)
      _ = c * (2 * C) ^ 2 := by ring
  have hP : ∀ G : (Fin N → OneParticle d) → ℝ,
      ∫ X, G X ∂(Pstar (bpRef b) fun X =>
        c * gibbsRho (euG s bds) (β / N) (eadm d s K u M N) X) =
      ∫ X, (c * gibbsRho (euG s bds) (β / N) (eadm d s K u M N) X) * G X
        ∂(Measure.pi fun _ : Fin N => bpRef b) := fun G =>
    integral_withDensity_ofReal _ hρm hρ0 G
  rw [hP, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [insRate_eq hN hs X z]
  ring

/-! ### L1 -/

/-- **L1 `WSReplacementGapStmt`** (L2407–L2430 on `ℝ^d`, L3683–L3687): for `K`, then `N`, large,
`Var_{P*} f ≤ C J(f)` uniformly in `β ∈ [0,B]` and the smooth class, with `C = 8 e^{BΓ}`,
`Γ = euΓ d s bds Q`, `Q = densityBound d L` (adapted from `EuclidReplGap.replacementGap`). -/
theorem wsReplacementGap : WSReplacementGapStmt := by
  intro d s bds hP B L C₁ κ α
  obtain ⟨hd, hs2, hsd, hbds⟩ := hP
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hd1 : 1 ≤ d := by omega
  set u := wholeU d s with hu_def
  have hu : 0 < u := by simp only [hu_def, wholeU]; linarith
  have hud : u < d := by simp only [hu_def, wholeU]; linarith
  set Q := max (densityBound d L) 0 with hQdef
  have hQ : 0 ≤ Q := le_max_right _ _
  set e := Real.exp (-(B * euΓ d s bds Q)) with hedef
  have he : 0 < e := Real.exp_pos _
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    ((eu_K_eventually hd1 hs hsd u hu hud Q B bds e he).and (eventually_gt_atTop 0))
  refine ⟨K₀, 2, fun K hK M hM => ?_⟩
  obtain ⟨⟨hK1, hK2, hK3⟩, hKpos⟩ := hK₀ K hK
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((eu_N_eventually (64 * B * euΓ d s bds Q)
      (64 * (B * bds * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s)) ^ 2)
      (B * bds * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s)) e he).and (eventually_ge_atTop 1))
  refine ⟨8 / e, N₀, by positivity, fun N hN β hβ0 hβB b hb f hfm hfb => ?_⟩
  obtain ⟨⟨hN1, hN2, hN3⟩, hNge⟩ := hN₀ N hN
  obtain ⟨-, ⟨hL, hLip, hint, -⟩, -⟩ := hb
  have hqm : Measurable fun x => Real.exp (b x) :=
    (Real.continuous_exp.comp hLip.continuous).measurable
  have hq0 : ∀ x, 0 ≤ Real.exp (b x) := fun x => (Real.exp_pos _).le
  have hqi : Integrable fun x => Real.exp (b x) :=
    Integrable.of_integral_ne_zero (by rw [hint]; norm_num)
  have hρQ : ∀ x, Real.exp (b x) ≤ Q := fun x =>
    (exp_le_densityBound hd1 hL hLip hint x).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hfb
  have hNpos : 0 < N := by omega
  -- the one-body law
  have := bpRef_isProb hint
  have hσQ : ∀ g : OneParticle d → ℝ≥0∞,
      ∫⁻ x, g x ∂(bpRef b) ≤ ENNReal.ofReal Q * ∫⁻ x, g x := fun g => by
    rw [bpRef_eq_dens hint]
    exact lintegral_dens_le _ hqm Q hρQ g
  have hpsd : ∀ a : ℝ, 0 ≤ a → ∀ F : OneParticle d → ℝ, Measurable F →
      Integrable (fun z => F z ^ 2) (bpRef b) →
      0 ≤ kform (bpRef b) (fun z v => a * euG s bds z v) F F := by
    intro a ha F hFm hF2
    rw [bpRef_eq_dens hint] at hF2 ⊢
    have hmemF : MemLp F 2 (volume.withDensity fun x => ENNReal.ofReal (Real.exp (b x))) :=
      (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 hF2
    have h := EuclidKernelPSD.riesz_kernel_psd_L2 hd1 hs hsd (mul_nonneg ha hbds.le)
      hqm hq0 hρQ hqi hFm.aestronglyMeasurable hmemF
    have heq : (fun p : OneParticle d × OneParticle d => F p.1 * (a * euG s bds p.1 p.2) * F p.2) =
        fun p => F p.1 * ((a * bds) * ‖p.1 - p.2‖ ^ (-s)) * F p.2 := by
      funext p; unfold euG; ring
    simp only [PeriodicBulk.kform]
    rw [heq]
    exact h.2
  -- the split on `P(𝒜_N)`
  have hPπ : IsProbabilityMeasure (wsPiLaw d N s bds β b) := by
    have := bpLaw_isProbability (d := d) (N := N) (by omega) hs
      (mul_nonneg (mul_nonneg hs.le hbds.le) hβ0) hint
    exact Measure.isProbabilityMeasure_map measurable_ofCfg.aemeasurable
  by_cases hA : wsPiLaw d N s bds β b (admPi d N s K u M) = 0
  · have h0 : wsStarLaw d N s bds β K M b = 0 := by
      rw [wsStarLaw]; exact ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hA
    rw [wsReplJ, h0]
    simp
  obtain ⟨c, hc, hstar⟩ := wsStarLaw_eq_Pstar hd1 hNge hs hbds hβ0 hint hA
  have : IsProbabilityMeasure (Pstar (bpRef b) fun X : Fin N → OneParticle d =>
      c * gibbsRho (euG s bds) (β / N) (eadm d s K u M N) X) := by
    rw [← hstar, wsStarLaw]; exact cond_isProbabilityMeasure hA
  have hcore := eu_gap_core hd hs hsd hbds.le (bpRef b) Q hQ hσQ hpsd K u hKpos hu hud
    M N hM hNpos B β hβ0 hβB hK1 hK2 hK3 hN1 hN2 hN3 c hc f hfm C hC
  rw [wsReplJ_eq_form hNge hs hbds.le hβ0 c hc hstar f hfm C hC, hstar]
  set V := Var[f; Pstar (bpRef b) fun X : Fin N → OneParticle d =>
    c * gibbsRho (euG s bds) (β / N) (eadm d s K u M N) X]
  calc V = 8 / e * (e / 8 * V) := by field_simp
    _ ≤ 8 / e * _ := mul_le_mul_of_nonneg_left hcore (by positivity)

end RieszPoincare.Providers.WSLarge
