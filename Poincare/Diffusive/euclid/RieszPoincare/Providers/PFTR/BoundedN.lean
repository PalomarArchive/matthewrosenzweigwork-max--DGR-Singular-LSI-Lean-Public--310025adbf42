import RieszPoincare.Providers.PFTR.LocalBox
import RieszPoincare.Providers.WholeFTR.BoundedN
import RieszPoincare.Providers.Rperturb.Tail

set_option autoImplicit false

/-!
# `pr:euclidean-bulk#bounded-n-exclusion` for perturbed wells (L2514–L2518, L3651–L3655)

Tightness at fixed `N` from `cor:Rperturb#confining-estimate` (premise `hCE :

lemma on `D_R` for the quadratic-bounds class with constants `(λ/2, pLam, pC₀)`.
`perturbedTailWell_of_norm` is the integrated `Rperturb/Tail.lean` lemma (imported, not copied).


same root. Blocks and their ONLY substitutions:

* `WholeFTR/BoundedN.lean` L64–L226 (file sha256 `b359bfd69dc97bdfb8822a966a62c475eb056cd8497f36e77d7c66519b12c38d`):
  * `theorem fixedN_tail (hd : 2 ≤ d) {s b B lam Lam C₀ : ℝ}` ↦ `theorem p_fixedN_tail (hCE : PConfiningEstimateStmt) (hd : 2 ≤ d) {s b B lam Lam C₀ L α : ℝ}`
  * `(hb : 0 < b) (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀) (hN : 2 ≤ N) :` ↦ `(hb : 0 < b) (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hα0 : 0 ≤ α)⏎ (hα1 : α ≤ 1) (hsα : s + 1 - α < d) (hN : 2 ≤ N) :`
  * `∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →` ↦ `∀ V : OneParticle d → ℝ, PerturbedNormClass d lam Lam C₀ L α V →`
  * `obtain ⟨aT, C, haT, hWT⟩ := wholeTailCore d s b (max B 0) lam (lam + C₀) Λ'⏎ ⟨hd, hs1, hs2, hb, le_max_right _ _, hlam⟩` ↦ `obtain ⟨aT, C, haT, hWT⟩ := hCE d s b (max B 0) lam (lam + C₀) Λ' L α⏎ ⟨hd, hs1, hs2, hb, le_max_right _ _, hlam⟩ hL hα0 hα1 hsα`
  * `fun β hβ hβB V hV h0 f hf hfc a c hv1 hvE R hR` ↦ `fun β hβ hβB V hV f hf hfc a c hv1 hvE R hR`
  * `isProbabilityMeasure_wholeLaw hd0 hs0 hb hβ hlam hLam hC₀ hV h0` ↦ `isProbabilityMeasure_wholeLaw_qb hd0 hs0 hb hβ (half_pos hlam)⏎ (quadBoundsWell_of_perturbed hlam hLam hC₀ hL hV)`
  * `have hSW := smoothWell_of_wellAssumptions hV.1 hlam hLam hC₀ hV.2.1 hV.2.2 h0` ↦ `have hSW := perturbedTailWell_of_norm hlam hLam hC₀ hV`
* `WholeFTR/BoundedN.lean` L227–L300 (file sha256 `b359bfd69dc97bdfb8822a966a62c475eb056cd8497f36e77d7c66519b12c38d`):
  * `theorem boundedNExclusion : BoundedNExclusionStmt := by⏎ intro d s b B lam Lam C₀ hP N hN⏎ obtain ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ := hP` ↦ `theorem pBoundedNExclusion (hCE : PConfiningEstimateStmt) : PBoundedNExclusionStmt := by⏎ intro d s b B lam Lam C₀ L α hP N hN⏎ obtain ⟨⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := hP`
  * `fixedN_tail (N := N) (B := B) hd hs1 hs2 hb hlam hLam hC₀ hN` ↦ `p_fixedN_tail hCE (N := N) (B := B) hd hs1 hs2 hb hlam hLam hC₀ hL hα0 hα1 hsα hN`
  * `local_box_poincare (N := N) (B := B) hd hs0 hb hlam hLam hC₀ hN hR` ↦ `qb_local_box_poincare (N := N) (B := B) hd hs0 hb (half_pos hlam)⏎ (pLam_pos (C₀ := C₀) hlam hLam hL) (pC₀_nonneg (L := L) hlam hC₀) hN hR`
  * `fun β hβ hβB V hV h0 f hf hfc` ↦ `fun β hβ hβB V hV f hf hfc`
  * `isProbabilityMeasure_wholeLaw hd0 hs0 hb hβ hlam hLam hC₀ hV h0` ↦ `isProbabilityMeasure_wholeLaw_qb hd0 hs0 hb hβ (half_pos hlam)⏎ (quadBoundsWell_of_perturbed hlam hLam hC₀ hL hV)`
  * `hT β hβ hβB V hV h0` ↦ `hT β hβ hβB V hV`
  * `hCR β hβ hβB V hV h0 f hf hfc` ↦ `hCR β hβ hβB V (quadBoundsWell_of_perturbed hlam hLam hC₀ hL hV) f hf hfc`
-/

open MeasureTheory Filter Topology Metric Set ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeFTR
open RieszPoincare.Providers.Rperturb (PConfiningEstimateStmt PerturbedNormClass RperturbParams
  perturbedTailWell_of_norm)
open RieszPoincare.EuclidMacro (wellGradConst)

variable {d N : ℕ}

/-- **Tightness at fixed `N`** (from `prop:whole-tail`): `∫_{D_R^c} v² ≤ T/R` for normalized
`v = a(f − c)` with `ℰ(v) ≤ 1`, uniformly in `β ∈ [0,B]` and the centred class. -/
theorem p_fixedN_tail (hCE : PConfiningEstimateStmt) (hd : 2 ≤ d) {s b B lam Lam C₀ L α : ℝ} (hs1 : (d : ℝ) - 2 < s) (hs2 : s < d)
    (hb : 0 < b) (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hsα : s + 1 - α < d) (hN : 2 ≤ N) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ V : OneParticle d → ℝ, PerturbedNormClass d lam Lam C₀ L α V →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ a c : ℝ,
      ∫ X, affineTest f a c X ^ 2 ∂wholeLaw d N s b β V = 1 →
      PhysicalEnergy (wholeLaw d N s b β V) (affineTest f a c) ≤ 1 →
      ∀ R : ℝ, 0 < R →
        ∫ X in (cfgR d N R)ᶜ, affineTest f a c X ^ 2 ∂wholeLaw d N s b β V ≤ T / R := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  set Λ' := max Lam (wellGradConst lam Lam C₀)
  obtain ⟨aT, C, haT, hWT⟩ := hCE d s b (max B 0) lam (lam + C₀) Λ' L α
    ⟨hd, hs1, hs2, hb, le_max_right _ _, hlam⟩ hL hα0 hα1 hsα
  set T : ℝ := 2 * max C 0 + aT⁻¹ * Real.log N
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  refine ⟨T, by positivity, fun β hβ hβB V hV f hf hfc a c hv1 hvE R hR => ?_⟩
  set P := wholeLaw d N s b β V
  have hPprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_wholeLaw_qb hd0 hs0 hb hβ (half_pos hlam)
      (quadBoundsWell_of_perturbed hlam hLam hC₀ hL hV)
  set v := affineTest f a c with hvdef
  have hvc : ContDiff ℝ ∞ v := contDiff_affineTest hf a c
  -- bounds for `v` and `∇v`
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hgc : HasCompactSupport (gradient f) :=
    (hfc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ _).symm) (by simp)
  obtain ⟨Cg, hCg⟩ := (continuous_gradient_of_contDiff hf).bounded_above_of_compact_support hgc
  set Bv := |a| * (Cf + |c|)
  set Bg := |a| * Cg
  have hBv : ∀ X, |v X| ≤ Bv := fun X => by
    simp only [hvdef, affineTest, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    have := hCf X
    rw [Real.norm_eq_abs] at this
    calc |f X - c| ≤ |f X| + |c| := abs_sub _ _
      _ ≤ Cf + |c| := by linarith
  have hBg : ∀ X, ‖gradient v X‖ ≤ Bg := fun X => by
    rw [hvdef, gradient_affineTest hf, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCg X) (abs_nonneg a)
  obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_gradient_cutoff_le (d := d) (N := N)
  -- the cut-off tests
  set g : ℕ → ParticleConfig d N → ℝ := fun k X => cutoff ((k : ℝ) + 1) X * v X with hgdef
  have hgc' : ∀ k, ContDiff ℝ ∞ (g k) := fun k => (contDiff_cutoff _).mul hvc
  have hgcs : ∀ k, HasCompactSupport (g k) := fun k =>
    (hasCompactSupport_cutoff (by positivity)).mul_right
  have hgv : ∀ k X, |g k X| ≤ |v X| := fun k X => by
    simp only [hgdef, abs_mul, abs_of_nonneg (cutoff_nonneg _ X)]
    have := cutoff_le_one ((k : ℝ) + 1) X
    nlinarith [abs_nonneg (v X), cutoff_nonneg ((k : ℝ) + 1) X]
  have hgg : ∀ k X, ‖gradient (g k) X‖ ≤ Bg + Bv * Cc := fun k X => by
    have h := norm_gradient_cutoff_mul_le (R := (k : ℝ) + 1) hvc X
    have h1 := hCc ((k : ℝ) + 1) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) X
    have h2 : |v X| * ‖gradient (cutoff ((k : ℝ) + 1)) X‖ ≤ Bv * Cc :=
      mul_le_mul (hBv X) h1 (norm_nonneg _) ((abs_nonneg _).trans (hBv X))
    linarith [hBg X]
  have hev : ∀ X, ∀ᶠ k : ℕ in atTop, g k =ᶠ[𝓝 X] v := by
    intro X
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖X‖] with k hk
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖X‖ < (k : ℝ) + 1 by linarith)] with Y hY
    simp only [hgdef, cutoff_eq_one (by positivity : (0 : ℝ) < (k : ℝ) + 1) (le_of_lt hY), one_mul]
  -- limits of the mass and the energy
  have hZ : Tendsto (fun k => ∫ X, g k X ^ 2 ∂P) atTop (𝓝 (∫ X, v X ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Bv ^ 2)
      (fun k => ((hgc' k).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := (hgv k X).trans (hBv X)
      nlinarith [abs_nonneg (g k X), sq_abs (g k X)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev X] with k hk
      rw [hk.eq_of_nhds]
  have hE : Tendsto (fun k => PhysicalEnergy P (g k)) atTop (𝓝 (PhysicalEnergy P v)) := by
    unfold PhysicalEnergy EuclideanGradient
    refine tendsto_integral_of_dominated_convergence (fun _ => (Bg + Bv * Cc) ^ 2)
      (fun k => ((continuous_gradient_of_contDiff (hgc' k)).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgg k X) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev X] with k hk
      simp only [gradient, hk.fderiv_eq]
  -- `prop:whole-tail` for each cut-off test
  have hSW := perturbedTailWell_of_norm hlam hLam hC₀ hV
  have hWTk : ∀ k, ∫⁻ X, ENNReal.ofReal (g k X ^ 2 * ⨆ i, radii X i) ∂P ≤
      ENNReal.ofReal (C * (∫ X, g k X ^ 2 ∂P + PhysicalEnergy P (g k)) +
        aT⁻¹ * Real.log N * ∫ X, g k X ^ 2 ∂P) := by
    intro k
    have h := (hWT N hN β hβ (hβB.trans (le_max_left _ _)) V hSW (g k) (hgc' k) (hgcs k)).2.2
    have hcpl : β * b * s = s * b * β := by ring
    simp only [hcpl] at h
    exact h
  -- Fatou
  set Φ : ParticleConfig d N → ℝ := fun X => ⨆ i, radii X i
  have hΦm : Measurable Φ := measurable_maxRadius
  have hfat : ∫⁻ X, ENNReal.ofReal (v X ^ 2 * Φ X) ∂P ≤
      ENNReal.ofReal (C * (∫ X, v X ^ 2 ∂P + PhysicalEnergy P v) +
        aT⁻¹ * Real.log N * ∫ X, v X ^ 2 ∂P) := by
    have hlim : Tendsto (fun k => ENNReal.ofReal (C * (∫ X, g k X ^ 2 ∂P + PhysicalEnergy P (g k)) +
        aT⁻¹ * Real.log N * ∫ X, g k X ^ 2 ∂P)) atTop
        (𝓝 (ENNReal.ofReal (C * (∫ X, v X ^ 2 ∂P + PhysicalEnergy P v) +
          aT⁻¹ * Real.log N * ∫ X, v X ^ 2 ∂P))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (((hZ.add hE).const_mul C).add (hZ.const_mul _))
    have hpt : ∀ X, liminf (fun k => ENNReal.ofReal (g k X ^ 2 * Φ X)) atTop =
        ENNReal.ofReal (v X ^ 2 * Φ X) := by
      intro X
      refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev X] with k hk
      rw [hk.eq_of_nhds]
    calc ∫⁻ X, ENNReal.ofReal (v X ^ 2 * Φ X) ∂P
        = ∫⁻ X, liminf (fun k => ENNReal.ofReal (g k X ^ 2 * Φ X)) atTop ∂P := by
          simp_rw [hpt]
      _ ≤ liminf (fun k => ∫⁻ X, ENNReal.ofReal (g k X ^ 2 * Φ X) ∂P) atTop :=
          lintegral_liminf_le' fun k => by
            have hgm : Measurable (g k) := (hgc' k).continuous.measurable
            exact (by fun_prop : Measurable fun X => ENNReal.ofReal (g k X ^ 2 * Φ X)).aemeasurable
      _ ≤ liminf (fun k => ENNReal.ofReal (C * (∫ X, g k X ^ 2 ∂P + PhysicalEnergy P (g k)) +
          aT⁻¹ * Real.log N * ∫ X, g k X ^ 2 ∂P)) atTop :=
          liminf_le_liminf (Eventually.of_forall hWTk)
      _ = _ := hlim.liminf_eq
  -- the normalized bound
  have hEv0 : 0 ≤ PhysicalEnergy P v := integral_nonneg fun X => sq_nonneg _
  have hrhs : C * (∫ X, v X ^ 2 ∂P + PhysicalEnergy P v) + aT⁻¹ * Real.log N * ∫ X, v X ^ 2 ∂P
      ≤ T := by
    rw [hv1]
    have : C * (1 + PhysicalEnergy P v) ≤ max C 0 * 2 := by
      calc C * (1 + PhysicalEnergy P v) ≤ max C 0 * (1 + PhysicalEnergy P v) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ max C 0 * 2 := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    simp only [T]; linarith
  -- Markov
  have hDm := (measurableSet_cfgR (d := d) (N := N) R).compl
  have hv2i : Integrable (fun X => v X ^ 2) P := (integrable_affineTest hf.continuous hfc a c).2
  have hmk : ∀ X, ENNReal.ofReal (R * (cfgR d N R)ᶜ.indicator (fun X => v X ^ 2) X) ≤
      ENNReal.ofReal (v X ^ 2 * Φ X) := by
    intro X
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hX : X ∈ (cfgR d N R)ᶜ
    · rw [indicator_of_mem hX, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_maxRadius_of_notMem_cfgR hX) (sq_nonneg _)
    · rw [indicator_of_notMem hX, mul_zero]
      have h1 : radii X ⟨0, by omega⟩ ≤ Φ X :=
        le_ciSup (f := fun i => radii X i) (Set.finite_range _).bddAbove ⟨0, by omega⟩
      have h2 : 1 ≤ radii X ⟨0, by omega⟩ := one_le_bracket _
      have : 0 ≤ Φ X := by linarith
      positivity
  have hI : ENNReal.ofReal (R * ∫ X in (cfgR d N R)ᶜ, v X ^ 2 ∂P) ≤ ENNReal.ofReal T := by
    calc ENNReal.ofReal (R * ∫ X in (cfgR d N R)ᶜ, v X ^ 2 ∂P)
        = ∫⁻ X, ENNReal.ofReal (R * (cfgR d N R)ᶜ.indicator (fun X => v X ^ 2) X) ∂P := by
          rw [← integral_indicator hDm, ← integral_const_mul,
            ofReal_integral_eq_lintegral_ofReal ((hv2i.indicator hDm).const_mul R)
              (ae_of_all _ fun X => mul_nonneg hR.le (indicator_nonneg (fun _ _ => sq_nonneg _) X))]
      _ ≤ ∫⁻ X, ENNReal.ofReal (v X ^ 2 * Φ X) ∂P := lintegral_mono hmk
      _ ≤ _ := hfat.trans (ENNReal.ofReal_le_ofReal hrhs)
  have hT0 : 0 ≤ T := by positivity
  rw [ENNReal.ofReal_le_ofReal_iff hT0] at hI
  rw [le_div_iff₀ hR, mul_comm]
  exact hI

/-- **`pr:euclidean-bulk#bounded-n-exclusion`** (L2514–L2518), consequence form. -/
theorem pBoundedNExclusion (hCE : PConfiningEstimateStmt) : PBoundedNExclusionStmt := by
  intro d s b B lam Lam C₀ L α hP N hN
  obtain ⟨⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  obtain ⟨T, hT0, hT⟩ := p_fixedN_tail hCE (N := N) (B := B) hd hs1 hs2 hb hlam hLam hC₀ hL hα0 hα1 hsα hN
  set R : ℝ := 8 * T + 1 with hRdef
  have hR : 0 < R := by positivity
  have hTR : T / R ≤ 1 / 8 := by
    rw [div_le_iff₀ hR]; linarith
  obtain ⟨CR, hCR0, hCR⟩ := qb_local_box_poincare (N := N) (B := B) hd hs0 hb (half_pos hlam)
    (pLam_pos (C₀ := C₀) hlam hLam hL) (pC₀_nonneg (L := L) hlam hC₀) hN hR
  refine ⟨max 1 (2 * CR), by positivity, fun β hβ hβB V hV f hf hfc => ?_⟩
  set P := wholeLaw d N s b β V with hPdef
  have hPprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_wholeLaw_qb hd0 hs0 hb hβ (half_pos hlam)
      (quadBoundsWell_of_perturbed hlam hLam hC₀ hL hV)
  have hE0 : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  have hK1 : (1 : ℝ) ≤ max 1 (2 * CR) := le_max_left _ _
  have hK2 : 2 * CR ≤ max 1 (2 * CR) := le_max_right _ _
  unfold LawVariance
  rcases (variance_nonneg f P).eq_or_lt with hV0 | hVpos
  · rw [← hV0]; positivity
  obtain ⟨hv0, hv1, hvE⟩ := affineTest_props hf hfc hVpos
  set a := (Real.sqrt (variance f P))⁻¹
  set c := ∫ Y, f Y ∂P
  set v := affineTest f a c
  by_cases hEbig : 1 < PhysicalEnergy P v
  · rw [hvE, one_lt_div hVpos] at hEbig
    nlinarith
  push Not at hEbig
  -- tightness
  have htail := hT β hβ hβB V hV f hf hfc a c hv1 hEbig R hR
  have hone : affineTest (fun _ : ParticleConfig d N => (0 : ℝ)) 1 (-1) = fun _ => 1 := by
    funext X; simp [affineTest]
  have hPc : P.real (cfgR d N R)ᶜ ≤ 1 / 8 := by
    have h1 := hT β hβ hβB V hV (fun _ => 0) contDiff_const HasCompactSupport.zero 1 (-1)
      (by rw [hone]; simp) (by
        rw [physicalEnergy_affineTest P contDiff_const]
        simp [PhysicalEnergy, EuclideanGradient, gradient]) R hR
    rw [hone] at h1
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one] at h1
    linarith
  have hDm := measurableSet_cfgR (d := d) (N := N) R
  have hp : 7 / 8 ≤ P.real (cfgR d N R) := by
    have := measureReal_compl (μ := P) hDm
    rw [probReal_univ] at this
    linarith
  have hp0 : 0 < P.real (cfgR d N R) := by linarith
  -- centering on `D_R`
  have hfi : Integrable f P := integrable_of_contDiff_compact hf.continuous hfc
  obtain ⟨hvi, hvi2⟩ := integrable_affineTest (P := P) hf.continuous hfc a c
  have hcs := setIntegral_sq_le_centered (μ := P) hDm hvi hvi2 hv0 hv1 hp0
  rw [setIntegral_centered_affine hfi a c hp0] at hcs
  have hloc := hCR β hβ hβB V (quadBoundsWell_of_perturbed hlam hLam hC₀ hL hV) f hf hfc
  have hEv : PhysicalEnergy P v = a ^ 2 * PhysicalEnergy P f := physicalEnergy_affineTest P hf a c
  have hsplit := integral_add_compl (μ := P) hDm hvi2
  rw [hv1] at hsplit
  have hpp : (1 - P.real (cfgR d N R)) / P.real (cfgR d N R) ≤ 1 / 7 := by
    rw [div_le_iff₀ hp0]; linarith
  have hkey : 1 / 2 ≤ CR * PhysicalEnergy P v := by
    have h1 : a ^ 2 * ∫ X in cfgR d N R, (f X - (∫ Y in cfgR d N R, f Y ∂P) /
        P.real (cfgR d N R)) ^ 2 ∂P ≤ CR * PhysicalEnergy P v := by
      rw [hEv]
      have := mul_le_mul_of_nonneg_left hloc (sq_nonneg a)
      linarith
    have htail' : ∫ X in (cfgR d N R)ᶜ, v X ^ 2 ∂P ≤ 1 / 8 := htail.trans hTR
    linarith
  rw [hvE] at hkey
  have h2 : variance f P ≤ 2 * CR * PhysicalEnergy P f := by
    rw [mul_div_assoc', le_div_iff₀ hVpos] at hkey
    linarith
  nlinarith

end RieszPoincare.Providers.PFTR
