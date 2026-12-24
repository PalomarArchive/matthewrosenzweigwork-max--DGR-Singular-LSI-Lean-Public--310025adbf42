module

public import RieszPoincare.Providers.PeriodicBulk.Assembly.FixedNGeom
public import RieszPoincare.Providers.PeriodicBulk.Assembly.CoverPoincare
public import RieszPoincare.Providers.BulkCube.Main
public import RieszPoincare.Providers.Misc.CanonicalLawProb

@[expose] public section

/-!
# `prop:periodic-bulk#fixed-N`: the fixed-particle-number Poincaré inequality on the torus

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, App. A,
`prop:periodic-bulk` (L4336–L4353, the fixed-`N` assertion L4350–L4352) and its proof paragraph
"Fixed particle number on the torus" (L4743–L4766).

> For each fixed `N`, the full variance satisfies the same inequality with a constant `C_N`
> depending only on `N, d, s`, the kernel normalization, `q₋, q₊` and `B`.

Statement (`periodic_bulk_fixedN`): for `d ≥ 2`, `0 < s < d`, kernel normalisation `κ > 0`
(`g = RieszKernel d s κ 0`), every `N`, `B` and `0 < q₋`, there is `C ≥ 0` such that for all
`0 ≤ β ≤ B`, every measurable `q` with `q₋ ≤ q ≤ q₊` a.e. and every `f ∈ SmoothCore d N`,
`Var_P f ≤ C ∫ |∇f|² dP`, `P = CanonicalLaw g q β` (the periodic Riesz law with background `q`).

Proof (L4743–L4766): the `(N+1)^d` lifted cubes `T_k` of side `1 - 2δ` cover `(𝕋^d)^N`
(`cover_T`); on each, `periodic_bulk_cube` applies after transporting to Lebesgue measure
(`setIntegral_lift_box`), with interaction `A = β N⁻¹ c_{d,s}` and the bounded-ratio multiplier
`cubeMult` (kernel bridge `kernel_sub_local_bounded`, the background clamped on a null set);
all `T_k` contain `D` with `P(D) ≥ p₀(N, d, s, κ, q₋, q₊, B) > 0`; `cover_poincare` glues.

The source's standing hypotheses `∫ q = 1` and `u` (occupation exponent) are not used by this
assertion and are omitted (the statement is stronger); `s > d - 2` is not needed either.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace RieszPoincare.Providers.PeriodicBulk.Assembly

open RieszPoincare.Providers.BulkCube RieszPoincare.Providers.TorusCrs

/-- Set integrals against a normalised tilt. -/
lemma setIntegral_normalizedTilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {W : Ω → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (h : Ω → ℝ) {S : Set Ω} (hS : MeasurableSet S) :
    ∫ x in S, h x ∂(NormalizedTilt μ W) = (∫ y, W y ∂μ)⁻¹ * ∫ x in S, h x * W x ∂μ := by
  set Z := ∫ y, W y ∂μ with hZdef
  have hZ : 0 ≤ Z := integral_nonneg hW0
  have hf : Measurable fun x => (W x / Z).toNNReal := (hW.div_const Z).real_toNNReal
  have hP : NormalizedTilt μ W = μ.withDensity fun x => (((W x / Z).toNNReal : ℝ≥0) : ENNReal) :=
    rfl
  rw [hP, setIntegral_withDensity_eq_setIntegral_smul hf _ hS, ← integral_const_mul]
  refine setIntegral_congr_fun hS fun x _ => ?_
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_nonneg (hW0 x) hZ)]
  ring

variable {d : ℕ}

/-- **`prop:periodic-bulk#fixed-N`** (App. A, L4350–L4352, proof L4743–L4766). -/
theorem periodic_bulk_fixedN (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) (N : ℕ) (B ql qh : ℝ) (hql : 0 < ql) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q →
      (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), ql ≤ q x ∧ q x ≤ qh) →
      ∀ f ∈ SmoothCore d N,
        variance f (CanonicalLaw (N := N) (RieszKernel d s κ 0) q β) ≤
          C * ∫ X, ‖CoordinateGradient f X‖ ^ 2
            ∂(CanonicalLaw (N := N) (RieszKernel d s κ 0) q β) := by
  -- constants (depending on `N, d, s, κ, q₋, q₊, B` only)
  set δ := fnδ N with hδdef
  have hδ := fnδ_pos N
  have hδ8 := fnδ_le N
  set l : ℝ := 1 - 2 * δ with hldef
  have hl0 : 0 < l := by linarith
  set cs := localCoeff d s κ with hcsdef
  have hcs : 0 < cs := localCoeff_pos d s κ hs hsd hκ
  obtain ⟨C1, hC1, hC1b⟩ := kernel_sub_local_bounded d s κ hs hsd (δ := 2 * δ) (by linarith)
  obtain ⟨C7, hC7, hC7b⟩ := kernel_sub_local_bounded d s κ hs hsd (δ := 7 * δ) (by linarith)
  obtain ⟨c0, hc0, hgl⟩ := rieszKernel_lower hd κ hs.le hsd hκ
  set Dc : ℝ := max (Real.exp (2 * B * N * C1) * (qh / ql) ^ N)
    (B * (N : ℝ)⁻¹ * cs * l ^ (-s)) with hDcdef
  obtain ⟨Cc, hCc0, hCc⟩ := periodic_bulk_cube hd hs N Dc
  set qH := max ql qh with hqHdef
  have hqH : 0 < qH := lt_max_of_lt_left hql
  set Gmax : ℝ := max 0 (C7 + cs * (7 * δ) ^ (-s)) with hGdef
  set Wmin : ℝ := Real.exp (-(B * N * Gmax)) * ql ^ N with hWmindef
  set Wmax : ℝ := Real.exp (B * N * c0) * qH ^ N with hWmaxdef
  have hWmin : 0 < Wmin := by positivity
  have hWmax : 0 < Wmax := by positivity
  set p₀ : ℝ := Wmin * δ ^ (N * d) / Wmax with hp₀def
  have hp₀ : 0 < p₀ := by positivity
  refine ⟨(((N + 1) ^ d : ℕ) : ℝ) * (2 + 2 / p₀) * (Cc * l ^ 2), by positivity, ?_⟩
  intro β hβ0 hβB q hqm hqb f hf
  have hB : 0 ≤ B := hβ0.trans hβB
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hlh : ql ≤ qh := by
    obtain ⟨x, hx⟩ := hqb.exists
    exact hx.1.trans hx.2
  -- clamp the background on a null set
  set q' := clampQ ql qh q with hq'def
  have hq'm : Measurable q' := measurable_clampQ ql qh hqm
  have hq'l : ∀ x, ql ≤ q' x := clampQ_ge ql qh q
  have hq'h : ∀ x, q' x ≤ qh := clampQ_le hlh q
  rw [canonicalLaw_congr_ae _ (clampQ_ae_eq hqb).symm β]
  set g := RieszKernel d s κ 0 with hgdef
  have hgm : Measurable g := measurable_rieszKernel hd κ hs.le hsd hκ
  set W := GibbsWeight (N := N) g q' β with hWdef
  have hWm : Measurable W :=
    RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q' hgm hq'm β
  have hW0 : ∀ X, 0 ≤ W X := fun X =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => hql.le.trans (hq'l _))
  have hq'i : Integrable q' (volume : Measure (UnitAddTorus (Fin d))) :=
    Integrable.of_bound hq'm.aestronglyMeasurable qh (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hql.le.trans (hq'l x))]; exact hq'h x)
  have hq'int : 0 < ∫ x, q' x := by
    have := integral_mono (integrable_const ql) hq'i hq'l
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    linarith
  obtain ⟨hWi, hZpos, hProb⟩ := RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos
    (N := N) g q' hgm c0 hc0 hgl (fun x => hql.le.trans (hq'l x)) hq'int β hβ0
  set P := CanonicalLaw (N := N) g q' β with hPdef
  set Z := ∫ X, W X with hZdef
  have hPS : ∀ (h : Configuration d N → ℝ) (S : Set (Configuration d N)), MeasurableSet S →
      ∫ x in S, h x ∂P = Z⁻¹ * ∫ x in S, h x * W x :=
    fun h S hS => setIntegral_normalizedTilt _ hWm hW0 h hS
  have hPreal : ∀ S : Set (Configuration d N), MeasurableSet S →
      P.real S = Z⁻¹ * ∫ x in S, W x := by
    intro S hS
    have := hPS (fun _ => 1) S hS
    rw [setIntegral_const, smul_eq_mul, mul_one] at this
    simpa using this
  -- the test function
  obtain ⟨hF, hfm, hfb, hem, Me, hMe⟩ := smoothCore_lift hf
  have hei : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    Integrable.of_bound hem.aestronglyMeasurable Me (Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMe X)
  -- upper bound of the weight
  have hWle : ∀ X, W X ≤ Wmax := by
    intro X
    have hA := RieszPoincare.Providers.TorusKernel.pairEnergy_lower g c0 hc0 hgl X
    have h1 : Real.exp (-β * PairEnergy g X) ≤ Real.exp (B * N * c0) := by
      apply Real.exp_le_exp.2
      have : -β * PairEnergy g X ≤ β * (c0 * N) := by nlinarith [mul_le_mul_of_nonneg_left hA hβ0]
      have h2 : β * (c0 * N) ≤ B * (c0 * N) :=
        mul_le_mul_of_nonneg_right hβB (by positivity)
      linarith
    have h2 : ProductDensity q' X ≤ qH ^ N := by
      calc ProductDensity q' X ≤ ∏ _i : Fin N, qH :=
            Finset.prod_le_prod₀ (fun i _ => hql.le.trans (hq'l _))
              fun i _ => (hq'h _).trans (le_max_right _ _)
        _ = qH ^ N := by simp
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => hql.le.trans (hq'l _)) (Real.exp_pos _).le
  have hZle : Z ≤ Wmax := by
    have := integral_mono hWi (integrable_const Wmax) hWle
    simpa using this
  -- the common set `D` has probability at least `p₀`
  have hPD : p₀ ≤ P.real commonD := by
    have hDm : MeasurableSet (commonD (d := d) (N := N)) := measurableSet_liftImage _ _
    have hWD : ∀ Zc ∈ commonD (d := d) (N := N), Wmin ≤ W Zc := by
      rintro _ ⟨Y, hY, rfl⟩
      have hpair : ∀ i j : Fin N, (if i < j then g (ConfigurationLift d N Y i -
          ConfigurationLift d N Y j) else 0) ≤ Gmax := by
        intro i j
        split_ifs with hij
        · rw [configurationLift_sub]
          obtain ⟨hcoord, hnorm⟩ := D_pair_sep (by omega) hY hij.ne
          have hk := hC7b _ hcoord
          have hpow : ‖particle Y i - particle Y j‖ ^ (-s) ≤ (7 * δ) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hnorm (by linarith)
          have := (abs_le.1 hk).2
          have : g (TorusLift d (particle Y i - particle Y j)) ≤ C7 + cs * (7 * δ) ^ (-s) := by
            have := mul_le_mul_of_nonneg_left hpow hcs.le
            simp only [hgdef, hcsdef] at *
            linarith
          exact this.trans (le_max_right _ _)
        · exact le_max_left _ _
      have hPE : PairEnergy g (ConfigurationLift d N Y) ≤ N * Gmax := by
        unfold PairEnergy
        have hsum : ∑ i : Fin N, ∑ j : Fin N, (if i < j then g (ConfigurationLift d N Y i -
            ConfigurationLift d N Y j) else 0) ≤ (N : ℝ) ^ 2 * Gmax := by
          calc _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, Gmax :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
            _ = (N : ℝ) ^ 2 * Gmax := by simp [sq]; ring
        rcases Nat.eq_zero_or_pos N with hN0 | hNpos
        · subst hN0; simp
        · have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
          calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * Gmax) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNr.le)
            _ = N * Gmax := by field_simp
      have hG0 : 0 ≤ Gmax := le_max_left _ _
      have h1 : Real.exp (-(B * N * Gmax)) ≤ Real.exp (-β * PairEnergy g (ConfigurationLift d N Y)) := by
        apply Real.exp_le_exp.2
        have : β * PairEnergy g (ConfigurationLift d N Y) ≤ β * (N * Gmax) :=
          mul_le_mul_of_nonneg_left hPE hβ0
        have : β * (N * Gmax) ≤ B * (N * Gmax) := mul_le_mul_of_nonneg_right hβB (by positivity)
        nlinarith
      have h2 : ql ^ N ≤ ProductDensity q' (ConfigurationLift d N Y) := by
        calc ql ^ N = ∏ _i : Fin N, ql := by simp
          _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => hql.le) fun i _ => hq'l _
      exact mul_le_mul h1 h2 (pow_pos hql N).le (Real.exp_pos _).le
    have hvol : (volume : Measure (Configuration d N)).real commonD = δ ^ (N * d) := by
      rw [Measure.real, commonD, volume_liftImage (fun _ => by linarith), volume_pBox,
        ENNReal.toReal_prod]
      simp only [ENNReal.toReal_ofReal hδ.le, Finset.prod_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
      rfl
    have hint : Wmin * δ ^ (N * d) ≤ ∫ x in commonD, W x := by
      have := setIntegral_mono_on (integrable_const Wmin).integrableOn hWi.integrableOn hDm hWD
      rw [setIntegral_const, smul_eq_mul, hvol] at this
      linarith
    rw [hPreal _ hDm, hp₀def, div_eq_inv_mul]
    calc Wmax⁻¹ * (Wmin * δ ^ (N * d)) ≤ Z⁻¹ * (Wmin * δ ^ (N * d)) :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hWmax hZpos).2 hZle) (by positivity)
      _ ≤ Z⁻¹ * ∫ x in commonD, W x := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hZpos.le)
  -- the local cube inequalities
  have hloc : ∀ k : Fin d → Fin (N + 1),
      ∫ x in cubeT k, (f x - (∫ y in cubeT k, f y ∂P) / P.real (cubeT k)) ^ 2 ∂P ≤
        Cc * l ^ 2 * ∫ x in cubeT k, ‖CoordinateGradient f x‖ ^ 2 ∂P := by
    intro k
    set bk : Fin d → ℝ := cubeCorner k with hbk
    set A : ℝ := β * (N : ℝ)⁻¹ * cs with hAdef
    set m := cubeMult (N := N) s κ β q' with hmdef
    set wB : EuclideanSpace ℝ (Fin N × Fin d) → ℝ :=
      fun Y => Real.exp (-rieszInteraction A s Y) * m Y with hwB
    have hTm : MeasurableSet (cubeT (N := N) k) := measurableSet_liftImage _ _
    have htr : ∀ h : Configuration d N → ℝ, Measurable h →
        ∫ x in cubeT k, h x ∂P =
          Z⁻¹ * ∫ Y in boxConfig bk (fun _ => l), h (ConfigurationLift d N Y) * wB Y := by
      intro h hh
      have e := setIntegral_lift_box (b := fun p : Fin N × Fin d => cubeCorner k p.2)
        (L := fun _ => 1 - 2 * fnδ N) (fun _ => by linarith) (fun x => h x * W x)
        (hh.mul hWm).aestronglyMeasurable
      beta_reduce at e
      rw [hPS h _ hTm, cubeT, ← e]
      congr 1
      refine setIntegral_congr_fun (s := pBox (fun p => cubeCorner k p.2)
        (fun _ => 1 - 2 * fnδ N)) (measurableSet_pBox _ _) fun Y _ => ?_
      simp only [hWdef, hwB, hmdef, hAdef, hgdef, hcsdef, gibbsWeight_lift]
    have hT1 := htr (fun _ => 1) measurable_const
    have hTf := htr f hfm
    rw [setIntegral_const, smul_eq_mul, mul_one] at hT1
    have hZi : Z⁻¹ ≠ 0 := inv_ne_zero hZpos.ne'
    have hck : (∫ y in cubeT k, f y ∂P) / P.real (cubeT k) =
        (∫ Y in boxConfig bk (fun _ => l), f (ConfigurationLift d N Y) * wB Y) /
          ∫ Y in boxConfig bk (fun _ => l), wB Y := by
      rw [hTf, hT1, mul_div_mul_left _ _ hZi]
      simp only [one_mul]
    rw [hck]
    set cB := (∫ Y in boxConfig bk (fun _ => l), f (ConfigurationLift d N Y) * wB Y) /
      ∫ Y in boxConfig bk (fun _ => l), wB Y with hcB
    rw [htr (fun x => (f x - cB) ^ 2) ((hfm.sub measurable_const).pow_const 2), htr _ hem]
    have hgrad : ∫ Y in boxConfig bk (fun _ => l),
        ‖CoordinateGradient f (ConfigurationLift d N Y)‖ ^ 2 * wB Y =
        ∫ Y in boxConfig bk (fun _ => l),
          ‖gradient (fun z => f (ConfigurationLift d N z)) Y‖ ^ 2 * wB Y := by
      refine setIntegral_congr_fun (measurableSet_pBox _ _) fun Y _ => ?_
      simp only [coordinateGradient_lift_sq]
    rw [hgrad]
    -- `lem:periodic-bulk-cube` on `Q_k^N`
    have hA : 0 ≤ A := by positivity
    have hAD : A * l ^ (-s) ≤ Dc := by
      refine le_trans ?_ (le_max_right _ _)
      have : A ≤ B * (N : ℝ)⁻¹ * cs := by
        simp only [hAdef]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβB (by positivity)) hcs.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hmm : Measurable m := measurable_cubeMult hd s κ β hs.le hsd hκ hq'm
    have hmpos : ∀ X ∈ boxConfig bk (fun _ => l), 0 < m X := fun X _ => cubeMult_pos hql hq'l X
    have hmrat : ∀ X ∈ boxConfig bk (fun _ => l), ∀ Y ∈ boxConfig bk (fun _ => l),
        m X ≤ Dc * m Y := by
      intro X hX Y hY
      have := cubeMult_ratio hC1 hC1b hβ0 hβB hql (fun x => ⟨hq'l x, hq'h x⟩)
        (fun _ => ⟨hl0.le, le_refl _⟩) hX hY
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cubeMult_pos hql hq'l Y).le)
    have hcube := hCc N le_rfl l hl0 bk A hA hAD m hmm hmpos hmrat _ hF
    have hZ0 : 0 ≤ Z⁻¹ := inv_nonneg.2 hZpos.le
    calc Z⁻¹ * ∫ Y in boxConfig bk (fun _ => l), (f (ConfigurationLift d N Y) - cB) ^ 2 * wB Y
        ≤ Z⁻¹ * (Cc * l ^ 2 * ∫ Y in boxConfig bk (fun _ => l),
            ‖gradient (fun z => f (ConfigurationLift d N z)) Y‖ ^ 2 * wB Y) :=
          mul_le_mul_of_nonneg_left hcube hZ0
      _ = Cc * l ^ 2 * (Z⁻¹ * ∫ Y in boxConfig bk (fun _ => l),
            ‖gradient (fun z => f (ConfigurationLift d N z)) Y‖ ^ 2 * wB Y) := by ring
  have hmain := cover_poincare P (fun k : Fin d → Fin (N + 1) => cubeT k)
    (fun k => measurableSet_liftImage _ _) cover_T commonD (measurableSet_liftImage _ _)
    D_subset_T hp₀ hPD hfm hfb hei (fun X => sq_nonneg _) (by positivity) hloc
  refine hmain.trans (le_of_eq ?_)
  simp only [Fintype.card_fun, Fintype.card_fin]

end RieszPoincare.Providers.PeriodicBulk.Assembly
