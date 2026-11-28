import RieszPoincare.Providers.WSMobile.Basic
import RieszPoincare.Providers.EuclidMobile.BlockPoincare

/-!
# The block Poincaré inequality on the unclipped cube (E-45): `wsBlockPoincare`

Source L2494–L2497 on `Ω = ℝ^d` (L3705–L3706): conditional on `X_{S^c}`, the labels of the near

exterior field and the one-body density have bounded oscillation on `Q`, so
`lem:periodic-bulk-cube` and its rectangular extension (`periodic_bulk_cube_rect`) with
`n = |S| ≤ n₀` give the coefficient `C ρ²`.

Clipping: the EuclidMobile fibre lemma `block_fibre` is generic in the clipping radius `R`; with
`R > |c_k| + ρ` for every `k` the clipped box `∏ [max(c_k-ρ,-R), min(c_k+ρ,R)]` is the full closed
cube `∏ [c_k - ρ, c_k + ρ]` (verified: `box_facts` gives sides in `[ρ, 2ρ]`, and the restriction to
`cfgBox R` is inactive on `Q^S`, `ws_block_repr`), so it is used as is.


* `ws_lintegral_sigmaS` from `lintegral_sigmaS` in
  `RieszPoincare/Providers/EuclidMobile/BlockMeasure.lean`
  (sha256 `2a8e4d6c2e4dae38760bf3179cbbe7fb175d03a361c97cdf0929a272ce023317`);
* `ws_block_repr`, `wsBlockPoincare` from `block_repr`, `blockPoincare` in
  `RieszPoincare/Providers/EuclidMobile/BlockPoincare.lean`
  (sha256 `605a1a089809899ca03820d60fa07c1d869e84c9dcd724ab87599d9ab7f3b10e`).
Both identical in `frozen/euclid`.  Substitutions: `bulkSigma d N q ↦ bpRef b = e^b dx`
(`bpRef_eq_dens`; the box factor `c₀^n 1_{Ω^n}` is dropped); `cubeLaw ↦ wsPiLaw`
(`cubeLaw_eq_smul ↦ wsPiLaw_eq_withDensity`); `q ↦ e^b`, `b ↦ bds`; `bulkRadius N ↦` the
inactive clipping radius `R = ∑_k |c_k| + ρ + 1`, with `cfgBox R` removed by
`setLIntegral_eq_of_support_subset`; `qh ↦ densityBound d L`; family hypotheses `↦ BPParams`,
`SmoothBPClass`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.TagEuclid (gasW rieszG measurable_particlePosition)
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg euG labelGradSq continuous_cfgOf
  measurable_gasW' configHaar_eq_smul)
open RieszPoincare.Providers.EuclidCondVar (continuous_gradient' exists_bound_gradient)
open RieszPoincare.Providers.EuclidMobile

variable {d N : ℕ}

/-- **`σ_S` against Lebesgue measure** on `ℝ^d` (no box). -/
lemma ws_lintegral_sigmaS {b : OneParticle d → ℝ} (hb : Continuous b)
    (hint : ∫ x, Real.exp (b x) = 1) (n : ℕ) :
    ∃ κ' : ℝ≥0∞, ∀ g : ParticleConfig d n → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂((Measure.pi fun _ : Fin n => bpRef b).map cfgOf) =
        κ' * ∫⁻ y, ENNReal.ofReal (∏ a, Real.exp (b (ParticlePosition y a))) * g y := by
  obtain ⟨cH, -, -, hcH⟩ := configHaar_eq_smul (d := d) (N := n)
  set ρq : ParticleConfig d n → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (∏ a, Real.exp (b (ParticlePosition y a))) with hρq
  have hρm : Measurable ρq := ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ =>
    hb.measurable.exp.comp (measurable_particlePosition a))
  have hCR : (Measure.pi fun _ : Fin n => bpRef b).map cfgOf =
      (cH • (volume : Measure (ParticleConfig d n))).withDensity ρq := by
    have h1 : (Measure.pi fun _ : Fin n => bpRef b).map cfgOf =
        ConfigurationReference d n (bpRef b) := rfl
    rw [h1, bpRef_eq_dens hint, RieszPoincare.EuclidIBP.configurationReference_withDensity
      (fun x => Real.exp (b x)) hb.rexp (fun x => (Real.exp_pos _).le), hcH]
  refine ⟨cH, fun g hg => ?_⟩
  rw [hCR, lintegral_withDensity_eq_lintegral_mul _ hρm hg, lintegral_smul_measure, smul_eq_mul]
  rfl

/-- **Representation** of `E_P[1_{A ∩ blk} h]` through the block weight, on the unclipped cube. -/
lemma ws_block_repr {s bds β : ℝ} {b : OneParticle d → ℝ} (hb : Continuous b)
    (hint : ∫ x, Real.exp (b x) = 1) [IsProbabilityMeasure (bpRef b)]
    {P : Measure (Fin N → OneParticle d)} {κP : ℝ≥0∞}
    (hκP : P = κP • (Measure.pi fun _ : Fin N => bpRef b).withDensity
      (gasW (rieszG s bds) (β / N)))
    (S : Finset (Fin N)) (c : OneParticle d) (ρ R : ℝ) (hR : ∀ k, |c k| + ρ < R)
    {A : Set (Fin N → OneParticle d)} (hAm : MeasurableSet A)
    (hAc : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → (X ∈ A ↔ Y ∈ A)) :
    ∃ K : ℝ≥0∞, ∀ h : (Fin N → OneParticle d) → ℝ≥0∞, Measurable h →
      ∫⁻ X, (A ∩ blkSet S c ρ).indicator h X ∂P =
        K * ∫⁻ X, A.indicator (fun X => ∫⁻ y in BulkCube.boxConfig
          (boxLo c ρ R) (boxLen c ρ R), h (blkIns S X y) *
            ENNReal.ofReal (blkW s bds (β / N) (fun x => Real.exp (b x)) S X y)) X
          ∂(Measure.pi fun _ : Fin N => bpRef b) := by
  obtain ⟨κ', hκ'⟩ := ws_lintegral_sigmaS hb hint S.card
  set q : OneParticle d → ℝ := fun x => Real.exp (b x) with hq
  have hq0 : ∀ x, 0 < q x := fun x => Real.exp_pos _
  have hqm : Measurable q := hb.measurable.exp
  set Bx := BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R) with hBx
  have hBxm : MeasurableSet Bx := BulkCube.measurableSet_boxConfig' _ _
  have hwm := measurable_blkW (d := d) s bds (β / N) hqm S
  refine ⟨κP * κ', fun h hh => ?_⟩
  have hind : Measurable ((A ∩ blkSet S c ρ).indicator h) :=
    hh.indicator (hAm.inter (measurableSet_blkSet S c ρ))
  have hgm := measurable_gasW' (d := d) (N := N) s bds (β / N)
  rw [hκP, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hgm hind,
    lintegral_pi_blkIns _ S (hgm.mul hind), smul_eq_mul, mul_assoc]
  congr 1
  have hblk : ∀ y : ParticleConfig d S.card, (∀ a, ParticlePosition y a ∈ supCube c ρ) →
      y ∈ cfgBox d S.card R := by
    intro y hy a k
    have h1 := hy a k
    have h2 := hR k
    have h3 : |ParticlePosition y a k| ≤ |ParticlePosition y a k - c k| + |c k| := by
      have := abs_add_le (ParticlePosition y a k - c k) (c k)
      rwa [sub_add_cancel] at this
    linarith
  have hinner : ∀ X, ∫⁻ y, ((gasW (rieszG s bds) (β / N) : (Fin N → OneParticle d) → ℝ≥0∞) *
      (A ∩ blkSet S c ρ).indicator h) (blkIns S X y)
        ∂((Measure.pi fun _ : Fin S.card => bpRef b).map cfgOf) =
      κ' * A.indicator (fun X => ∫⁻ y in Bx, h (blkIns S X y) *
        ENNReal.ofReal (blkW s bds (β / N) q S X y)) X := by
    intro X
    have hm1 : Measurable fun y : ParticleConfig d S.card =>
        ((gasW (rieszG s bds) (β / N) : (Fin N → OneParticle d) → ℝ≥0∞) *
          (A ∩ blkSet S c ρ).indicator h) (blkIns S X y) :=
      (hgm.mul hind).comp (measurable_blkIns_left S X)
    rw [hκ' _ hm1]
    congr 1
    have hAX : ∀ y, blkIns S X y ∈ A ↔ X ∈ A := fun y =>
      hAc _ _ fun k hk => blkIns_of_notMem X y hk
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX, ← setLIntegral_box c ρ R _]
      set g : ParticleConfig d S.card → ℝ≥0∞ := {y : ParticleConfig d S.card |
        ∀ a, ParticlePosition y a ∈ supCube c ρ}.indicator
          (fun y => h (blkIns S X y) * ENNReal.ofReal (blkW s bds (β / N) q S X y)) with hg
      have hsupp : Function.support g ⊆ cfgBox d S.card R := by
        intro y hy
        by_contra hyB
        have hy' : y ∉ {y : ParticleConfig d S.card | ∀ a, ParticlePosition y a ∈ supCube c ρ} :=
          fun h' => hyB (hblk y h')
        exact (Function.mem_support.1 hy) (by rw [hg]; exact Set.indicator_of_notMem hy' _)
      rw [setLIntegral_eq_of_support_subset hsupp]
      refine lintegral_congr fun y => ?_
      by_cases hy : ∀ a, ParticlePosition y a ∈ supCube c ρ
      · have hmem : blkIns S X y ∈ A ∩ blkSet S c ρ :=
          ⟨(hAX y).2 hX, (blkIns_mem_blkSet S X y c ρ).2 hy⟩
        rw [Pi.mul_apply, Set.indicator_of_mem hmem, hg,
          Set.indicator_of_mem (show y ∈ {y : ParticleConfig d S.card |
            ∀ a, ParticlePosition y a ∈ supCube c ρ} from hy), ← mul_assoc,
          ofReal_prod_gasW s bds (β / N) hq0 S X y, mul_comm]
      · have hmem : blkIns S X y ∉ A ∩ blkSet S c ρ :=
          fun h' => hy ((blkIns_mem_blkSet S X y c ρ).1 h'.2)
        rw [Pi.mul_apply, Set.indicator_of_notMem hmem, hg,
          Set.indicator_of_notMem (show y ∉ {y : ParticleConfig d S.card |
            ∀ a, ParticlePosition y a ∈ supCube c ρ} from hy), mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem hX]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      have hmem : blkIns S X y ∉ A ∩ blkSet S c ρ := fun h' => hX ((hAX y).1 h'.1)
      rw [Pi.mul_apply, Set.indicator_of_notMem hmem, mul_zero, mul_zero]
  simp_rw [hinner]
  have hm2 : Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      (Prod.snd ⁻¹' Bx).indicator (fun p => h (blkIns S p.1 p.2) *
        ENNReal.ofReal (blkW s bds (β / N) q S p.1 p.2)) p :=
    ((hh.comp (measurable_blkIns S)).mul (ENNReal.measurable_ofReal.comp hwm)).indicator
      (measurable_snd hBxm)
  have hm3 : Measurable fun X => ∫⁻ y in Bx, h (blkIns S X y) *
      ENNReal.ofReal (blkW s bds (β / N) q S X y) := by
    have := hm2.lintegral_prod_right' (ν := volume)
    convert this using 1
    funext X
    rw [← lintegral_indicator hBxm]
    rfl
  rw [lintegral_const_mul _ (hm3.indicator hAm)]

/-- **Block Poincaré inequality on the unclipped cube** (L2494–L2497 on `ℝ^d`). -/
theorem wsBlockPoincare : WSBlockPoincareStmt := by
  intro d s bds hpar B L C₁ κ α n₀ Γ
  obtain ⟨hd2, hsd2, -, hbds⟩ := hpar
  have hd1 : 1 ≤ d := by omega
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  obtain ⟨C, hC0, hC⟩ := BulkCube.periodic_bulk_cube_rect hd2 hs n₀
    (max (Real.exp 1 ^ n₀ * Real.exp (n₀ * Γ)) Γ)
  refine ⟨4 * C, by positivity, ?_⟩
  intro N hN β hβ hβB b hb F hFs hFc S hS c ρ hρ0 hρ1 hcoup hratio A hAm hAc hfield
  obtain ⟨hbs, ⟨hL0, hLip, hint, -⟩, -⟩ := hb
  have hbc : Continuous b := hbs.continuous
  set q : OneParticle d → ℝ := fun x => Real.exp (b x) with hqdef
  have hq0 : ∀ x, 0 < q x := fun x => Real.exp_pos _
  have hqh : ∀ x, q x ≤ densityBound d L := exp_le_densityBound hd1 hL0 hLip hint
  have hqm : Measurable q := hbc.measurable.exp
  have := bpRef_isProb hint
  obtain ⟨κP, -, hκP⟩ := wsPiLaw_eq_withDensity (N := N) hd1 hs hbds hβ hint
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hθ0 : 0 ≤ β / N := div_nonneg hβ hNr.le
  have hΓ0 : 0 ≤ Γ := le_trans (by positivity) hcoup
  set R : ℝ := ∑ k, |c k| + ρ + 1 with hRdef
  have hck : ∀ k, |c k| ≤ ∑ k, |c k| := fun k =>
    Finset.single_le_sum (f := fun k => |c k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have hR : ∀ k, |c k| + ρ < R := fun k => by linarith [hck k]
  have hcR : ∀ k, |c k| ≤ R := fun k => by linarith [hR k]
  have hR1 : 1 ≤ R := by
    have : 0 ≤ ∑ k, |c k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith
  obtain ⟨hside, hboxc, hBxfin⟩ := box_facts hcR hρ0 hρ1 hR1 S.card
  set Bx := BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R) with hBx
  have hFcont : Continuous F := hFs.continuous
  have hfm : Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      F (cfgOf (blkIns S p.1 p.2)) :=
    hFcont.measurable.comp (continuous_cfgOf.measurable.comp (measurable_blkIns S))
  have hwm := measurable_blkW (d := d) s bds (β / N) hqm S
  set mean : (Fin N → OneParticle d) → ℝ := fun X =>
    (∫ y in Bx, F (cfgOf (blkIns S X y)) * blkW s bds (β / N) q S X y) /
      ∫ y in Bx, blkW s bds (β / N) q S X y with hmean
  have hmeanm : Measurable mean := by
    have h1 := (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Bx)
      (f := fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
        F (cfgOf (blkIns S p.1 p.2)) * blkW s bds (β / N) q S p.1 p.2)
      (hfm.mul hwm).stronglyMeasurable).measurable
    have h2 := (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Bx)
      (f := fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
        blkW s bds (β / N) q S p.1 p.2) hwm.stronglyMeasurable).measurable
    exact h1.div h2
  have hmeanc : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → mean X = mean Y := by
    intro X Y hXY
    simp only [hmean, blkIns_congr hXY, blkW_congr s bds (β / N) q hXY]
  refine ⟨mean, hmeanm, hmeanc, ?_⟩
  obtain ⟨K, hK⟩ := ws_block_repr (s := s) (bds := bds) (β := β) hbc hint hκP S c ρ R hR hAm hAc
  have hh₁m : Measurable fun X : Fin N → OneParticle d =>
      ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2) := ENNReal.measurable_ofReal.comp
    (((hFcont.comp continuous_cfgOf).measurable.sub hmeanm).pow_const 2)
  have hlg : ∀ k, Continuous fun X : Fin N → OneParticle d => labelGradSq F k (cfgOf X) := by
    intro k
    unfold labelGradSq
    exact continuous_finsetSum _ fun c _ =>
      (((PiLp.continuous_apply 2 _ (k, c)).comp (continuous_gradient' hFs)).comp
        continuous_cfgOf).pow 2
  have hh₂m : Measurable fun X : Fin N → OneParticle d =>
      ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X)) := ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun k _ => (hlg k).measurable)
  rw [hK _ hh₁m, hK _ hh₂m]
  obtain ⟨CF, hCF⟩ := exists_bound_gradient hFs hFc
  obtain ⟨CF0, hCF0⟩ := hFc.exists_bound_of_continuous hFcont
  have hfib : ∀ X ∈ A, ∫⁻ y in Bx, ENNReal.ofReal ((F (cfgOf (blkIns S X y)) -
        mean (blkIns S X y)) ^ 2) * ENNReal.ofReal (blkW s bds (β / N) q S X y) ≤
      ENNReal.ofReal (4 * C * ρ ^ 2) * ∫⁻ y in Bx, ENNReal.ofReal
        (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))) *
        ENNReal.ofReal (blkW s bds (β / N) q S X y) := by
    intro X hX
    have hmeanX : ∀ y, mean (blkIns S X y) = mean X := fun y =>
      hmeanc _ _ fun k hk => blkIns_of_notMem X y hk
    simp_rw [hmeanX]
    exact block_fibre (q := q) hbds hθ0 hq0 hqh hqm hΓ0 hC0 hFs hS c hρ0 hside hboxc hBxfin
      hratio X (fun y hy => hfield X hX y hy) (le_max_left _ _)
      (le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hρ0 (by linarith) (by linarith)) (mul_nonneg hθ0 hbds.le))
        (hcoup.trans (le_max_right _ _))) hC hCF hCF0
  have hm2 : Measurable fun X => A.indicator (fun X => ∫⁻ y in Bx, ENNReal.ofReal
      (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))) *
      ENNReal.ofReal (blkW s bds (β / N) q S X y)) X := by
    refine Measurable.indicator ?_ hAm
    have hm3 : Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
        (Prod.snd ⁻¹' Bx).indicator (fun p => ENNReal.ofReal
          (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S p.1 p.2))) *
          ENNReal.ofReal (blkW s bds (β / N) q S p.1 p.2)) p :=
      ((hh₂m.comp (measurable_blkIns S)).mul (ENNReal.measurable_ofReal.comp hwm)).indicator
        (measurable_snd (BulkCube.measurableSet_boxConfig' _ _))
    have := hm3.lintegral_prod_right' (ν := volume)
    convert this using 1
    funext X
    rw [← lintegral_indicator (BulkCube.measurableSet_boxConfig' _ _)]
    rfl
  calc K * ∫⁻ X, A.indicator (fun X => ∫⁻ y in Bx, ENNReal.ofReal ((F (cfgOf (blkIns S X y)) -
          mean (blkIns S X y)) ^ 2) * ENNReal.ofReal (blkW s bds (β / N) q S X y)) X
          ∂(Measure.pi fun _ : Fin N => bpRef b)
      ≤ K * ∫⁻ X, ENNReal.ofReal (4 * C * ρ ^ 2) * A.indicator (fun X => ∫⁻ y in Bx,
          ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))) *
          ENNReal.ofReal (blkW s bds (β / N) q S X y)) X
          ∂(Measure.pi fun _ : Fin N => bpRef b) := by
        gcongr with X
        by_cases hX : X ∈ A
        · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX]; exact hfib X hX
        · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX, mul_zero]
    _ = _ := by
        rw [lintegral_const_mul _ hm2]
        ring

end RieszPoincare.Providers.WSMobile
