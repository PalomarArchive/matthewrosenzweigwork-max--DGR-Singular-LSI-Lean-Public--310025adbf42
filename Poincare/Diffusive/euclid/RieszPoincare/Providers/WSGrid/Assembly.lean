import RieszPoincare.Providers.WSGrid.Basic

/-!
# Assembly of lane L3 from its sub-steps (E-44)

Source: L2467–L2490 (variance decomposition, Jensen between cells, `eq:eu-grid-increments`) on the
whole grid of `ℝ^d` with Tonelli (L3710).

* `var_le_gridSum_core` (conditional helper, distinct name): for probability measures `σ, ν` on
  `ℝ^d` with `ν ≤ c₀⁻¹ σ`, cell masses `c p_C ≤ ν(C)`, `p_C > 0`, and a weighted-grid inequality
  for `σ` on finitely supported arrays, every bounded measurable `g` vanishing off finitely many
  cells has `Var_ν g ≤ C l^{-2} ∑_C ∑_{C' ∈ cellNbhd C} p_C^{-1} ∫_C ∫_{C'} |g(x) - g(z)|²`.
* `wsGridIncrements_of_steps : WSZLowerStmt → WSCellLowerStmt → WSUnclampedGridPIStmt →
  WSGridIncrementsStmt`.

Route: `Var_ν g ≤ ∫ |g - m|² dν ≤ 2∫|g - a_{C(x)}|² dν + 2∫|a_{C(x)} - m|² dν`; the first term is
`∑_C (2 v_C)^{-1} ∫_C∫_C |g(x)-g(z)|²` (`setIntegral_sub_mean_sq`), the second is `≤ c₀⁻¹` times the
`σ`-integral, bounded by the weighted grid, then `p_C |a_C - a_{C'}|² ≤ c^{-2} p_{C'}^{-1}
∫_{C'}∫_C` (Jensen, `sq_mean_sub_le`) and the neighbour symmetry `tsum_cellNbhd_swap` (as in
`EuclidCondVar.gridIncrements_of_adm`: no neighbour-mass comparison is needed).

COPY-ADAPTED (same root): the Jensen chain `hJ` and the variance step `h1` are adapted from
`gridIncrements_of_adm` in `RieszPoincare/Providers/EuclidCondVar/GridIncrements.lean`
(sha256 `c6367f4c3fec8482cb276c2dfe0331a54bfc806e5adb2be16f0bc547dc6a377b`); substitutions:
finite `box` sums ↦ `ℝ≥0∞` tsums over `ℤ^d`, `C₀ p_C` upper masses ↦ `ν ≤ c₀⁻¹ σ`,
`hcell`/`hbnd` ↦ `hcell`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSGrid

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (side)
open RieszPoincare.Providers.EuclidCondVar (dbl dbl_nonneg dbl_comm setIntegral_sub_mean_sq
  sq_mean_sub_le integrable_sq_of_bdd)

variable {d : ℕ}

/-- **Grid-increment core** (conditional helper; all hypotheses are discharged in
`wsGridIncrements_of_steps`). -/
theorem var_le_gridSum_core {σ ν : Measure (OneParticle d)} [IsProbabilityMeasure σ]
    [IsProbabilityMeasure ν] (Lv : ℕ) {g : OneParticle d → ℝ} (hg : Measurable g) {cg : ℝ}
    (hgc : ∀ x, |g x| ≤ cg) (E : Finset (Fin d → ℤ))
    (hgE : ∀ γ ∉ E, ∀ x ∈ dyadicCell d Lv γ, g x = 0) {c c₀ K : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀)
    (hK : 0 ≤ K) (hp : ∀ γ, 0 < σ.real (dyadicCell d Lv γ))
    (hcell : ∀ γ, c * σ.real (dyadicCell d Lv γ) ≤ ν.real (dyadicCell d Lv γ))
    (hνσ : ν ≤ ENNReal.ofReal c₀⁻¹ • σ)
    (hG : ∀ (a : (Fin d → ℤ) → ℝ) (E : Finset (Fin d → ℤ)), (∀ γ ∉ E, a γ = 0) → ∃ m : ℝ,
      ∫⁻ x, ENNReal.ofReal ((a (dyadicIndex Lv x) - m) ^ 2) ∂σ ≤
        ENNReal.ofReal (K * (side Lv)⁻¹ ^ 2) *
          ∑' γ, ∑ γ' ∈ cellNbhd γ,
            ENNReal.ofReal (σ.real (dyadicCell d Lv γ) * (a γ - a γ') ^ 2)) :
    ENNReal.ofReal (Var[g; ν]) ≤
      ENNReal.ofReal ((1 / c + 2 * K / (c₀ * c ^ 2)) * (side Lv)⁻¹ ^ 2) *
        ∑' γ, ∑ γ' ∈ cellNbhd γ, ENNReal.ofReal ((σ.real (dyadicCell d Lv γ))⁻¹ *
          dbl ν g (dyadicCell d Lv γ) (dyadicCell d Lv γ')) := by
  set C : (Fin d → ℤ) → Set (OneParticle d) := fun γ => dyadicCell d Lv γ with hCdef
  have hCm : ∀ γ, MeasurableSet (C γ) := fun γ => measurableSet_dyadicCell d Lv γ
  set p : (Fin d → ℤ) → ℝ := fun γ => σ.real (C γ) with hpdef
  set v : (Fin d → ℤ) → ℝ := fun γ => ν.real (C γ) with hvdef
  set a : (Fin d → ℤ) → ℝ := fun γ => (∫ x in C γ, g x ∂ν) / v γ with hadef
  set Δ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun γ γ' => dbl ν g (C γ) (C γ') with hΔdef
  set l2 : ℝ := (side Lv)⁻¹ ^ 2 with hl2def
  have hl2 : 1 ≤ l2 := by
    rw [hl2def, side, inv_inv]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  set T := ∑' γ, ∑ γ' ∈ cellNbhd γ, ENNReal.ofReal ((p γ)⁻¹ * Δ γ γ') with hT
  have hv0 : ∀ γ, 0 < v γ := fun γ => (mul_pos hc (hp γ)).trans_le (hcell γ)
  have hΔ0 : ∀ γ γ', 0 ≤ Δ γ γ' := fun γ γ' => dbl_nonneg ν _ _
  -- finite support of the cell averages
  have ha0 : ∀ γ ∉ E, a γ = 0 := by
    intro γ hγ
    have : ∫ x in C γ, g x ∂ν = 0 := by
      rw [setIntegral_congr_fun (hCm γ) (fun x hx => hgE γ hγ x hx)]
      simp
    simp only [hadef, this, zero_div]
  obtain ⟨m, hm⟩ := hG a E ha0
  set A : OneParticle d → ℝ := fun x => a (dyadicIndex Lv x) with hAdef
  have hAm : Measurable A := (measurable_of_countable a).comp (measurable_dyadicIndex_ws Lv)
  -- (1) variance against the constant `m`
  have h1 : Var[g; ν] ≤ ∫ x, (g x - m) ^ 2 ∂ν := by
    rw [← variance_sub_const hg.aestronglyMeasurable m]
    have := variance_le_expectation_sq (μ := ν) (X := fun x => g x - m)
      (hg.sub measurable_const).aestronglyMeasurable
    simpa [Pi.pow_apply] using this
  have hint : Integrable (fun x => (g x - m) ^ 2) ν :=
    integrable_sq_of_bdd (hg.sub measurable_const) (cg := cg + |m|)
      (fun x => (abs_sub _ _).trans (by linarith [hgc x])) ν
  have h1' : ENNReal.ofReal (Var[g; ν]) ≤ ∫⁻ x, ENNReal.ofReal ((g x - m) ^ 2) ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h1
  -- (2) split
  have hmGA : Measurable fun x => ENNReal.ofReal ((g x - A x) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hg.sub hAm).pow_const 2)
  have hmAm : Measurable fun x => ENNReal.ofReal ((A x - m) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hAm.sub measurable_const).pow_const 2)
  have h2 : ∫⁻ x, ENNReal.ofReal ((g x - m) ^ 2) ∂ν ≤
      2 * ∫⁻ x, ENNReal.ofReal ((g x - A x) ^ 2) ∂ν +
        2 * ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂ν := by
    rw [← lintegral_const_mul _ hmGA, ← lintegral_const_mul _ hmAm,
      ← lintegral_add_left (hmGA.const_mul _)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (g x - 2 * A x + m)])
  -- (3) within cells
  have h3 : ∫⁻ x, ENNReal.ofReal ((g x - A x) ^ 2) ∂ν ≤ ENNReal.ofReal (1 / (2 * c)) * T := by
    rw [lintegral_eq_tsum_cells Lv ν, hT, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun γ => ?_
    have hi1 : Integrable (fun x => (g x - a γ) ^ 2) (ν.restrict (C γ)) :=
      integrable_sq_of_bdd (hg.sub measurable_const) (cg := cg + |a γ|)
        (fun x => (abs_sub _ _).trans (by linarith [hgc x])) _
    have hcell_eq : ∫⁻ x in C γ, ENNReal.ofReal ((g x - A x) ^ 2) ∂ν =
        ENNReal.ofReal (Δ γ γ / (2 * v γ)) := by
      rw [setLIntegral_congr_fun (hCm γ) (fun x hx => by
        show ENNReal.ofReal ((g x - a (dyadicIndex Lv x)) ^ 2) = ENNReal.ofReal ((g x - a γ) ^ 2)
        rw [show dyadicIndex Lv x = γ from hx])]
      rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun x => sq_nonneg _)]
      congr 1
      exact setIntegral_sub_mean_sq ν hg hgc (C γ) (hv0 γ)
    rw [hcell_eq]
    refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum
      (f := fun γ' => ENNReal.ofReal ((p γ)⁻¹ * Δ γ γ')) (fun _ _ => zero_le)
      (self_mem_cellNbhd γ)) _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpγ := hp γ
    calc Δ γ γ / (2 * v γ) ≤ Δ γ γ / (2 * (c * p γ)) :=
          div_le_div_of_nonneg_left (hΔ0 γ γ) (by positivity) (by linarith [hcell γ])
      _ = 1 / (2 * c) * ((p γ)⁻¹ * Δ γ γ) := by field_simp
  -- (4) between cells
  have h4a : ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂ν ≤
      ENNReal.ofReal c₀⁻¹ * ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂σ := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂(ENNReal.ofReal c₀⁻¹ • σ) :=
          lintegral_mono' hνσ le_rfl
      _ = _ := lintegral_smul_measure _ _
  have hJ : ∀ γ γ', ENNReal.ofReal (p γ * (a γ - a γ') ^ 2) ≤
      ENNReal.ofReal (1 / c ^ 2) * ENNReal.ofReal ((p γ')⁻¹ * Δ γ' γ) := by
    intro γ γ'
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj := sq_mean_sub_le ν hg hgc (C γ) (C γ') (hv0 γ) (hv0 γ')
    have hsym : Δ γ γ' = Δ γ' γ := dbl_comm ν hg hgc _ _
    have hpk : 0 < p γ := hp γ
    have hpk' : 0 < p γ' := hp γ'
    have hvv : c * p γ * (c * p γ') ≤ v γ * v γ' :=
      mul_le_mul (hcell γ) (hcell γ') (mul_pos hc hpk').le (hv0 γ).le
    calc p γ * (a γ - a γ') ^ 2 ≤ p γ * (Δ γ γ' / (v γ * v γ')) :=
          mul_le_mul_of_nonneg_left hj hpk.le
      _ ≤ p γ * (Δ γ γ' / (c * p γ * (c * p γ'))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hΔ0 _ _)
            (mul_pos (mul_pos hc hpk) (mul_pos hc hpk')) hvv) hpk.le
      _ = 1 / c ^ 2 * ((p γ')⁻¹ * Δ γ' γ) := by
          rw [hsym]; field_simp
  have h4 : ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂ν ≤
      ENNReal.ofReal (c₀⁻¹ * (K * l2) * (1 / c ^ 2)) * T := by
    refine h4a.trans ?_
    calc ENNReal.ofReal c₀⁻¹ * ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂σ
        ≤ ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal (K * l2) *
            ∑' γ, ∑ γ' ∈ cellNbhd γ, ENNReal.ofReal (p γ * (a γ - a γ') ^ 2)) := by
          gcongr
      _ ≤ ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal (K * l2) *
            ∑' γ, ∑ γ' ∈ cellNbhd γ,
              ENNReal.ofReal (1 / c ^ 2) * ENNReal.ofReal ((p γ')⁻¹ * Δ γ' γ)) := by
          gcongr with γ γ' _
          exact hJ γ γ'
      _ = _ := by
          simp_rw [← Finset.mul_sum]
          rw [ENNReal.tsum_mul_left,
            tsum_cellNbhd_swap (fun γ' γ => ENNReal.ofReal ((p γ')⁻¹ * Δ γ' γ)), ← hT,
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ c₀⁻¹ * (K * l2) by positivity),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ c₀⁻¹ by positivity)]
          ring
  -- assemble
  have hfin := h1'.trans (h2.trans (add_le_add (mul_le_mul_right h3 2) (mul_le_mul_right h4 2)))
  refine hfin.trans ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_le_mul_left ?_ T
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc1 : 1 / c ≤ 1 / c * l2 := le_mul_of_one_le_right (by positivity) hl2
  have e : 2 * (1 / (2 * c)) + 2 * (c₀⁻¹ * (K * l2) * (1 / c ^ 2)) =
      1 / c + 2 * K / (c₀ * c ^ 2) * l2 := by
    field_simp
  rw [e, add_mul]
  linarith

/-- **L3 from its sub-steps** (assembly; the three sub-steps are proved in `Main.lean`). -/
theorem wsGridIncrements_of_steps (hZ : WSZLowerStmt) (hCl : WSCellLowerStmt)
    (hG : WSUnclampedGridPIStmt) : WSGridIncrementsStmt := by
  intro d s bds hP B L C₁ κ α M₁ Cr D
  have hd : 1 ≤ d := by have := hP.1; omega
  obtain ⟨c₀, hc₀, hZ'⟩ := hZ d s bds hP B L C₁ κ α
  obtain ⟨c, hc, hC'⟩ := hCl d s bds hP B L C₁ κ α Cr D
  obtain ⟨K, hK0, hG'⟩ := hG d hd C₁
  refine ⟨1 / c + 2 * K / (c₀ * c ^ 2), by positivity, ?_⟩
  intro N hN J hJ β hβ hβB b hb F hF hFc i X hX
  have hbds : 0 ≤ bds := hP.2.2.2.le
  have hbm : Measurable b := hb.1.continuous.measurable
  have hint : ∫ x, Real.exp (b x) = 1 := hb.2.1.2.2.1
  have hσ : IsProbabilityMeasure (bpRef b) := bpRef_isProb hint
  have hZb := hZ' N β hβ hβB b hb i X
  have hν : IsProbabilityMeasure (wsTagLaw s bds β b i X) :=
    isProb_wsTagLaw hbds hβ i X (hc₀.trans_le hZb)
  set g : OneParticle d → ℝ := fun z => F (cfgUpdate X i z) with hgdef
  have hgcont : Continuous g := hF.continuous.comp (continuous_cfgUpdate X i)
  obtain ⟨cF, hcF⟩ := hF.continuous.bounded_above_of_compact_support hFc
  have hgc : ∀ x, |g x| ≤ cF := fun x => by
    rw [← Real.norm_eq_abs]; exact hcF _
  obtain ⟨R, hR⟩ := hFc.isCompact.isBounded.exists_norm_le
  have hgR : ∀ x, g x ≠ 0 → ‖x‖ ≤ R := fun x hx =>
    (norm_le_norm_cfgUpdate X i x).trans (hR _ (subset_tsupport _ hx))
  obtain ⟨E, hgE⟩ := exists_finset_cells (J + D) hgR
  exact var_le_gridSum_core (σ := bpRef b) (ν := wsTagLaw s bds β b i X) (J + D)
    hgcont.measurable hgc E hgE hc hc₀ hK0 (bpRef_cell_pos hbm hint (J + D))
    (hC' N J M₁ β hβ hβB b hb i X hX) (wsTagLaw_le_smul hbds hβ b i X hc₀ hZb)
    (fun a E ha => hG' b hbm hint hb.2.2 (J + D) a E ha)

end RieszPoincare.Providers.WSGrid
