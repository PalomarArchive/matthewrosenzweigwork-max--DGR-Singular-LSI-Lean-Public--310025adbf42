import RieszPoincare.Providers.EuclidCondVar.CellAvg
import RieszPoincare.Providers.EuclidCondVar.Assembly

/-!
# `pr:euclidean-bulk#admissible-local-bounds` (E-19)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2314–L2321 and
L2435–L2441.

* local counts and truncated row sums: `admissible_local_counts` (`LocalCount.lean`);
* `ν_Y(C) ≤ e^{A₀} σ(C)`: `Z_Y ≥ e^{-A₀}` by Jensen and the row bound (L2316–L2321);
* `ν_Y(C) ≥ e^{-A} σ(C)`: `Z_Y ≤ 1` and Jensen on `σ(· | C)` with the cell average of `U_Y`
  bounded through `cell_avg_le` and the truncated row sum (L2439–L2441).

Consequently `condVarSum_of_mobileBlock : MobileBlockStmt → CondVarSumStmt`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidCondVar

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

variable {d : ℕ}

lemma max_side_rpow_le {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r) (J D : ℕ) :
    (max r (side (J + D))) ^ (-s) ≤ ((2 : ℝ) ^ D) ^ s * (max r (side J)) ^ (-s) := by
  have h2 : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have h2p : (0 : ℝ) < 2 ^ D := by positivity
  have hJ : side (J + D) = side J / 2 ^ D := by
    unfold side; rw [pow_add, mul_inv, div_eq_mul_inv]
  have hpos : 0 < max r (side J) / 2 ^ D := div_pos (lt_max_of_lt_right (side_pos J)) h2p
  have hle : max r (side J) / 2 ^ D ≤ max r (side (J + D)) := by
    rw [hJ, div_le_iff₀ h2p]
    rcases le_total r (side J) with h | h
    · rw [max_eq_right h]
      calc side J = side J / 2 ^ D * 2 ^ D := by field_simp
        _ ≤ max r (side J / 2 ^ D) * 2 ^ D := by gcongr; exact le_max_right _ _
    · rw [max_eq_left h]
      calc r ≤ r * 2 ^ D := le_mul_of_one_le_right hr h2
        _ ≤ max r (side J / 2 ^ D) * 2 ^ D := by gcongr; exact le_max_left _ _
  calc (max r (side (J + D))) ^ (-s) ≤ (max r (side J) / 2 ^ D) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
    _ = ((2 : ℝ) ^ D) ^ s * (max r (side J)) ^ (-s) := by
        rw [Real.div_rpow (le_max_of_le_right (side_pos J).le) h2p.le,
          Real.rpow_neg h2p.le, div_inv_eq_mul, mul_comm]

/-- **`pr:euclidean-bulk#admissible-local-bounds`** (L2435–L2441). -/
theorem admissibleLocalBounds : AdmissibleLocalBoundsStmt := by
  intro d s b B u 𝒬 qh Cg CP m hset K hK M _hM
  have hset' := hset
  obtain ⟨hd2, hs, hsd, hb, hsu, -, hm, hF⟩ := hset'
  have hd : 1 ≤ d := by omega
  obtain ⟨M₁, Cr, hcnt⟩ := admissible_local_counts (d := d) hs hsu hK M
  refine ⟨⟨M₁, Cr, hcnt⟩, fun D => ?_⟩
  obtain ⟨N₁, -, hρ⟩ := density_ratio hset D
  set B' := max B 0
  set Cr' := max Cr 0
  set Iq := ∫ w, (ball (0 : OneParticle d) 1).indicator (fun w => qh * ‖w‖ ^ (-s)) w
  set Arow := max ((Iq + 1) / m) 0
  set A₀ := B' * b * Arow
  set A₁ := cellConst d s
  have hA₁ : 0 ≤ A₁ := le_trans (by positivity) (le_max_left _ _)
  set Acell := B' * b * A₁ * ((2 : ℝ) ^ D) ^ s * Cr'
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hAc0 : 0 ≤ Acell := by positivity
  refine ⟨Real.exp (-Acell), Real.exp A₀, Real.exp_pos _, max N₁ 2, ?_⟩
  intro N hN β hβ hβB q hq i X hX κ hκ
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have hqm := measurable_q_of_family hF hq
  have hqh := hF.2.1 q hq
  have hσ := isProbability_bulkSigma hm hF hq N
  have := RieszPoincare.Providers.TagEuclid.referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  have hν := isProbability_tagLaw (s := s) hb.le hβ (q := q) i X
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set σ := bulkSigma d N q with hσdef
  set L := gridLevel s N + D
  set C := dyadicCell d L κ
  have hCm : MeasurableSet C := measurableSet_dyadicCell d L κ
  set U : OneParticle d → ℝ := fun z => tagPot s b β i X z with hU
  have hUm : Measurable U :=
    (measurable_tagPot s b β i).comp (f := fun z => (X, z)) (by fun_prop)
  have hU0 : ∀ z, 0 ≤ U z := fun z => tagPot_nonneg' hb.le hβ i X z
  set a : ℝ := β / N * b with ha
  have ha0 : 0 ≤ a := by positivity
  have hmk : ∀ y : OneParticle d, Measurable fun z : OneParticle d => ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
    fun y => ENNReal.measurable_ofReal.comp
      ((continuous_id.sub continuous_const).norm.measurable.pow_const _)
  have hUz : ∀ z, ENNReal.ofReal (U z) =
      ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal a * ENNReal.ofReal (‖z - X j‖ ^ (-s)) := by
    intro z
    simp only [hU, tagPot, euG, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (div_nonneg hβ hNr.le) (mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul ha0, ha, mul_assoc]
  -- the integral of `U` against `σ` restricted to a set, site by site
  have hUint : ∀ (S : Set (OneParticle d)), MeasurableSet S →
      ∫⁻ z in S, ENNReal.ofReal (U z) ∂σ = ∑ j ∈ Finset.univ.erase i,
        ENNReal.ofReal a * ∫⁻ z in S, ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ := by
    intro S _
    simp_rw [hUz]
    rw [lintegral_finsetSum _ fun j _ => (hmk (X j)).const_mul _]
    exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hmk (X j))
  have hcard : (((Finset.univ.erase i).card : ℕ) : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  -- (a) the row bound against `σ`
  have hrow : ∀ y, ∫⁻ z, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂σ ≤ ENNReal.ofReal Arow := by
    intro y
    have h1 := sigma_setLIntegral_le hq1 hqm N MeasurableSet.univ (hmk y)
    rw [Measure.restrict_univ, Measure.restrict_univ] at h1
    refine h1.trans ?_
    calc (refLaw q (openCube d (bulkRadius N)))⁻¹ *
          ∫⁻ z, ENNReal.ofReal (q z) * ENNReal.ofReal (‖z - y‖ ^ (-s))
        ≤ ENNReal.ofReal (1 / m) * ENNReal.ofReal (Iq + 1) :=
          mul_le_mul' (inv_refLaw_le hm N (refLaw_real_ge hF hq N))
            (lintegral_q_riesz_le hd hs.le hsd (fun x => (hq0 x).le) hq1 hqh y)
      _ = ENNReal.ofReal ((Iq + 1) / m) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal Arow := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hUσ : ∫⁻ z, ENNReal.ofReal (U z) ∂σ ≤ ENNReal.ofReal A₀ * σ Set.univ := by
    have h := hUint Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [h, measure_univ, mul_one]
    calc ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal a * ∫⁻ z, ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ
        ≤ ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (a * Arow) :=
          Finset.sum_le_sum fun j _ => by
            rw [ENNReal.ofReal_mul ha0]; exact mul_le_mul_of_nonneg_left (hrow (X j)) zero_le
      _ = ENNReal.ofReal (((Finset.univ.erase i).card : ℕ) * (a * Arow)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal A₀ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hβ' : β ≤ B' := hβB.trans (le_max_left _ _)
          have hArow : 0 ≤ Arow := le_max_right _ _
          calc (((Finset.univ.erase i).card : ℕ) : ℝ) * (a * Arow) ≤ N * (a * Arow) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = β * b * Arow := by rw [ha]; field_simp
            _ ≤ A₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ' hb.le) hArow
  -- (b) `e^{-A₀} ≤ Z_Y ≤ 1`
  have hexpU : Integrable (fun z => Real.exp (-U z)) σ :=
    integrable_of_abs_le σ hUm.neg.exp (C := 1) fun z => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith [hU0 z])
  have hZeq : ENNReal.ofReal (tagZ d N s b β q i X) = ∫⁻ z, ENNReal.ofReal (Real.exp (-U z)) ∂σ :=
    ofReal_integral_eq_lintegral_ofReal hexpU (ae_of_all _ fun z => (Real.exp_pos _).le)
  have hZlo : Real.exp (-A₀) ≤ tagZ d N s b β q i X := by
    have h := lintegral_exp_neg_ge σ hUm hU0 hA₀0 hUσ
    rw [measure_univ, mul_one, ← hZeq] at h
    exact (ENNReal.ofReal_le_ofReal_iff (tagZ_nonneg' s b β q i X)).1 h
  have hZpos : 0 < tagZ d N s b β q i X := lt_of_lt_of_le (Real.exp_pos _) hZlo
  have hZle : tagZ d N s b β q i X ≤ 1 := by
    have h : ∫⁻ z, ENNReal.ofReal (Real.exp (-U z)) ∂σ ≤ 1 := by
      calc ∫⁻ z, ENNReal.ofReal (Real.exp (-U z)) ∂σ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂σ :=
            lintegral_mono fun z => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith [hU0 z]))
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
    rw [← hZeq] at h
    exact (ENNReal.ofReal_le_one).1 h
  set Z := tagZ d N s b β q i X
  have hνC : tagLaw d N s b β q i X C =
      ∫⁻ z in C, ENNReal.ofReal (Real.exp (-U z) / Z) ∂σ := by
    rw [tagLaw, withDensity_apply _ hCm]
  -- (c) upper bound
  have hup : tagLaw d N s b β q i X C ≤ ENNReal.ofReal (Real.exp A₀) * σ C := by
    rw [hνC, ← setLIntegral_const]
    refine setLIntegral_mono' hCm fun z _ => ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-U z) / Z ≤ 1 / Z :=
          div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith [hU0 z])) hZpos.le
      _ ≤ 1 / Real.exp (-A₀) := one_div_le_one_div_of_le (Real.exp_pos _) hZlo
      _ = Real.exp A₀ := by rw [Real.exp_neg, one_div, inv_inv]
  -- (d) lower bound
  have hcell : ∫⁻ z in C, ENNReal.ofReal (U z) ∂σ ≤ ENNReal.ofReal Acell * σ C := by
    rw [hUint C hCm]
    set h := side (gridLevel s N)
    set c := cellCenter L κ
    have hρκ := hρ N (le_of_max_le_left hN) q hq κ hκ
    have hsite : ∀ j, ENNReal.ofReal a * ∫⁻ z in C, ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ ≤
        ENNReal.ofReal (a * A₁ * (((2 : ℝ) ^ D) ^ s * (max ‖c - X j‖ h) ^ (-s))) * σ C := by
      intro j
      have h1 := cell_avg_le hd hs hsd hq0 hq1 hqm N L hκ hρκ (X j)
      have h2 := max_side_rpow_le hs (norm_nonneg (c - X j)) (gridLevel s N) D
      calc ENNReal.ofReal a * ∫⁻ z in C, ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ
          ≤ ENNReal.ofReal a * (ENNReal.ofReal (A₁ * (max ‖c - X j‖ (side L)) ^ (-s)) * σ C) :=
            mul_le_mul_of_nonneg_left h1 zero_le
        _ = ENNReal.ofReal (a * (A₁ * (max ‖c - X j‖ (side L)) ^ (-s))) * σ C := by
            rw [ENNReal.ofReal_mul ha0, mul_assoc]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
            rw [mul_assoc a A₁]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hA₁) ha0
    refine (Finset.sum_le_sum fun j _ => hsite j).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    gcongr
    have hrs := (hcnt N hN2 i X hX).2 c
    have hS0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (max ‖c - X j‖ h) ^ (-s) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_max_of_le_right (side_pos _).le) _
    calc ∑ j ∈ Finset.univ.erase i, a * A₁ * (((2 : ℝ) ^ D) ^ s * (max ‖c - X j‖ h) ^ (-s))
        = β * b * A₁ * ((2 : ℝ) ^ D) ^ s *
            ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (max ‖c - X j‖ h) ^ (-s)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ha]; field_simp
      _ ≤ B' * b * A₁ * ((2 : ℝ) ^ D) ^ s * Cr' := by
          gcongr
          · exact hβB.trans (le_max_left _ _)
          · exact hrs.trans (le_max_left _ _)
  have hlow : ENNReal.ofReal (Real.exp (-Acell)) * σ C ≤ tagLaw d N s b β q i X C := by
    have h := lintegral_exp_neg_ge (σ.restrict C) hUm hU0 hAc0
      (by rw [Measure.restrict_apply_univ]; exact hcell)
    rw [Measure.restrict_apply_univ] at h
    refine h.trans ?_
    rw [hνC]
    refine setLIntegral_mono' hCm fun z _ => ENNReal.ofReal_le_ofReal ?_
    exact le_div_self (Real.exp_pos _).le hZpos hZle
  -- (e) real form
  have hσfin : σ C ≠ ⊤ := measure_ne_top _ _
  have hνfin : tagLaw d N s b β q i X C ≠ ⊤ := measure_ne_top _ _
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_mono hνfin hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσfin) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

/-- `GridIncrementsStmt`, unconditionally. -/
theorem gridIncrements : GridIncrementsStmt := gridIncrements_of_adm admissibleLocalBounds

/-- **`pr:euclidean-bulk#conditional-variance-sum`** modulo `#mobile-block-poincare`. -/
theorem condVarSum_of_mobileBlock (hMB : MobileBlockStmt) : CondVarSumStmt :=
  condVarSum_of_parts gridIncrements hMB

end RieszPoincare.Providers.EuclidCondVar
