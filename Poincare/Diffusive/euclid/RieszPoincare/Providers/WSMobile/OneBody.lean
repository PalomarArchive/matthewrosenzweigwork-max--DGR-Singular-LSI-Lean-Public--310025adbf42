import RieszPoincare.Providers.WSMobile.Basic

/-!
# One-body facts on `ℝ^d` and `ν_Y ≤ e^{A₀} σ` (E-45)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).
* `exp_ratio_of_lip`: an `L`-Lipschitz `b` varies `e^b` by at most `e` on a ball of radius `r`
  with `2 L r ≤ 1` (L2496, "one-body oscillation");
* `supCube_half_subset_cell`, `bpRef_cell_pos`: `σ(C) > 0` for every dyadic cell of `ℝ^d`;
* `bpRef_supCube_le`: `σ(Q) ≤ e² (2ρ/l)^d σ(C)` for the cube `Q = {|x - c_C|_∞ < ρ}` (L2497);
* `wsTagUpper : WSTagUpperStmt` (L2497 via L2325): Jensen, `Z_Y ≥ e^{-A₀}`.


* `wsTagUpper` from `tagLaw_le_smul`, `bpRef_supCube_le` from `sigma_supCube_le`, and
  `supCube_half_subset_cell` from the first half of `supCube_half_subset`, all in
  `RieszPoincare/Providers/EuclidMobile/Tools.lean`
  (sha256 `230ca9f645f9eba8e59ac158d2edc59dbaf27fe5e8bdb3d3c5f5f0fd37651368`, identical in
  `frozen/euclid`).  Substitutions: `bulkSigma d N q ↦ bpRef b = e^b dx` (`bpRef_eq_dens`; no box,
  no conditioning, so `c₀ = (refLaw q Ω)⁻¹ ↦ 1` and the `openCube` intersections are dropped);
  `tagLaw ↦ tagLawS (bpRef b)`, `tagZ ↦ tagZs (bpRef b)`; `q ↦ e^b`, `b ↦ bds`;
  `qh ↦ densityBound d L` (`exp_le_densityBound`); the row bound `(Iq+1)/m ↦ Iq+1`;
  `BulkSetting`/family hypotheses `↦ BPParams`, `SmoothBPClass`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg tagPot euG side cellCenter
  measurable_tagPot integrable_of_abs_le)
open RieszPoincare.Providers.EuclidCondVar (lintegral_exp_neg_ge lintegral_q_riesz_le
  tagPot_nonneg')
open RieszPoincare.Providers.EuclidMobile (supCube measurableSet_supCube volume_supCube)

variable {d N : ℕ}

/-- `e^b` varies by at most `e` on `B̄(c, r)` when `b` is `L`-Lipschitz and `2 L r ≤ 1`. -/
lemma exp_ratio_of_lip {b : OneParticle d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal b) {c : OneParticle d} {r : ℝ} (hr : 2 * L * r ≤ 1) :
    ∀ z ∈ closedBall c r, ∀ w ∈ closedBall c r, Real.exp (b z) ≤ Real.exp 1 * Real.exp (b w) := by
  intro z hz w hw
  have h1 := hLip.dist_le_mul z w
  rw [Real.coe_toNNReal _ hL, Real.dist_eq] at h1
  have h2 : dist z w ≤ 2 * r := by
    rw [mem_closedBall] at hz hw
    linarith [dist_triangle_right z w c]
  have h3 : b z - b w ≤ 1 := by
    have := le_abs_self (b z - b w)
    nlinarith [mul_le_mul_of_nonneg_left h2 hL]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The sup-cube of half-side `l/2` about the center of a cell lies in the cell. -/
lemma supCube_half_subset_cell (L : ℕ) (κ : Fin d → ℤ) :
    supCube (cellCenter L κ) (side L / 2) ⊆ dyadicCell d L κ := by
  set l := side L
  have hl : 0 < l := RieszPoincare.Providers.EuclidCondVar.side_pos L
  have h2 : (2 : ℝ) ^ L * l = 1 := by unfold l side; exact mul_inv_cancel₀ (by positivity)
  intro x hx
  have hk : ∀ k, (κ k : ℝ) * l < x k ∧ x k < ((κ k : ℝ) + 1) * l := by
    intro k
    have := abs_lt.1 (hx k)
    simp only [cellCenter, PiLp.toLp_apply] at this
    constructor <;> nlinarith [this.1, this.2]
  show dyadicIndex L x = κ
  funext k
  simp only [dyadicIndex]
  rw [Int.floor_eq_iff]
  obtain ⟨h1, h3⟩ := hk k
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have e1 : (2 : ℝ) ^ L * ((κ k : ℝ) * l) = κ k := by rw [mul_left_comm, h2, mul_one]
  have e2 : (2 : ℝ) ^ L * (((κ k : ℝ) + 1) * l) = κ k + 1 := by rw [mul_left_comm, h2, mul_one]
  constructor
  · have := mul_le_mul_of_nonneg_left h1.le hp.le
    linarith
  · have := mul_lt_mul_of_pos_left h3 hp
    linarith

lemma bpRef_cell_pos {b : OneParticle d → ℝ} (hb : Continuous b) (hint : ∫ x, Real.exp (b x) = 1)
    (L : ℕ) (κ : Fin d → ℤ) : 0 < (bpRef b).real (dyadicCell d L κ) := by
  have := bpRef_isProb hint
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [bpRef_eq_dens hint]
  intro h0
  rw [withDensity_apply_eq_zero' (f := fun x => ENNReal.ofReal (Real.exp (b x)))
    (ENNReal.measurable_ofReal.comp hb.measurable.exp).aemeasurable] at h0
  have hsub : supCube (cellCenter L κ) (side L / 2) ⊆
      {x | ENNReal.ofReal (Real.exp (b x)) ≠ 0} ∩ dyadicCell d L κ := fun x hx =>
    ⟨by simp [Real.exp_pos], supCube_half_subset_cell L κ hx⟩
  have hv := measure_mono_null hsub h0
  rw [volume_supCube _ (div_nonneg (RieszPoincare.Providers.EuclidCondVar.side_pos L).le zero_le_two)] at hv
  have : (0 : ℝ) < (2 * (side L / 2)) ^ d :=
    pow_pos (by have := RieszPoincare.Providers.EuclidCondVar.side_pos L; positivity) d
  exact (ENNReal.ofReal_pos.2 this).ne' hv

/-- **Mass ratio** (L2497): if `e^b` varies by at most `e` on `B̄(c, r)` containing the cube
`supCube c ρ` and the cube `supCube c (l/2)` (inside the cell `C`), then
`σ(supCube c ρ) ≤ e² (2ρ/l)^d σ(C)`. -/
lemma bpRef_supCube_le {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1)
    (L : ℕ) (κ : Fin d → ℤ) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hQr : ∀ x ∈ supCube (cellCenter L κ) ρ, x ∈ closedBall (cellCenter L κ) r)
    (hCr : ∀ x ∈ supCube (cellCenter L κ) (side L / 2), x ∈ closedBall (cellCenter L κ) r)
    (hratio : ∀ z ∈ closedBall (cellCenter L κ) r, ∀ w ∈ closedBall (cellCenter L κ) r,
      Real.exp (b z) ≤ Real.exp 1 * Real.exp (b w)) :
    bpRef b (supCube (cellCenter L κ) ρ) ≤
      ENNReal.ofReal (Real.exp 1 ^ 2 * (2 * ρ / side L) ^ d) * bpRef b (dyadicCell d L κ) := by
  set c := cellCenter L κ
  set l := side L
  have hl : 0 < l := RieszPoincare.Providers.EuclidCondVar.side_pos L
  have hQm := measurableSet_supCube c ρ
  have hHm := measurableSet_supCube c (l / 2)
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hqc := Real.exp_pos (b c)
  have hup : bpRef b (supCube c ρ) ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (b c) * (2 * ρ) ^ d) := by
    rw [bpRef_eq_dens hint, withDensity_apply _ hQm]
    calc ∫⁻ x in supCube c ρ, ENNReal.ofReal (Real.exp (b x))
        ≤ ∫⁻ _x in supCube c ρ, ENNReal.ofReal (Real.exp 1 * Real.exp (b c)) :=
          setLIntegral_mono' hQm fun x hx => ENNReal.ofReal_le_ofReal (hratio x (hQr x hx) c hc)
      _ = _ := by
          rw [setLIntegral_const, volume_supCube c hρ, ← ENNReal.ofReal_mul (by positivity)]
  have hlo : ENNReal.ofReal (Real.exp (b c) / Real.exp 1 * l ^ d) ≤ bpRef b (dyadicCell d L κ) := by
    refine le_trans ?_ (measure_mono (supCube_half_subset_cell L κ))
    rw [bpRef_eq_dens hint, withDensity_apply _ hHm]
    calc ENNReal.ofReal (Real.exp (b c) / Real.exp 1 * l ^ d)
        = ∫⁻ _x in supCube c (l / 2), ENNReal.ofReal (Real.exp (b c) / Real.exp 1) := by
          rw [setLIntegral_const, volume_supCube c (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ∫⁻ x in supCube c (l / 2), ENNReal.ofReal (Real.exp (b x)) :=
          setLIntegral_mono' hHm fun x hx => ENNReal.ofReal_le_ofReal (by
            rw [div_le_iff₀ (Real.exp_pos 1)]
            have := hratio c hc x (hCr x hx)
            linarith)
  refine hup.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo zero_le)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 1
  have hl' : l ^ d ≠ 0 := pow_ne_zero d hl.ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [div_pow]
  field_simp

/-- **`ν_Y ≤ e^{A₀} σ`** (L2497, L2325): `Z_Y ≥ e^{-A₀}` by Jensen and the uniform row integral of
the Riesz kernel against `e^b ≤ densityBound d L`. -/
theorem wsTagUpper : WSTagUpperStmt := by
  intro d s bds hpar B L C₁ κ α
  obtain ⟨hd2, hsd2, hsd, hbds⟩ := hpar
  have hd : 1 ≤ d := by omega
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  set Q := densityBound d L
  set B' := max B 0
  set Iq := ∫ w, (ball (0 : OneParticle d) 1).indicator (fun w => Q * ‖w‖ ^ (-s)) w
  set Arow := max (Iq + 1) 0
  set A₀ := B' * bds * Arow
  have hA₀0 : 0 ≤ A₀ := by positivity
  refine ⟨A₀, fun N hN β hβ hβB b hb i X T hT => ?_⟩
  obtain ⟨-, ⟨hL0, hLip, hint, -⟩, -⟩ := hb
  have hσ := bpRef_isProb hint
  have hqh : ∀ x, Real.exp (b x) ≤ Q := exp_le_densityBound hd hL0 hLip hint
  have hbm : Measurable b := hLip.continuous.measurable
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set σ := bpRef b with hσdef
  set U : OneParticle d → ℝ := fun z => tagPot s bds β i X z with hU
  have hUm : Measurable U :=
    (measurable_tagPot s bds β i).comp (f := fun z => (X, z)) (by fun_prop)
  have hU0 : ∀ z, 0 ≤ U z := fun z => tagPot_nonneg' hbds.le hβ i X z
  set a : ℝ := β / N * bds with ha
  have ha0 : 0 ≤ a := by positivity
  have hmk : ∀ y : OneParticle d, Measurable fun z : OneParticle d =>
      ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
    fun y => ENNReal.measurable_ofReal.comp
      ((continuous_id.sub continuous_const).norm.measurable.pow_const _)
  have hUz : ∀ z, ENNReal.ofReal (U z) =
      ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal a * ENNReal.ofReal (‖z - X j‖ ^ (-s)) := by
    intro z
    simp only [hU, tagPot, euG, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (div_nonneg hβ hNr.le) (mul_nonneg hbds.le (Real.rpow_nonneg (norm_nonneg _) _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul ha0, ha, mul_assoc]
  have hcard : (((Finset.univ.erase i).card : ℕ) : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  have hrow : ∀ y, ∫⁻ z, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂σ ≤ ENNReal.ofReal Arow := by
    intro y
    rw [hσdef, bpRef_eq_dens hint, lintegral_withDensity_eq_lintegral_mul _
      (f := fun x => ENNReal.ofReal (Real.exp (b x))) (ENNReal.measurable_ofReal.comp hbm.exp)
      (hmk y)]
    exact (lintegral_q_riesz_le hd hs.le hsd (q := fun x => Real.exp (b x))
      (fun x => (Real.exp_pos _).le) hint hqh y).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hUσ : ∫⁻ z, ENNReal.ofReal (U z) ∂σ ≤ ENNReal.ofReal A₀ * σ Set.univ := by
    simp_rw [hUz]
    rw [lintegral_finsetSum _ fun j _ => (hmk (X j)).const_mul _, measure_univ, mul_one]
    calc ∑ j ∈ Finset.univ.erase i, ∫⁻ z, ENNReal.ofReal a * ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ
        = ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal a *
            ∫⁻ z, ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ :=
          Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hmk (X j))
      _ ≤ ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (a * Arow) :=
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
            _ = β * bds * Arow := by rw [ha]; field_simp
            _ ≤ A₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ' hbds.le) hArow
  have hexpU : Integrable (fun z => Real.exp (-U z)) σ :=
    integrable_of_abs_le σ hUm.neg.exp (C := 1) fun z => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith [hU0 z])
  have hZeq : ENNReal.ofReal (tagZs σ s bds β i X) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-U z)) ∂σ :=
    ofReal_integral_eq_lintegral_ofReal hexpU (ae_of_all _ fun z => (Real.exp_pos _).le)
  have hZ0 : 0 ≤ tagZs σ s bds β i X := integral_nonneg fun z => (Real.exp_pos _).le
  have hZlo : Real.exp (-A₀) ≤ tagZs σ s bds β i X := by
    have h := lintegral_exp_neg_ge σ hUm hU0 hA₀0 hUσ
    rw [measure_univ, mul_one, ← hZeq] at h
    exact (ENNReal.ofReal_le_ofReal_iff hZ0).1 h
  have hZpos : 0 < tagZs σ s bds β i X := lt_of_lt_of_le (Real.exp_pos _) hZlo
  rw [tagLawS, withDensity_apply _ hT, ← setLIntegral_const]
  refine setLIntegral_mono' hT fun z _ => ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (-U z) / tagZs σ s bds β i X ≤ 1 / tagZs σ s bds β i X :=
        div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith [hU0 z])) hZpos.le
    _ ≤ 1 / Real.exp (-A₀) := one_div_le_one_div_of_le (Real.exp_pos _) hZlo
    _ = Real.exp A₀ := by rw [Real.exp_neg, one_div, inv_inv]

end RieszPoincare.Providers.WSMobile
