import RieszPoincare.Providers.WSGrid.Basic
import RieszPoincare.Providers.EuclidCondVar.CellAvg
import RieszPoincare.Providers.EuclidCondVar.AdmissibleLocal

/-!
# Steps 1–2: the normaliser and the cell masses on `ℝ^d` (E-44)

Source: L2325 (`Z_Y ≥ e^{-C}` by Jensen and the uniform row integral) and L2438–L2441 (`c p_C ≤
ν_Y(C)`: Jensen on `σ(· | C)` with the cell average of `U_Y` bounded by the truncated row sum).

* `wsZLower : WSZLowerStmt`: Jensen (`EuclidCondVar.lintegral_exp_neg_ge`) with
  `∫ U dσ ≤ β b_{d,s} sup_y ∫ |z - y|^{-s} e^{b(z)} dz ≤ B b_{d,s} (I_Q + 1)`
  (`EuclidCondVar.lintegral_q_riesz_le` with `Q = densityBound d L`, `exp_le_densityBound`).
* `wsCellLower : WSCellLowerStmt`: Jensen on `σ|_C`, `∫_C |z - y|^{-s} dσ ≤ A₁ (|c_C - y| ∨ l)^{-s}
  σ(C)` (`cell_avg_ws`), `(r ∨ 2^{-(J+D)})^{-s} ≤ 2^{Ds} (r ∨ 2^{-J})^{-s}`
  (`EuclidCondVar.max_side_rpow_le`) and the truncated row bound of `WSLocalBounds`.
  **Proof-route note:** the per-site bound already absorbs the near sites, so neither the local
  count `M₁` nor `(2^s)^J ≤ N` is used for this step (the source's "at most `M₁` near sites, each
  `O(1)`" is replaced by the row sum at the cell center).

COPY-ADAPTED (same root): `cell_avg_ws` is adapted from `cell_avg_le` in
`RieszPoincare/Providers/EuclidCondVar/CellAvg.lean`
(sha256 `1bd970646f9442b558c2ccf615f933d8c2fa44c7b10c368aadee7f90dc74eeb2`).  Substitutions:
`bulkSigma d N q ↦ bpRef b`, `q ↦ e^b`, the factor `(μ Ω)⁻¹` ↦ none (equalities via
`bpRef_eq_dens`), the ratio constant `e ↦ Eρ` (so `cellConst ↦ cellConstE`), box cell
`κ ∈ cellBox` ↦ any cell (`ball_subset_cell` for `ball_subset_inter_cell`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSGrid

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (side cellCenter euG)
open RieszPoincare.Providers.EuclidCondVar (lintegral_exp_neg_ge lintegral_q_riesz_le
  lintegral_ball_rpow norm_sub_center_le unitRiesz unitRiesz_nonneg max_side_rpow_le side_pos
  side_le_one)

variable {d : ℕ}

/-! ### Cell average of the Riesz kernel on the whole grid -/

/-- The cell-average constant `max(2^s, Eρ² (2d)^{d-s} 2^d d^s I₁ / |B₁|)`. -/
noncomputable def cellConstE (d : ℕ) (s Eρ : ℝ) : ℝ :=
  max (2 ^ s) (Eρ ^ 2 * (2 * d) ^ ((d : ℝ) - s) * 2 ^ d * (d : ℝ) ^ s * unitRiesz d s /
    (volume (ball (0 : OneParticle d) 1)).toReal)

lemma cellConstE_nonneg (d : ℕ) (s Eρ : ℝ) : 0 ≤ cellConstE d s Eρ :=
  le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)

/-- **Cell average**: `∫_C |z - y|^{-s} dσ(z) ≤ A₁ (|c_C - y| ∨ l)^{-s} σ(C)` when `e^b` varies by
at most `Eρ` on `B̄(c_C, d l)`. -/
theorem cell_avg_ws (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) {b : OneParticle d → ℝ}
    (hbm : Measurable b) (hint : ∫ x, Real.exp (b x) = 1) {Eρ : ℝ} (hE : 0 < Eρ) (L : ℕ)
    (κ : Fin d → ℤ)
    (hρ : ∀ z ∈ closedBall (cellCenter L κ) (d * side L),
      ∀ w ∈ closedBall (cellCenter L κ) (d * side L), Real.exp (b z) ≤ Eρ * Real.exp (b w))
    (y : OneParticle d) :
    ∫⁻ z in dyadicCell d L κ, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bpRef b ≤
      ENNReal.ofReal (cellConstE d s Eρ * (max ‖cellCenter L κ - y‖ (side L)) ^ (-s)) *
        bpRef b (dyadicCell d L κ) := by
  set q : OneParticle d → ℝ := fun x => Real.exp (b x) with hqdef
  have hq0 : ∀ x, 0 < q x := fun x => Real.exp_pos _
  have hqm : Measurable q := hbm.exp
  set c := cellCenter L κ with hc
  set l := side L with hl
  set C := dyadicCell d L κ with hC
  have hCm : MeasurableSet C := measurableSet_dyadicCell d L κ
  have hl0 : 0 < l := side_pos L
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdl : l ≤ d * l := by nlinarith
  have hzc : ∀ z ∈ C, ‖z - c‖ ≤ d * (l / 2) := fun z hz => norm_sub_center_le hz
  have hmeasf : Measurable fun z : OneParticle d => ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).norm.measurable.pow_const _)
  have hK1 : (2 : ℝ) ^ s ≤ cellConstE d s Eρ := le_max_left _ _
  have ht0 : 0 ≤ (max ‖c - y‖ l) ^ (-s) := Real.rpow_nonneg (le_max_of_le_right hl0.le) _
  by_cases hfar : d * l ≤ ‖c - y‖
  · -- far sites: pointwise
    have hcy0 : 0 < ‖c - y‖ := lt_of_lt_of_le (by positivity) hfar
    have hmax : max ‖c - y‖ l = ‖c - y‖ := max_eq_left (hdl.trans hfar)
    have hpt : ∀ z ∈ C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ≤
        ENNReal.ofReal (2 ^ s * ‖c - y‖ ^ (-s)) := by
      intro z hz
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖c - y‖ ≤ ‖c - z‖ + ‖z - y‖ := by
        have := norm_add_le (c - z) (z - y)
        rwa [show c - z + (z - y) = c - y by abel] at this
      have h2 : ‖c - y‖ / 2 ≤ ‖z - y‖ := by
        have := hzc z hz; rw [norm_sub_rev] at this; nlinarith
      calc ‖z - y‖ ^ (-s) ≤ (‖c - y‖ / 2) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
        _ = 2 ^ s * ‖c - y‖ ^ (-s) := by
            rw [Real.div_rpow hcy0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              div_inv_eq_mul, mul_comm]
    calc ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bpRef b
        ≤ ∫⁻ _z in C, ENNReal.ofReal (2 ^ s * ‖c - y‖ ^ (-s)) ∂bpRef b :=
          setLIntegral_mono' hCm hpt
      _ = ENNReal.ofReal (2 ^ s * ‖c - y‖ ^ (-s)) * bpRef b C := setLIntegral_const _ _
      _ ≤ _ := by
          rw [hmax]
          gcongr
  · -- near sites
    push Not at hfar
    have hCball : ∀ z ∈ C, z ∈ closedBall c (d * l) := fun z hz => by
      rw [mem_closedBall, dist_eq_norm]; have := hzc z hz; nlinarith
    have hcmem : c ∈ closedBall c (d * l) := mem_closedBall_self (by positivity)
    have hσS : ∀ (S : Set (OneParticle d)), MeasurableSet S → ∀ f : OneParticle d → ℝ≥0∞,
        Measurable f → ∫⁻ z in S, f z ∂bpRef b = ∫⁻ z in S, ENNReal.ofReal (q z) * f z := by
      intro S hS f hf
      rw [bpRef_eq_dens hint, restrict_withDensity hS,
        lintegral_withDensity_eq_lintegral_mul _ (f := fun x => ENNReal.ofReal (q x))
          (by exact ENNReal.measurable_ofReal.comp hqm) hf]
      rfl
    -- (P1)
    have hP1 : ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bpRef b ≤
        ENNReal.ofReal (Eρ * q c) *
          ENNReal.ofReal ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s) := by
      rw [hσS C hCm _ hmeasf]
      have hsub : C ⊆ ball y (2 * d * l) := fun z hz => by
        rw [mem_ball, dist_eq_norm]
        have h1 := norm_add_le (z - c) (c - y)
        rw [show z - c + (c - y) = z - y by abel] at h1
        have := hzc z hz
        nlinarith
      calc ∫⁻ z in C, ENNReal.ofReal (q z) * ENNReal.ofReal (‖z - y‖ ^ (-s))
          ≤ ∫⁻ z in C, ENNReal.ofReal (Eρ * q c) * ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
            setLIntegral_mono' hCm fun z hz => by
              gcongr
              exact hρ z (hCball z hz) c hcmem
        _ = ENNReal.ofReal (Eρ * q c) * ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
            lintegral_const_mul _ hmeasf
        _ ≤ ENNReal.ofReal (Eρ * q c) *
              ∫⁻ z in ball y (2 * d * l), ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
            mul_le_mul_right (lintegral_mono_set hsub) _
        _ = _ := by rw [lintegral_ball_rpow hd hsd y (by positivity)]; rfl
    -- (P2)
    have : Nontrivial (OneParticle d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    set V := (volume (ball (0 : OneParticle d) 1)).toReal with hV
    have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
      measure_ball_lt_top.ne
    have hP2 : ENNReal.ofReal (Eρ⁻¹ * q c) * ENNReal.ofReal ((l / 2) ^ d * V) ≤ bpRef b C := by
      refine le_trans ?_ (measure_mono (ball_subset_cell L κ))
      rw [bpRef_eq_dens hint, withDensity_apply _ measurableSet_ball]
      calc ENNReal.ofReal (Eρ⁻¹ * q c) * ENNReal.ofReal ((l / 2) ^ d * V)
          = ∫⁻ _z in ball c (l / 2), ENNReal.ofReal (Eρ⁻¹ * q c) := by
            rw [setLIntegral_const, Measure.addHaar_ball volume c (by positivity),
              finrank_euclideanSpace_fin, hV,
              ENNReal.ofReal_mul (pow_nonneg (by positivity) _ : (0 : ℝ) ≤ (l / 2) ^ d),
              ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        _ ≤ ∫⁻ z in ball c (l / 2), ENNReal.ofReal (Real.exp (b z)) :=
            setLIntegral_mono' measurableSet_ball fun z hz => by
              refine ENNReal.ofReal_le_ofReal ?_
              have hz' : z ∈ closedBall c (d * l) := by
                rw [mem_ball] at hz; rw [mem_closedBall]; nlinarith
              have := hρ c hcmem z hz'
              rw [inv_mul_le_iff₀ hE]; exact this
    -- real comparison
    set t := (max ‖c - y‖ l) ^ (-s) with ht
    have hmaxle : max ‖c - y‖ l ≤ d * l := max_le hfar.le hdl
    have htge : (d * l) ^ (-s) ≤ t :=
      Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right hl0) hmaxle (by linarith)
    set An := Eρ ^ 2 * (2 * d) ^ ((d : ℝ) - s) * 2 ^ d * (d : ℝ) ^ s * unitRiesz d s / V with hAn
    have hAnK : An ≤ cellConstE d s Eρ := le_max_right _ _
    have hI0 := unitRiesz_nonneg (d := d) s
    have hd0 : (0 : ℝ) < d := by linarith
    have hkey : Eρ * q c * ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s) =
        An * (d * l) ^ (-s) * (Eρ⁻¹ * q c * ((l / 2) ^ d * V)) := by
      have e1 : (2 * d * l) ^ ((d : ℝ) - s) = (2 * d) ^ ((d : ℝ) - s) * (l ^ d * l ^ (-s)) := by
        rw [Real.mul_rpow (by positivity) hl0.le, Real.rpow_sub hl0, Real.rpow_natCast,
          Real.rpow_neg hl0.le, div_eq_mul_inv]
      have e2 : (d * l : ℝ) ^ (-s) = ((d : ℝ) ^ s)⁻¹ * l ^ (-s) := by
        rw [Real.mul_rpow hd0.le hl0.le, Real.rpow_neg hd0.le]
      have hds : (0 : ℝ) < (d : ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      rw [e1, e2, hAn, div_pow]
      field_simp
    have hY0 : 0 ≤ Eρ⁻¹ * q c * ((l / 2) ^ d * V) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hE.le) (hq0 c).le)
        (mul_nonneg (pow_nonneg (by positivity) _) hV0.le)
    have hAn0 : 0 ≤ An := by
      rw [hAn]; exact div_nonneg (mul_nonneg (by positivity) hI0) hV0.le
    have hreal : Eρ * q c * ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s) ≤
        cellConstE d s Eρ * t * (Eρ⁻¹ * q c * ((l / 2) ^ d * V)) := by
      rw [hkey]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hAnK htge (by positivity) (le_trans hAn0 hAnK))
        hY0
    calc ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bpRef b
        ≤ ENNReal.ofReal (Eρ * q c) *
          ENNReal.ofReal ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s) := hP1
      _ ≤ ENNReal.ofReal (cellConstE d s Eρ * t) *
          (ENNReal.ofReal (Eρ⁻¹ * q c) * ENNReal.ofReal ((l / 2) ^ d * V)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hE.le (hq0 c).le : 0 ≤ Eρ * q c),
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hE.le) (hq0 c).le : 0 ≤ Eρ⁻¹ * q c),
            ← ENNReal.ofReal_mul (mul_nonneg (le_trans hAn0 hAnK) ht0)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hreal])
      _ ≤ _ := mul_le_mul_right hP2 _

/-- `e^b` varies by at most `e^{2 d L}` on `B̄(c, d l)`, `l ≤ 1` (globally `L`-Lipschitz `b`). -/
lemma exp_ratio_ball {b : OneParticle d → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal b) (Lv : ℕ) (c : OneParticle d) :
    ∀ z ∈ closedBall c (d * side Lv), ∀ w ∈ closedBall c (d * side Lv),
      Real.exp (b z) ≤ Real.exp (2 * d * L) * Real.exp (b w) := by
  intro z hz w hw
  rw [mem_closedBall, dist_eq_norm] at hz hw
  have hl1 := side_le_one Lv
  have hzw : ‖z - w‖ ≤ 2 * d := by
    have := norm_sub_le (z - c) (w - c)
    rw [show z - c - (w - c) = z - w by abel] at this
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : (d : ℝ) * side Lv ≤ d := mul_le_of_le_one_right hd0 hl1
    linarith [norm_sub_rev w c]
  have hb : b z - b w ≤ L * ‖z - w‖ := by
    have := hLip.dist_le_mul z w
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0] at this
    linarith [le_abs_self (b z - b w)]
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-! ### Step 1: the normaliser -/

/-- `I_Q + 1 = ∫_{B₁} Q |w|^{-s} dw + 1`, `Q = densityBound d L`. -/
noncomputable def rowConst (d : ℕ) (s L : ℝ) : ℝ :=
  (∫ w, (ball (0 : OneParticle d) 1).indicator
    (fun w => densityBound d L * ‖w‖ ^ (-s)) w) + 1

/-- `∫⁻ U dσ` and `∫⁻_C U dσ` as sums over the other sites. -/
lemma lintegral_wsTagPot_eq {N : ℕ} {s bds β : ℝ} (hbds : 0 ≤ bds) (hβ : 0 ≤ β) (i : Fin N)
    (X : ParticleConfig d N) (μ : Measure (OneParticle d)) :
    ∫⁻ z, ENNReal.ofReal (wsTagPot s bds β i X z) ∂μ =
      ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N * bds) *
        ∫⁻ z, ENNReal.ofReal (‖z - ParticlePosition X j‖ ^ (-s)) ∂μ := by
  have hpt : ∀ z, ENNReal.ofReal (wsTagPot s bds β i X z) =
      ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N * bds) *
        ENNReal.ofReal (‖z - ParticlePosition X j‖ ^ (-s)) := by
    intro z
    unfold wsTagPot euG
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _))
        (mul_nonneg hbds (Real.rpow_nonneg (norm_nonneg _) _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) hbds)]
  have hmj : ∀ j, Measurable fun z : OneParticle d =>
      ENNReal.ofReal (‖z - ParticlePosition X j‖ ^ (-s)) := fun j =>
    ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).norm.pow_const _)
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun j _ => (hmj j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hmj j)

/-- `(#(univ.erase i)) · β/N ≤ β`. -/
lemma card_erase_mul_le {N : ℕ} (i : Fin N) {β : ℝ} (hβ : 0 ≤ β) :
    ((Finset.univ.erase i).card : ℝ) * (β / N) ≤ β := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Fin.pos i)
  have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  calc ((Finset.univ.erase i).card : ℝ) * (β / N) ≤ N * (β / N) :=
        mul_le_mul_of_nonneg_right hc (div_nonneg hβ hN.le)
    _ = β := by field_simp

/-- **Step 1** (`Z_{X,i} ≥ e^{-B b_{d,s} (I_Q + 1)}`). -/
theorem wsZLower : WSZLowerStmt := by
  intro d s bds hP B L C₁ κ α
  obtain ⟨hd2, hs1, hsd, hbds⟩ := hP
  have hd : 1 ≤ d := by omega
  have hs : 0 < s := by
    have : (0 : ℝ) ≤ (d : ℝ) - 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    linarith
  set I := rowConst d s L with hI
  set A := max B 0 * bds * I with hA
  have hI0 : 0 ≤ I := by
    rw [hI, rowConst]
    have : 0 ≤ ∫ w, (ball (0 : OneParticle d) 1).indicator
        (fun w => densityBound d L * ‖w‖ ^ (-s)) w := by
      by_cases hL : 0 ≤ L
      · refine integral_nonneg fun w => Set.indicator_nonneg (fun w _ => mul_nonneg ?_
          (Real.rpow_nonneg (norm_nonneg _) _)) w
        unfold densityBound
        exact div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      · refine integral_nonneg fun w => Set.indicator_nonneg (fun w _ => mul_nonneg ?_
          (Real.rpow_nonneg (norm_nonneg _) _)) w
        unfold densityBound
        exact div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    linarith
  have hA0 : 0 ≤ A := by positivity
  refine ⟨Real.exp (-A), Real.exp_pos _, ?_⟩
  intro N β hβ hβB b hb i X
  obtain ⟨hbs, ⟨hL0, hLip, hint, -⟩, -⟩ := hb
  have hσ : IsProbabilityMeasure (bpRef b) := bpRef_isProb hint
  have hbm : Measurable b := hbs.continuous.measurable
  -- the row integral
  have hrow : ∀ y : OneParticle d,
      ∫⁻ z, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bpRef b ≤ ENNReal.ofReal I := by
    intro y
    have hmeasf : Measurable fun z : OneParticle d => ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).norm.pow_const _)
    rw [bpRef_eq_dens hint, lintegral_withDensity_eq_lintegral_mul _
      (by exact ENNReal.measurable_ofReal.comp hbm.exp) hmeasf]
    exact lintegral_q_riesz_le hd hs.le hsd (q := fun x => Real.exp (b x))
      (fun x => (Real.exp_pos _).le) hint (exp_le_densityBound hd hL0 hLip hint) y
  have hU : ∫⁻ z, ENNReal.ofReal (wsTagPot s bds β i X z) ∂bpRef b ≤
      ENNReal.ofReal A * bpRef b Set.univ := by
    rw [measure_univ, mul_one, lintegral_wsTagPot_eq hbds.le hβ i X]
    calc ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N * bds) *
          ∫⁻ z, ENNReal.ofReal (‖z - ParticlePosition X j‖ ^ (-s)) ∂bpRef b
        ≤ ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N * bds) * ENNReal.ofReal I :=
          Finset.sum_le_sum fun j _ => mul_le_mul_right (hrow _) _
      _ = ENNReal.ofReal (((Finset.univ.erase i).card : ℝ) * (β / N) * bds * I) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal A := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := card_erase_mul_le i hβ
          have h2 : β ≤ max B 0 := hβB.trans (le_max_left _ _)
          rw [hA]
          have : ((Finset.univ.erase i).card : ℝ) * (β / N) * bds ≤ max B 0 * bds :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hbds.le
          exact mul_le_mul_of_nonneg_right this hI0
  have hJ := lintegral_exp_neg_ge (bpRef b) (measurable_wsTagPot s bds β i X)
    (wsTagPot_nonneg' hbds.le hβ i X) hA0 hU
  rw [measure_univ, mul_one] at hJ
  have hZ : ENNReal.ofReal (wsTagZ s bds β b i X) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-wsTagPot s bds β i X z)) ∂bpRef b :=
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_wsTagPot hbds.le hβ _ i X)
      (ae_of_all _ fun z => (Real.exp_pos _).le)
  rw [← hZ] at hJ
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => (Real.exp_pos _).le)).1 hJ

/-! ### Step 2: the cell lower bound -/

/-- **Step 2** (`c p_C ≤ ν_{X,i}(C)` under the truncated row bound). -/
theorem wsCellLower : WSCellLowerStmt := by
  intro d s bds hP B L C₁ κ α Cr D
  obtain ⟨c₀, hc₀, hZ⟩ := wsZLower d s bds hP B L C₁ κ α
  obtain ⟨hd2, hs1, hsd, hbds⟩ := hP
  have hd : 1 ≤ d := by omega
  have hs : 0 < s := by
    have : (0 : ℝ) ≤ (d : ℝ) - 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    linarith
  set Eρ := Real.exp (2 * d * max L 0) with hEρ
  have hE : 0 < Eρ := Real.exp_pos _
  set A₁ := cellConstE d s Eρ with hA₁
  have hA₁0 : 0 ≤ A₁ := cellConstE_nonneg d s Eρ
  set A := max B 0 * bds * A₁ * ((2 : ℝ) ^ D) ^ s * max Cr 0 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨Real.exp (-A), Real.exp_pos _, ?_⟩
  intro N J M₁ β hβ hβB b hb i X hX γ
  have hZb := hZ N β hβ hβB b hb i X
  obtain ⟨hbs, ⟨hL0, hLip, hint, -⟩, -⟩ := hb
  have hσ : IsProbabilityMeasure (bpRef b) := bpRef_isProb hint
  have hν : IsProbabilityMeasure (wsTagLaw s bds β b i X) :=
    isProb_wsTagLaw hbds.le hβ i X (hc₀.trans_le hZb)
  have hbm : Measurable b := hbs.continuous.measurable
  set Lv := J + D with hLv
  set C := dyadicCell d Lv γ with hC
  have hCm : MeasurableSet C := measurableSet_dyadicCell d Lv γ
  set c := cellCenter Lv γ with hc
  set Z := wsTagZ s bds β b i X with hZdef
  have hZ0 : 0 < Z := hc₀.trans_le hZb
  have hZ1 : Z ≤ 1 := by
    calc Z ≤ ∫ _z, (1 : ℝ) ∂bpRef b :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => (Real.exp_pos _).le)
            (integrable_const _) (Eventually.of_forall fun z =>
              exp_neg_wsTagPot_le_one hbds.le hβ i X z)
      _ = 1 := by simp
  -- the ratio on the cell ball
  have hρ : ∀ z ∈ closedBall c (d * side Lv), ∀ w ∈ closedBall c (d * side Lv),
      Real.exp (b z) ≤ Eρ * Real.exp (b w) := by
    intro z hz w hw
    have hLip' : LipschitzWith (max L 0).toNNReal b := by
      rwa [max_eq_left hL0]
    exact exp_ratio_ball (le_max_right L 0) hLip' Lv c z hz w hw
  -- the row sum at the cell center
  obtain ⟨-, hrow⟩ := hX
  have hrowc := hrow c
  have hN : (0 : ℝ) < N := by exact_mod_cast (Fin.pos i)
  have hsum : (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
      (max ‖c - ParticlePosition X j‖ (side Lv)) ^ (-s) ≤ ((2 : ℝ) ^ D) ^ s * max Cr 0 := by
    have h2D : (0 : ℝ) ≤ ((2 : ℝ) ^ D) ^ s := Real.rpow_nonneg (by positivity) _
    calc (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          (max ‖c - ParticlePosition X j‖ (side Lv)) ^ (-s)
        ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          ((2 : ℝ) ^ D) ^ s * (max ‖c - ParticlePosition X j‖ (side J)) ^ (-s) := by
          gcongr with j _
          exact max_side_rpow_le hs (norm_nonneg _) J D
      _ = ((2 : ℝ) ^ D) ^ s * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          (max ‖c - ParticlePosition X j‖ (side J)) ^ (-s)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrowc.trans (le_max_left _ _)) h2D
  -- Jensen on `σ|_C`
  have hU : ∫⁻ z, ENNReal.ofReal (wsTagPot s bds β i X z) ∂(bpRef b).restrict C ≤
      ENNReal.ofReal A * ((bpRef b).restrict C) Set.univ := by
    rw [Measure.restrict_apply_univ, lintegral_wsTagPot_eq hbds.le hβ i X]
    calc ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N * bds) *
          ∫⁻ z in C, ENNReal.ofReal (‖z - ParticlePosition X j‖ ^ (-s)) ∂bpRef b
        ≤ ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (β / N * bds) *
          (ENNReal.ofReal (A₁ * (max ‖c - ParticlePosition X j‖ (side Lv)) ^ (-s)) *
            bpRef b C) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_right
            (cell_avg_ws hd hs hsd hbm hint hE Lv γ hρ _) _
      _ = ENNReal.ofReal (β * bds * A₁ * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
            (max ‖c - ParticlePosition X j‖ (side Lv)) ^ (-s))) * bpRef b C := by
          simp_rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hβ hN.le) hbds.le)]
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg
            (mul_nonneg (div_nonneg hβ hN.le) hbds.le)
            (mul_nonneg hA₁0 (Real.rpow_nonneg (le_max_of_le_right (side_pos _).le) _))]
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ ENNReal.ofReal A * bpRef b C := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [hA]
          have hβ' : β ≤ max B 0 := hβB.trans (le_max_left _ _)
          have h1 : β * bds * A₁ ≤ max B 0 * bds * A₁ := by gcongr
          have h2 : 0 ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
              (max ‖c - ParticlePosition X j‖ (side Lv)) ^ (-s) :=
            mul_nonneg (inv_nonneg.2 hN.le) (Finset.sum_nonneg fun j _ =>
              Real.rpow_nonneg (le_max_of_le_right (side_pos _).le) _)
          calc β * bds * A₁ * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
                (max ‖c - ParticlePosition X j‖ (side Lv)) ^ (-s))
              ≤ max B 0 * bds * A₁ * (((2 : ℝ) ^ D) ^ s * max Cr 0) :=
                mul_le_mul h1 hsum h2 (by positivity)
            _ = _ := by ring
  have hJ := lintegral_exp_neg_ge ((bpRef b).restrict C) (measurable_wsTagPot s bds β i X)
    (wsTagPot_nonneg' hbds.le hβ i X) hA0 hU
  rw [Measure.restrict_apply_univ] at hJ
  -- `ν(C) ≥ ∫_C e^{-U} dσ`
  have hνC : ∫⁻ z in C, ENNReal.ofReal (Real.exp (-wsTagPot s bds β i X z)) ∂bpRef b ≤
      wsTagLaw s bds β b i X C := by
    rw [wsTagLaw, withDensity_apply _ hCm]
    refine setLIntegral_mono' hCm fun z _ => ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hZ0]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hZ1
  have hfin := hJ.trans hνC
  have := ENNReal.toReal_mono (measure_ne_top _ _) hfin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  exact this

end RieszPoincare.Providers.WSGrid
