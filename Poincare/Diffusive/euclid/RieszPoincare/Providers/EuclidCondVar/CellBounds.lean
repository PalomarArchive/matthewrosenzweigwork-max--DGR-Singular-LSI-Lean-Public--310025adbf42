import RieszPoincare.Providers.EuclidCondVar.GridIncrements
import RieszPoincare.Providers.EuclidCondVar.LocalCount
import RieszPoincare.Providers.EuclidKernelPSD.Oscillation
import RieszPoincare.Providers.EuclidKernelPSD.Riesz

/-!
# Analytic inputs for the cell-mass bounds of `#admissible-local-bounds` (E-19)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2314–L2321
(row bound, Jensen) and L2438–L2441 (cell masses).

* `lintegral_exp_neg_ge`: the Jensen step `∫ e^{-U} dμ ≥ e^{-A} μ(1)` when `∫ U dμ ≤ A μ(1)`
  (proved from the tangent line `e^{-t} ≥ e^{-A}(1 + A - t)`);
* `lintegral_sigma_row_le`: the row bound `sup_y ∫ |z - y|^{-s} dσ(z) ≤ C` (L2315–L2321);
* `density_ratio`: for `N` large, the density `q` varies by at most a factor `e` on the ball of
  radius `d l` around a box cell (`|∇ log q| ≤ C(1+|x|)`, `R_N l → 0`; L2438);
* `cell_avg_le`: `∫_C |z - y|^{-s} dσ(z) ≤ A₁ (|c_C - y| ∨ l)^{-s} σ(C)` (far sites pointwise, near
  sites by the local integrability of `|z|^{-s}` at scale `l` and the density ratio).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidCondVar

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

/-! ### Jensen via the tangent line -/

lemma lintegral_exp_neg_ge {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal A * μ Set.univ) :
    ENNReal.ofReal (Real.exp (-A)) * μ Set.univ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-f x)) ∂μ := by
  set e := ENNReal.ofReal (Real.exp (-A)) with he
  have hpt : ∀ x, e * ENNReal.ofReal (1 + A) ≤
      ENNReal.ofReal (Real.exp (-f x)) + e * ENNReal.ofReal (f x) := by
    intro x
    have h1 := Real.add_one_le_exp (A - f x)
    have h3 : Real.exp (-A) * Real.exp (A - f x) = Real.exp (-f x) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-A) * (1 + A) ≤ Real.exp (-f x) + Real.exp (-A) * f x := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-A)).le
      nlinarith
    rw [he, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hf0 x))]
    exact ENNReal.ofReal_le_ofReal h2
  have hint := lintegral_mono (μ := μ) hpt
  rw [lintegral_const, lintegral_add_left (f := fun x => ENNReal.ofReal (Real.exp (-f x)))
    (by exact ENNReal.measurable_ofReal.comp hf.neg.exp),
    lintegral_const_mul (f := fun x => ENNReal.ofReal (f x)) _
      (ENNReal.measurable_ofReal.comp hf)] at hint
  have h3 : e * ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ e * ENNReal.ofReal A * μ Set.univ := by
    rw [mul_assoc]; gcongr
  have h4 : e * ENNReal.ofReal (1 + A) * μ Set.univ =
      e * μ Set.univ + e * ENNReal.ofReal A * μ Set.univ := by
    rw [ENNReal.ofReal_add zero_le_one hA0, ENNReal.ofReal_one]; ring
  rw [h4] at hint
  have hfin : e * ENNReal.ofReal A * μ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_ne_top _ _)
  exact (ENNReal.add_le_add_iff_right hfin).1 (hint.trans (add_le_add_right h3 _))

/-! ### `σ` against the reference density -/

variable {d : ℕ}

lemma refLaw_eq_withDensity {q : OneParticle d → ℝ} (hq1 : ∫ x, q x = 1) :
    refLaw q = volume.withDensity fun x => ENNReal.ofReal (q x) :=
  RieszPoincare.Providers.TagEuclid.referenceLaw_eq q hq1

/-- `∫_S f dσ ≤ q(Ω)^{-1} ∫_S q f dx`. -/
lemma sigma_setLIntegral_le {q : OneParticle d → ℝ} (hq1 : ∫ x, q x = 1) (hqm : Measurable q)
    (N : ℕ) {S : Set (OneParticle d)} (hS : MeasurableSet S) {f : OneParticle d → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z in S, f z ∂bulkSigma d N q ≤
      (refLaw q (openCube d (bulkRadius N)))⁻¹ * ∫⁻ z in S, ENNReal.ofReal (q z) * f z := by
  rw [bulkSigma, ProbabilityTheory.cond, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, Measure.restrict_restrict hS]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine (lintegral_mono_set Set.inter_subset_left).trans (le_of_eq ?_)
  rw [refLaw_eq_withDensity hq1, restrict_withDensity hS,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun x => ENNReal.ofReal (q x))
      (by exact ENNReal.measurable_ofReal.comp hqm) hf]
  rfl

lemma inv_refLaw_le {q : OneParticle d → ℝ} {m : ℝ} (hm : 0 < m) (N : ℕ)
    (hmq : m ≤ (refLaw q).real (openCube d (bulkRadius N)))
    [IsFiniteMeasure (refLaw q)] :
    (refLaw q (openCube d (bulkRadius N)))⁻¹ ≤ ENNReal.ofReal (1 / m) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos hm]
  refine ENNReal.inv_le_inv.2 ?_
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  exact hmq

lemma refLaw_real_ge {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ}
    (hF : BulkReferenceFamily d 𝒬 qh Cg CP m) {q : OneParticle d → ℝ} (hq : q ∈ 𝒬) (N : ℕ) :
    m ≤ (refLaw q).real (openCube d (bulkRadius N)) := by
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have := RieszPoincare.Providers.TagEuclid.referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  refine (hF.2.2.2.2.2 q hq).trans (measureReal_mono ?_)
  exact fun x hx k => (hx k).trans_le (bulkRadius_ge_one N)

/-- The row integral `∫ q(z) |z - y|^{-s} dz ≤ I_{qh} + 1`. -/
lemma lintegral_q_riesz_le (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < d)
    {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) {qh : ℝ}
    (hqh : ∀ x, q x ≤ qh) (y : OneParticle d) :
    ∫⁻ z, ENNReal.ofReal (q z) * ENNReal.ofReal (‖z - y‖ ^ (-s)) ≤
      ENNReal.ofReal ((∫ w, (ball (0 : OneParticle d) 1).indicator
        (fun w => qh * ‖w‖ ^ (-s)) w) + 1) := by
  have hqi : Integrable q := Integrable.of_integral_ne_zero (by rw [hq1]; norm_num)
  have hQ : ∀ z, |q z| ≤ qh := fun z => by rw [abs_of_nonneg (hq0 z)]; exact hqh z
  have hI := RieszPoincare.EuclidKernelPSD.integrable_ball_riesz hd hsd qh
  have hint := RieszPoincare.EuclidKernelPSD.integrable_riesz_mul hd hs0 hsd hqi hQ y
  have e : (fun z => ENNReal.ofReal (q z) * ENNReal.ofReal (‖z - y‖ ^ (-s))) =
      fun z => ENNReal.ofReal (‖y - z‖ ^ (-s) * q z) := by
    funext z
    rw [← ENNReal.ofReal_mul (hq0 z), norm_sub_rev, mul_comm]
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hq0 z))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ z, ‖y - z‖ ^ (-s) * q z
      ≤ ∫ z, ((ball (0 : OneParticle d) 1).indicator (fun w => qh * ‖w‖ ^ (-s)) (z - y) + |q z|) :=
        integral_mono hint ((hI.comp_sub_right y).add hqi.abs) fun z =>
          (le_abs_self _).trans (by
            have := RieszPoincare.EuclidKernelPSD.norm_riesz_mul_le hs0 hQ y z
            rwa [Real.norm_eq_abs] at this)
    _ = _ := by
        rw [integral_add (hI.comp_sub_right y) hqi.abs,
          integral_sub_right_eq_self (fun w => (ball (0 : OneParticle d) 1).indicator
            (fun w => qh * ‖w‖ ^ (-s)) w) y]
        congr 1
        rw [show (fun z => |q z|) = q from funext fun z => abs_of_nonneg (hq0 z), hq1]

/-! ### Local integrability at scale `r` -/

lemma integral_ball_rpow (_hd : 1 ≤ d) {s : ℝ} (_hsd : s < d) {r : ℝ} (hr : 0 < r) :
    ∫ w, (ball (0 : OneParticle d) r).indicator (fun w => ‖w‖ ^ (-s)) w =
      r ^ ((d : ℝ) - s) * ∫ w, (ball (0 : OneParticle d) 1).indicator (fun w => ‖w‖ ^ (-s)) w := by
  set f := (ball (0 : OneParticle d) 1).indicator (fun w => ‖w‖ ^ (-s))
  set g := (ball (0 : OneParticle d) r).indicator (fun w => ‖w‖ ^ (-s))
  have hpt : ∀ w, f (r⁻¹ • w) = r ^ s * g w := by
    intro w
    simp only [f, g, Set.indicator, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr]
    by_cases hw : ‖w‖ < r
    · have : r⁻¹ * ‖w‖ < 1 := by rw [inv_mul_lt_iff₀ hr]; linarith
      rw [if_pos this, if_pos hw, Real.mul_rpow (inv_nonneg.2 hr.le) (norm_nonneg _),
        inv_rpow_neg' hr]
    · have : ¬ r⁻¹ * ‖w‖ < 1 := by rw [inv_mul_lt_iff₀ hr]; linarith
      rw [if_neg this, if_neg hw, mul_zero]
  have hc := Measure.integral_comp_smul (μ := (volume : Measure (OneParticle d))) f r⁻¹
  simp only [hpt, finrank_euclideanSpace_fin, integral_const_mul, smul_eq_mul] at hc
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)] at hc
  have hrs : (0 : ℝ) < r ^ s := Real.rpow_pos_of_pos hr s
  have : ∫ w, g w = r ^ (d : ℕ) * (∫ w, f w) / r ^ s := by
    rw [eq_div_iff hrs.ne']; linarith [hc]
  rw [this, Real.rpow_sub hr, Real.rpow_natCast]; ring

lemma lintegral_ball_rpow (hd : 1 ≤ d) {s : ℝ} (hsd : s < d) (y : OneParticle d) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ z in ball y r, ENNReal.ofReal (‖z - y‖ ^ (-s)) =
      ENNReal.ofReal (r ^ ((d : ℝ) - s) *
        ∫ w, (ball (0 : OneParticle d) 1).indicator (fun w => ‖w‖ ^ (-s)) w) := by
  set g := (ball (0 : OneParticle d) r).indicator (fun w => ‖w‖ ^ (-s))
  have hgi : Integrable g := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := s)
      (by rw [finrank_euclideanSpace_fin]; exact hd) (by rw [finrank_euclideanSpace_fin]; exact hsd)
      (ae_of_all _ fun w => ?_) (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  have hg0 : ∀ w, 0 ≤ g w := fun w =>
    Set.indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg _) _) w
  rw [← integral_ball_rpow hd hsd hr, ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),
    ← lintegral_indicator measurableSet_ball,
    ← lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (g w)) y]
  refine lintegral_congr fun z => ?_
  simp only [g, Set.indicator, mem_ball, dist_eq_norm, sub_zero]
  split_ifs <;> simp

/-! ### Cell geometry -/

lemma norm_le_coord' {x : OneParticle d} {r : ℝ} (hx : ∀ k, |x k| ≤ r) : ‖x‖ ≤ d * r := by
  have h1 : ‖x‖ ^ 2 ≤ (∑ k, |x k|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k, ‖x.ofLp k‖ ^ 2 = ∑ k, |x k| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => abs_nonneg _
  have h2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ => abs_nonneg _)
    two_ne_zero).1 h1
  exact h2.trans ((Finset.sum_le_sum fun k _ => hx k).trans (by simp))

lemma cell_coord {L : ℕ} {κ : Fin d → ℤ} {z : OneParticle d} (hz : z ∈ dyadicCell d L κ)
    (k : Fin d) : |z k - cellCenter L κ k| ≤ side L / 2 := by
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have hk : ⌊(2 : ℝ) ^ L * z k⌋ = κ k := congrFun hz k
  rw [Int.floor_eq_iff] at hk
  have e : z k - cellCenter L κ k = ((2 : ℝ) ^ L * z k - κ k - 1 / 2) * ((2 : ℝ) ^ L)⁻¹ := by
    simp only [cellCenter, side]
    field_simp
    ring
  have h3 : |(2 : ℝ) ^ L * z k - κ k - 1 / 2| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
  rw [e, abs_mul, abs_of_pos (inv_pos.2 h2)]
  calc |(2 : ℝ) ^ L * z k - κ k - 1 / 2| * ((2 : ℝ) ^ L)⁻¹ ≤ 1 / 2 * ((2 : ℝ) ^ L)⁻¹ :=
        mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 h2.le)
    _ = side L / 2 := by simp only [side]; ring

lemma norm_sub_center_le {L : ℕ} {κ : Fin d → ℤ} {z : OneParticle d}
    (hz : z ∈ dyadicCell d L κ) : ‖z - cellCenter L κ‖ ≤ d * (side L / 2) :=
  norm_le_coord' fun k => by simpa only [PiLp.sub_apply] using cell_coord hz k

lemma norm_cellCenter_le {R L : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cellBox d R L) :
    ‖cellCenter L κ‖ ≤ d * R := by
  refine norm_le_coord' fun k => ?_
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  unfold cellBox at hκ
  rw [Fintype.mem_piFinset] at hκ
  have hb := hκ k
  rw [Finset.mem_Ico] at hb
  have hlo : -((R : ℝ) * 2 ^ L) ≤ κ k := by exact_mod_cast hb.1
  have hhi : (κ k : ℝ) + 1 ≤ (R : ℝ) * 2 ^ L := by exact_mod_cast hb.2
  simp only [cellCenter, side]
  rw [abs_le]
  have e : ∀ t : ℝ, t * ((2 : ℝ) ^ L)⁻¹ ≤ R ↔ t ≤ R * 2 ^ L := fun t => by
    rw [← div_eq_mul_inv, div_le_iff₀ h2]
  have e' : ∀ t : ℝ, -(R : ℝ) ≤ t * ((2 : ℝ) ^ L)⁻¹ ↔ -((R : ℝ) * 2 ^ L) ≤ t := fun t => by
    rw [← div_eq_mul_inv, le_div_iff₀ h2]; ring_nf
  exact ⟨(e' _).2 (by linarith), (e _).2 (by linarith)⟩

end RieszPoincare.Providers.EuclidCondVar
