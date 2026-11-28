import RieszPoincare.Providers.EuclidPosCore.Mollify

set_option autoImplicit false

/-!
# Harnack bound by mollification of the measure (sub-lane 4b, first half)

Source: §4.6 L3542–L3549 ("mollify … `|∇μ_ε| ≤ K_R μ_ε` … a locally bounded and positive
density").  Generic setting: a finite measure `μ` on `ℝ^d` and a field `G`, bounded on balls,
with `∇μ = Gμ` in distributions:
`∫ ∂_w ψ dμ = −∫ ψ ⟪G, w⟫ dμ` for all smooth compactly supported `ψ`.

* `mmol μ n x = ∫ η_n(x − y) dμ(y)` is differentiable with `∂_w mmol = ∫ η_n(x−y)⟪G y, w⟫ dμ`,
  hence `‖D mmol‖ ≤ K_{R+1} mmol` on `B_R`.
* Harnack (`mmol_le_exp_mul`): `log(mmol + δ)` is `K`-Lipschitz on `B_R` for every `δ > 0`, so
  `mmol x ≤ e^{2KR} mmol y` on `B_R` (no Gronwall needed).
* Averaging over `B_R` and Tonelli: `mmol ≤ C_R` on `B_R` uniformly in `n`; then
  `μ(K) ≤ C_R |cthickening δ K|` for compact `K`, `δ → 0`, and inner regularity give `μ ≪ dx`
  (`absCont_of_weakEq`).
* Lower bound (`dens_lower_of_weakEq`): `mmol ≥ c_R > 0` on `B_R` and `mmol n = φₙ * ρ → ρ` a.e.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.MarkLog

open RieszPoincare.EuclidPosCore RieszPoincare.EuclidStationary

variable {d : ℕ}

/-- The mollification of a measure, `x ↦ ∫ η_n(x − y) dμ(y)`. -/
noncomputable def mmol (μ : Measure (OneParticle d)) (n : ℕ) (x : OneParticle d) : ℝ :=
  ∫ y, eta n (x - y) ∂μ

lemma eta_eq_zero_of_rOut_le {n : ℕ} {z : OneParticle d} (hz : (stdBump (d := d) n).rOut ≤ ‖z‖) :
    eta n z = 0 := by
  have : z ∉ Function.support (eta (d := d) n) := by
    rw [eta, (stdBump n).support_normed_eq, mem_ball_zero_iff, not_lt]
    exact hz
  simpa using this

lemma integrable_of_bdd {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {f : OneParticle d → E}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf (ae_of_all _ hC)

lemma exists_eta_abs_le (n : ℕ) : ∃ C, ∀ x : OneParticle d, ‖eta n x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_eta_le (d := d) n
  exact ⟨C, fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (eta_nonneg _ _)]; exact hC x⟩

lemma integrable_eta_sub_measure (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (n : ℕ)
    (x : OneParticle d) : Integrable (fun y => eta n (x - y)) μ := by
  obtain ⟨C, hC⟩ := exists_eta_abs_le (d := d) n
  exact integrable_of_bdd (eta_sub_continuous n x).aestronglyMeasurable fun y => hC _

lemma mmol_nonneg (μ : Measure (OneParticle d)) (n : ℕ) (x : OneParticle d) :
    0 ≤ mmol μ n x :=
  integral_nonneg fun _y => eta_nonneg _ _

lemma hasFDerivAt_eta_sub (n : ℕ) (a x : OneParticle d) :
    HasFDerivAt (fun x => eta n (x - a)) (fderiv ℝ (eta (d := d) n) (x - a)) x := by
  have h1 := ((eta_contDiff (d := d) n).differentiable (by simp) (x - a)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : OneParticle d => x - a)
      (ContinuousLinearMap.id ℝ (OneParticle d)) x := (hasFDerivAt_id x).sub_const a
  have h := h1.comp x h2
  rw [ContinuousLinearMap.comp_id] at h
  exact h

lemma exists_fderiv_eta_le (n : ℕ) : ∃ C, ∀ x : OneParticle d, ‖fderiv ℝ (eta n) x‖ ≤ C :=
  ((eta_contDiff (d := d) n).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((eta_hasCompactSupport n).fderiv (𝕜 := ℝ))

lemma continuous_fderiv_eta (n : ℕ) : Continuous (fderiv ℝ (eta (d := d) n)) :=
  (eta_contDiff (d := d) n).continuous_fderiv (by simp)

lemma hasFDerivAt_mmol (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (n : ℕ)
    (x : OneParticle d) :
    HasFDerivAt (mmol μ n) (∫ y, fderiv ℝ (eta (d := d) n) (x - y) ∂μ) x := by
  obtain ⟨C, hC⟩ := exists_fderiv_eta_le (d := d) n
  have hF'm : AEStronglyMeasurable (fun y => fderiv ℝ (eta (d := d) n) (x - y)) μ :=
    ((continuous_fderiv_eta n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun x y => eta n (x - y)) (F' := fun x y => fderiv ℝ (eta (d := d) n) (x - y))
    (bound := fun _ => C) (s := univ) univ_mem
    (Eventually.of_forall fun x => (eta_sub_continuous n x).aestronglyMeasurable)
    (integrable_eta_sub_measure μ n x) hF'm (ae_of_all _ fun y z _ => hC _)
    (integrable_const C) (ae_of_all _ fun y z _ => hasFDerivAt_eta_sub n y z)

/-- The distributional equation `∇μ = Gμ`. -/
def WeakEqMeasure (μ : Measure (OneParticle d)) (G : OneParticle d → OneParticle d) : Prop :=
  ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
    ∫ y, fderiv ℝ ψ y w ∂μ = -∫ y, ψ y * ⟪G y, w⟫ ∂μ

lemma fderiv_mmol_apply {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G) (n : ℕ) (x w : OneParticle d) :
    fderiv ℝ (mmol μ n) x w = ∫ y, eta n (x - y) * ⟪G y, w⟫ ∂μ := by
  obtain ⟨C, hC⟩ := exists_fderiv_eta_le (d := d) n
  have hint : Integrable (fun y => fderiv ℝ (eta (d := d) n) (x - y)) μ :=
    integrable_of_bdd
      ((continuous_fderiv_eta n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      fun y => hC _
  rw [(hasFDerivAt_mmol μ n x).fderiv, ContinuousLinearMap.integral_apply hint]
  set ψ : OneParticle d → ℝ := fun y => eta n (x - y) with hψ
  have hψc : ContDiff ℝ ∞ ψ := (eta_contDiff n).comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport ψ := eta_sub_hasCompactSupport n x
  have hψd : ∀ y, fderiv ℝ ψ y w = -(fderiv ℝ (eta (d := d) n) (x - y) w) := by
    intro y
    have h1 : HasFDerivAt (fun y : OneParticle d => x - y)
        (-(ContinuousLinearMap.id ℝ (OneParticle d))) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have hd : HasFDerivAt ψ ((fderiv ℝ (eta (d := d) n) (x - y)).comp
        (-(ContinuousLinearMap.id ℝ (OneParticle d)))) y :=
      ((eta_contDiff (d := d) n).differentiable (by simp) (x - y)).hasFDerivAt.comp y h1
    rw [hd.fderiv]
    simp
  have hz := hW ψ hψc hψs w
  simp only [hψd, integral_neg, neg_inj] at hz
  exact hz

/-- `‖D mmol(x)‖ ≤ K mmol(x)` on `B_R` when `‖G‖ ≤ K` on `B̄_{R+1}`. -/
lemma norm_fderiv_mmol_le {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G) {R K : ℝ} (hK0 : 0 ≤ K)
    (hGK : ∀ y : OneParticle d, ‖y‖ ≤ R + 1 → ‖G y‖ ≤ K) (n : ℕ) {x : OneParticle d}
    (hx : x ∈ ball (0 : OneParticle d) R) :
    ‖fderiv ℝ (mmol μ n) x‖ ≤ K * mmol μ n x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (mmol_nonneg _ _ _)) fun w => ?_
  rw [fderiv_mmol_apply hW n x w]
  have hb : Integrable (fun y => eta n (x - y) * (K * ‖w‖)) μ :=
    (integrable_eta_sub_measure μ n x).mul_const _
  refine (norm_integral_le_of_norm_le hb (ae_of_all _ fun y => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (eta_nonneg _ _)]
    by_cases hxy : ‖x - y‖ < 1
    · refine mul_le_mul_of_nonneg_left ?_ (eta_nonneg _ _)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hGK y ?_)
        (norm_nonneg _))
      rw [mem_ball_zero_iff] at hx
      have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [← norm_neg (y - x), neg_sub] at this
        linarith
      linarith
    · rw [eta_eq_zero n (not_lt.1 hxy)]; simp
  · rw [integral_mul_const]; simp only [mmol]; ring

/-- **Harnack inequality** for the mollified measure. -/
lemma mmol_le_exp_mul {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G) {R K : ℝ} (hK0 : 0 ≤ K)
    (hGK : ∀ y : OneParticle d, ‖y‖ ≤ R + 1 → ‖G y‖ ≤ K) (n : ℕ) {x y : OneParticle d}
    (hx : x ∈ ball (0 : OneParticle d) R) (hy : y ∈ ball (0 : OneParticle d) R) :
    mmol μ n x ≤ Real.exp (K * (2 * R)) * mmol μ n y := by
  set f := mmol μ n with hf
  set e := Real.exp (K * (2 * R)) with he
  have he0 : 0 < e := Real.exp_pos _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / e with hδ
  have hδ0 : 0 < δ := div_pos hε he0
  have hfd : ∀ z, HasFDerivAt (fun z => f z + δ) (fderiv ℝ f z) z := fun z =>
    ((hasFDerivAt_mmol μ n z).differentiableAt.hasFDerivAt).add_const δ
  have hpos : ∀ z, 0 < f z + δ := fun z => by linarith [mmol_nonneg μ n z]
  have hlogd : ∀ z, HasFDerivAt (fun z => Real.log (f z + δ))
      ((f z + δ)⁻¹ • fderiv ℝ f z) z := fun z => (hfd z).log (hpos z).ne'
  have hlip : ‖Real.log (f x + δ) - Real.log (f y + δ)‖ ≤ K * ‖x - y‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := ball (0 : OneParticle d) R)
      (f := fun z => Real.log (f z + δ)) (fun z _ => (hlogd z).differentiableAt)
      (fun z hz => ?_) (convex_ball _ _) hy hx
    rw [(hlogd z).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos z)),
      inv_mul_le_iff₀ (hpos z)]
    have h1 := norm_fderiv_mmol_le hW hK0 hGK n hz
    have h2 := mmol_nonneg μ n z
    nlinarith
  have hxy : ‖x - y‖ ≤ 2 * R := by
    rw [mem_ball_zero_iff] at hx hy
    have := norm_sub_le x y
    linarith
  have hlog : Real.log (f x + δ) ≤ Real.log (f y + δ) + K * (2 * R) := by
    have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hlip)
    have h2 : K * ‖x - y‖ ≤ K * (2 * R) := mul_le_mul_of_nonneg_left hxy hK0
    linarith
  have hexp : f x + δ ≤ (f y + δ) * e := by
    have := Real.exp_le_exp.2 hlog
    rwa [Real.exp_add, Real.exp_log (hpos x), Real.exp_log (hpos y)] at this
  have heδ : e * δ = ε := by rw [hδ]; field_simp
  nlinarith

/-! ### Tonelli -/

lemma ofReal_mmol (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (n : ℕ) (x : OneParticle d) :
    ENNReal.ofReal (mmol μ n x) = ∫⁻ y, ENNReal.ofReal (eta n (x - y)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_eta_sub_measure μ n x)
    (ae_of_all _ fun _y => eta_nonneg _ _)

lemma setLIntegral_mmol (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (n : ℕ)
    (S : Set (OneParticle d)) :
    ∫⁻ x in S, ENNReal.ofReal (mmol μ n x) =
      ∫⁻ y, (∫⁻ x in S, ENNReal.ofReal (eta n (x - y))) ∂μ := by
  simp_rw [ofReal_mmol]
  have hc : Continuous (Function.uncurry fun (x y : OneParticle d) =>
      ENNReal.ofReal (eta (d := d) n (x - y))) :=
    ENNReal.continuous_ofReal.comp
      ((eta_contDiff (d := d) n).continuous.comp (continuous_fst.sub continuous_snd))
  exact lintegral_lintegral_swap (μ := volume.restrict S) (ν := μ)
    (f := fun x y => ENNReal.ofReal (eta (d := d) n (x - y))) hc.measurable.aemeasurable

lemma lintegral_eta_sub (n : ℕ) (y : OneParticle d) :
    ∫⁻ x, ENNReal.ofReal (eta n (x - y)) = 1 := by
  have h := lintegral_sub_right_eq_self (μ := (volume : Measure (OneParticle d)))
    (fun x => ENNReal.ofReal (eta (d := d) n x)) y
  rw [h, ← ofReal_integral_eq_lintegral_ofReal (eta_integrable n)
    (ae_of_all _ fun x => eta_nonneg _ _), integral_eta, ENNReal.ofReal_one]

lemma setLIntegral_eta_sub_le (n : ℕ) (S : Set (OneParticle d)) (y : OneParticle d) :
    ∫⁻ x in S, ENNReal.ofReal (eta n (x - y)) ≤ 1 :=
  (setLIntegral_le_lintegral _ _).trans (lintegral_eta_sub n y).le

lemma setLIntegral_eta_sub_eq (n : ℕ) {S : Set (OneParticle d)} {y : OneParticle d}
    (hS : ∀ x, ‖x - y‖ < (stdBump (d := d) n).rOut → x ∈ S) :
    ∫⁻ x in S, ENNReal.ofReal (eta n (x - y)) = 1 := by
  rw [setLIntegral_eq_of_support_subset, lintegral_eta_sub]
  intro x hx
  by_contra hxS
  apply hx
  have : (stdBump (d := d) n).rOut ≤ ‖x - y‖ := not_lt.1 fun h => hxS (hS x h)
  simp [eta_eq_zero_of_rOut_le this]

lemma lintegral_inner_le_measure (μ : Measure (OneParticle d)) (n : ℕ)
    (S : Set (OneParticle d)) :
    ∫⁻ y, (∫⁻ x in S, ENNReal.ofReal (eta n (x - y))) ∂μ ≤ μ univ := by
  have h : ∀ y, ∫⁻ x in S, ENNReal.ofReal (eta (d := d) n (x - y)) ≤ 1 :=
    fun y => setLIntegral_eta_sub_le n S y
  calc ∫⁻ y, (∫⁻ x in S, ENNReal.ofReal (eta n (x - y))) ∂μ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂μ :=
        lintegral_mono (f := fun y => ∫⁻ x in S, ENNReal.ofReal (eta (d := d) n (x - y)))
          (g := fun _ => 1) h
    _ = μ univ := by rw [lintegral_one]

lemma measure_le_lintegral_inner (μ : Measure (OneParticle d)) (n : ℕ)
    {S T : Set (OneParticle d)} (hT : MeasurableSet T)
    (hTS : ∀ y ∈ T, ∀ x, ‖x - y‖ < (stdBump (d := d) n).rOut → x ∈ S) :
    μ T ≤ ∫⁻ y, (∫⁻ x in S, ENNReal.ofReal (eta n (x - y))) ∂μ := by
  have h : ∀ y, T.indicator (1 : OneParticle d → ℝ≥0∞) y ≤
      ∫⁻ x in S, ENNReal.ofReal (eta (d := d) n (x - y)) := by
    intro y
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy, Pi.one_apply, setLIntegral_eta_sub_eq n (hTS y hy)]
    · rw [indicator_of_notMem hy]; exact zero_le
  rw [← lintegral_indicator_one hT]
  exact lintegral_mono (f := fun y => T.indicator (1 : OneParticle d → ℝ≥0∞) y)
    (g := fun y => ∫⁻ x in S, ENNReal.ofReal (eta (d := d) n (x - y))) h

/-! ### Upper and lower bounds -/

lemma exists_bound_nonneg {G : OneParticle d → OneParticle d}
    (hGK : ∀ R : ℝ, ∃ K : ℝ, ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K := by
  obtain ⟨K, hK⟩ := hGK R
  exact ⟨max K 0, le_max_right _ _, fun y hy => (hK y hy).trans (le_max_left _ _)⟩

/-- **Uniform upper bound** of the mollified measure on a ball. -/
lemma mmol_upper {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G)
    (hGK : ∀ R : ℝ, ∃ K : ℝ, ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (n : ℕ) (x : OneParticle d), x ∈ ball (0 : OneParticle d) R →
      ENNReal.ofReal (mmol μ n x) ≤ C := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_nonneg hGK (R + 1)
  set e := Real.exp (K * (2 * R)) with he
  have hB0 : volume (ball (0 : OneParticle d) R) ≠ 0 := (measure_ball_pos volume _ hR).ne'
  have hBt : volume (ball (0 : OneParticle d) R) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨ENNReal.ofReal e * μ univ / volume (ball (0 : OneParticle d) R),
    (ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      hB0).ne, fun n x hx => ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBt)]
  calc ENNReal.ofReal (mmol μ n x) * volume (ball (0 : OneParticle d) R)
      = ∫⁻ _y in ball (0 : OneParticle d) R, ENNReal.ofReal (mmol μ n x) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ y in ball (0 : OneParticle d) R, ENNReal.ofReal e * ENNReal.ofReal (mmol μ n y) := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (mmol_le_exp_mul hW hK0 hK n hx hy)
    _ = ENNReal.ofReal e * ∫⁻ y in ball (0 : OneParticle d) R, ENNReal.ofReal (mmol μ n y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal e * μ univ := by
        rw [setLIntegral_mmol]
        exact mul_le_mul' le_rfl (lintegral_inner_le_measure μ n _)

/-- **Lower bound** of the mollified measure on a ball. -/
lemma mmol_lower {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G) {R K : ℝ} (hK0 : 0 ≤ K)
    (hGK : ∀ y : OneParticle d, ‖y‖ ≤ R + 1 → ‖G y‖ ≤ K) (n : ℕ) {x : OneParticle d}
    (hx : x ∈ ball (0 : OneParticle d) R) :
    μ (ball (0 : OneParticle d) (R - 1)) ≤
      ENNReal.ofReal (Real.exp (K * (2 * R))) * volume (ball (0 : OneParticle d) R) *
        ENNReal.ofReal (mmol μ n x) := by
  calc μ (ball (0 : OneParticle d) (R - 1))
      ≤ ∫⁻ y, (∫⁻ z in ball (0 : OneParticle d) R, ENNReal.ofReal (eta n (z - y))) ∂μ := by
        refine measure_le_lintegral_inner μ n measurableSet_ball fun y hy z hz => ?_
        rw [mem_ball_zero_iff] at hy ⊢
        have h1 := stdBump_rOut_le_one (d := d) n
        have : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by
          have := norm_sub_norm_le z y
          linarith
        linarith
    _ = ∫⁻ y in ball (0 : OneParticle d) R, ENNReal.ofReal (mmol μ n y) :=
        (setLIntegral_mmol μ n _).symm
    _ ≤ ∫⁻ _y in ball (0 : OneParticle d) R,
          ENNReal.ofReal (Real.exp (K * (2 * R))) * ENNReal.ofReal (mmol μ n x) := by
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (mmol_le_exp_mul hW hK0 hGK n hy hx)
    _ = _ := by rw [setLIntegral_const]; ring

/-! ### Absolute continuity -/

lemma exists_rOut_lt {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, (stdBump (d := d) n).rOut < δ :=
  ((stdBump_rOut_tendsto (d := d)).eventually (gt_mem_nhds hδ)).exists

/-- `μ(K) ≤ C |K|` for compact `K ⊆ B_R`. -/
lemma measure_compact_le {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G)
    (hGK : ∀ R : ℝ, ∃ K : ℝ, ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ Kc : Set (OneParticle d), IsCompact Kc →
      Kc ⊆ ball (0 : OneParticle d) R → μ Kc ≤ C * volume Kc := by
  obtain ⟨C, hC, hCb⟩ := mmol_upper hW hGK hR
  refine ⟨C, hC, fun Kc hKc hKR => ?_⟩
  obtain ⟨δ₀, hδ₀, hδ₀R⟩ := hKc.exists_cthickening_subset_open isOpen_ball hKR
  have hstep : ∀ δ : ℝ, 0 < δ → δ < δ₀ → μ Kc ≤ C * volume (cthickening δ Kc) := by
    intro δ hδ hδ1
    obtain ⟨n, hn⟩ := exists_rOut_lt (d := d) hδ
    set U := cthickening δ Kc with hU
    have hUm : MeasurableSet U := isClosed_cthickening.measurableSet
    have hUB : U ⊆ ball (0 : OneParticle d) R :=
      (cthickening_mono hδ1.le Kc).trans hδ₀R
    calc μ Kc ≤ ∫⁻ y, (∫⁻ x in U, ENNReal.ofReal (eta n (x - y))) ∂μ := by
          refine measure_le_lintegral_inner μ n hKc.measurableSet fun y hy x hx => ?_
          exact mem_cthickening_of_dist_le x y δ Kc hy
            (by rw [dist_eq_norm]; linarith)
      _ = ∫⁻ x in U, ENNReal.ofReal (mmol μ n x) := (setLIntegral_mmol μ n U).symm
      _ ≤ ∫⁻ _x in U, C := setLIntegral_mono' hUm fun x hx => hCb n x (hUB hx)
      _ = C * volume U := setLIntegral_const _ _
  have ht := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure (OneParticle d)))
    hKc
  have ht' := ENNReal.Tendsto.const_mul (ht.mono_left nhdsWithin_le_nhds) (Or.inr hC)
    (a := C) (f := 𝓝[>] (0 : ℝ))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  exact hstep δ hδ.1 hδ.2

/-- **Absolute continuity** (`β = 0`, source L3542–L3549): a finite measure with `∇μ = Gμ`
weakly, `G` bounded on balls, is absolutely continuous. -/
theorem absCont_of_weakEq {μ : Measure (OneParticle d)} [IsFiniteMeasure μ]
    {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G)
    (hGK : ∀ R : ℝ, ∃ K : ℝ, ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K) : μ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hR : ∀ k : ℕ, μ (A ∩ ball (0 : OneParticle d) ((k : ℝ) + 1)) = 0 := by
    intro k
    obtain ⟨C, hC, hCK⟩ := measure_compact_le hW hGK (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    rw [(hA.inter measurableSet_ball).measure_eq_iSup_isCompact μ]
    refine le_antisymm (iSup_le fun Kc => iSup_le fun hKA => iSup_le fun hKc => ?_) zero_le
    calc μ Kc ≤ C * volume Kc := hCK Kc hKc (hKA.trans inter_subset_right)
      _ ≤ C * volume A := mul_le_mul' le_rfl (measure_mono (hKA.trans inter_subset_left))
      _ = 0 := by rw [h0, mul_zero]
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hR)
  rw [mem_iUnion]
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact ⟨k, hx, by rw [mem_ball_zero_iff]; linarith⟩

/-- `mmol μ n = φₙ * ρ` for `μ ≪ dx`. -/
lemma mmol_eq_mollify {μ : Measure (OneParticle d)} [IsFiniteMeasure μ] (hac : μ ≪ volume)
    (n : ℕ) (x : OneParticle d) : mmol μ n x = mollify n (dens μ) x := by
  rw [mmol, mollify_apply, ← integral_toReal_rnDeriv_mul hac]
  congr 1; ext y; simp only [dens]; ring

/-- **Local positive lower bound of the density** (`β = 0`, source L3546–L3549). -/
theorem dens_lower_of_weakEq {μ : Measure (OneParticle d)} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hac : μ ≪ volume) {G : OneParticle d → OneParticle d} (hW : WeakEqMeasure μ G)
    (hGK : ∀ R : ℝ, ∃ K : ℝ, ∀ y : OneParticle d, ‖y‖ ≤ R → ‖G y‖ ≤ K) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, x ∈ ball (0 : OneParticle d) R → c ≤ dens μ x := by
  -- a ball of positive mass
  have hN : ∃ N : ℕ, μ (ball (0 : OneParticle d) N) ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    apply hμ
    rw [← Measure.measure_univ_eq_zero]
    refine measure_mono_null (fun x _ => ?_) (measure_iUnion_null h)
    rw [mem_iUnion]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, by rw [mem_ball_zero_iff]; exact hk⟩
  obtain ⟨N, hN⟩ := hN
  set R' : ℝ := max R 0 + N + 1 with hR'
  have hR'0 : 0 < R' := by positivity
  obtain ⟨K, hK0, hK⟩ := exists_bound_nonneg hGK (R' + 1)
  set A : ℝ≥0∞ := ENNReal.ofReal (Real.exp (K * (2 * R'))) * volume (ball (0 : OneParticle d) R')
    with hA
  set m0 : ℝ≥0∞ := μ (ball (0 : OneParticle d) (R' - 1)) with hm0
  have hA0 : A ≠ 0 := mul_ne_zero (by simp [Real.exp_pos]) (measure_ball_pos volume _ hR'0).ne'
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hm00 : m0 ≠ 0 := by
    refine fun h => hN (measure_mono_null (ball_subset_ball ?_) h)
    have : (0 : ℝ) ≤ max R 0 := le_max_right _ _
    linarith
  have hq0 : m0 / A ≠ 0 := (ENNReal.div_pos hm00 hAt).ne'
  have hqt : m0 / A ≠ ⊤ := (ENNReal.div_lt_top (measure_ne_top _ _) hA0).ne
  refine ⟨(m0 / A).toReal, ENNReal.toReal_pos hq0 hqt, ?_⟩
  have hρi : Integrable (dens μ) := Measure.integrable_toReal_rnDeriv
  filter_upwards [mollify_tendsto_ae hρi.locallyIntegrable] with x hx hxR
  have hxR' : x ∈ ball (0 : OneParticle d) R' := by
    refine ball_subset_ball ?_ hxR
    have : R ≤ max R 0 := le_max_left _ _
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    linarith
  refine ge_of_tendsto' hx fun n => ?_
  rw [← mmol_eq_mollify hac n x, ← ENNReal.ofReal_le_ofReal_iff (mmol_nonneg _ _ _),
    ENNReal.ofReal_toReal hqt, ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hAt), mul_comm]
  exact mmol_lower hW hK0 hK n hxR'

end RieszPoincare.Providers.MarkLog
