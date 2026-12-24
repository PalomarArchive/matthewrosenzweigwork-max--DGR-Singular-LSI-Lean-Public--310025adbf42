module

public import RieszPoincare.Providers.SmoothCase.MBFourier.FourierSobolev
public import RieszPoincare.Providers.SmoothCase.MBFourier.TorusVolume

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#mollified-energy-convergence` for the torus mollifiers `molT` (L704–L710)

`molTEnergyConvergence : MolTEnergyConvergence` — PROVED (the instance of
`MollifiedEnergyConvergenceStmt` at the explicit approximate identities `molT d r_n`,
`r_n = 1/(n+1)`, which is all the Fourier step consumes).  Source route: both copies of `μ` are
mollified, so `∬ T_R ρ_n ρ_n = ∬ K_n(u - v) dμ dμ` with `K_n = T_R * η_n * η̃_n`
(`kerMol_identity`); `K_n → T_R` off `0` (continuity of `T_R` off `0`); `|K_n(z)| ≤
C_R(1 + A|z|^{-s})` uniformly (`kerMol_abs_le`: within `≈ ε` by local integration, using
`η_n ≤ M ε^{-d}` and `∫_{|x|<ρ}|x|^{-s} = ρ^{d-s}∫_{B_1}|z|^{-s}`; elsewhere all distances are
comparable); the diagonal is `μ ⊗ μ`-null (no atoms) and `|z|^{-s} ≤ 1 + |z|^{-u}` is
`μ ⊗ μ`-integrable (finite `u`-energy), so dominated convergence applies.

`fourierSobolev_of_far : AnnLatticeFarStmt → FourierSobolevStmt` — the node
`eq:macrobnd#fourier-sobolev-bound` with the only premise the residual of `lem:ann`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBFourier

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "𝕋" d => UnitAddTorus (Fin d)
local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma volume_prod_eq :
    (volume : Measure ((𝕋 d) × (𝕋 d))) = (volume : Measure (𝕋 d)).prod volume := rfl

/-- The doubly mollified kernel `K(w) = ∬ T(x - y + w) η(x) η(y) dx dy`. -/
noncomputable def kerMol (T η : (𝕋 d) → ℝ) (w : 𝕋 d) : ℝ :=
  ∫ p : (𝕋 d) × (𝕋 d), T (p.1 - p.2 + w) * η p.1 * η p.2

lemma integral_mul_mul_eq_one {η : (𝕋 d) → ℝ} (hη1 : ∫ z, η z = 1) :
    ∫ p : (𝕋 d) × (𝕋 d), η p.1 * η p.2 = 1 := by
  have h := integral_prod_mul (μ := (volume : Measure (𝕋 d))) (ν := volume) η η
  rw [hη1, one_mul] at h
  exact h

lemma measurable_kerMol {T η : (𝕋 d) → ℝ} (hTm : Measurable T) (hηc : Continuous η) :
    Measurable (kerMol T η) := by
  have hf : StronglyMeasurable (Function.uncurry fun (w : 𝕋 d) (p : (𝕋 d) × (𝕋 d)) =>
      T (p.1 - p.2 + w) * η p.1 * η p.2) := by
    refine Measurable.stronglyMeasurable ?_
    exact ((hTm.comp ((measurable_snd.fst.sub measurable_snd.snd).add measurable_fst)).mul
      (hηc.measurable.comp measurable_snd.fst)).mul (hηc.measurable.comp measurable_snd.snd)
  exact (hf.integral_prod_right (ν := (volume : Measure ((𝕋 d) × (𝕋 d))))).measurable

/-- `∬ T(x - y) ρ(x) ρ(y) = ∬ K(u - v) dμ(u) dμ(v)` for `ρ = η * μ`. -/
theorem kerMol_identity {T η : (𝕋 d) → ℝ} (hTm : Measurable T) (hTi : Integrable T)
    (hηc : Continuous η) {M : ℝ} (hηb : ∀ z, |η z| ≤ M) (μ : EmpSpace d) :
    ∫ x, ∫ y, T (x - y) * mollify η μ x * mollify η μ y =
      ∫ q, kerMol T η (q.1 - q.2) ∂(μ.toMeasure.prod μ.toMeasure) := by
  set ρ := mollify η μ with hρ
  have hρm : Measurable ρ := measurable_mollify hηc μ
  have hρb : ∀ x, |ρ x| ≤ M := abs_mollify_le hηb μ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hηb 0)
  have h1 : Integrable (fun p : (𝕋 d) × (𝕋 d) => T (p.1 - p.2) * ρ p.1 * ρ p.2)
      (volume.prod volume) := by
    refine ((integrable_comp_sub_prod hTi).norm.mul_const (M * M)).mono'
      (((hTm.comp measurable_sub).mul (hρm.comp measurable_fst)).mul
        (hρm.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    have h2 := hρb p.1
    have h3 := hρb p.2
    calc |T (p.1 - p.2)| * |ρ p.1| * |ρ p.2| ≤ |T (p.1 - p.2)| * M * M := by gcongr
      _ = _ := by ring
  have h2 : Integrable (Function.uncurry fun (p : (𝕋 d) × (𝕋 d)) (q : (𝕋 d) × (𝕋 d)) =>
      T (p.1 - p.2) * (η (p.1 - q.1) * η (p.2 - q.2)))
      ((volume.prod volume).prod (μ.toMeasure.prod μ.toMeasure)) := by
    refine (((integrable_comp_sub_prod hTi).comp_fst (μ.toMeasure.prod μ.toMeasure)).norm.mul_const
      (M * M)).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((hTm.comp (measurable_fst.fst.sub measurable_fst.snd)).mul
        ((hηc.measurable.comp (measurable_fst.fst.sub measurable_snd.fst)).mul
          (hηc.measurable.comp (measurable_fst.snd.sub measurable_snd.snd)))).aestronglyMeasurable
    · show ‖T (z.1.1 - z.1.2) * (η (z.1.1 - z.2.1) * η (z.1.2 - z.2.2))‖ ≤
        ‖T (z.1.1 - z.1.2)‖ * (M * M)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have h3 := hηb (z.1.1 - z.2.1)
      have h4 := hηb (z.1.2 - z.2.2)
      gcongr
  calc ∫ x, ∫ y, T (x - y) * ρ x * ρ y
      = ∫ p, T (p.1 - p.2) * ρ p.1 * ρ p.2 ∂(volume.prod volume) := (integral_prod _ h1).symm
    _ = ∫ p, ∫ q, T (p.1 - p.2) * (η (p.1 - q.1) * η (p.2 - q.2))
          ∂(μ.toMeasure.prod μ.toMeasure) ∂(volume.prod volume) := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        have h := integral_prod_mul (μ := μ.toMeasure) (ν := μ.toMeasure)
          (fun u => η (p.1 - u)) (fun v => η (p.2 - v))
        beta_reduce
        rw [integral_const_mul, h, hρ]
        unfold mollify
        ring
    _ = ∫ q, ∫ p, T (p.1 - p.2) * (η (p.1 - q.1) * η (p.2 - q.2))
          ∂(volume.prod volume) ∂(μ.toMeasure.prod μ.toMeasure) := integral_integral_swap h2
    _ = ∫ q, kerMol T η (q.1 - q.2) ∂(μ.toMeasure.prod μ.toMeasure) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        let _ : MeasurableAdd ((𝕋 d) × (𝕋 d)) :=
          ⟨fun c => (measurable_fst.const_add c.1).prodMk (measurable_snd.const_add c.2),
            fun c => (measurable_fst.add_const c.1).prodMk (measurable_snd.add_const c.2)⟩
        simp only
        unfold kerMol
        rw [volume_prod_eq]
        rw [← integral_sub_right_eq_self (μ := (volume : Measure (𝕋 d)).prod volume)
          (fun p : (𝕋 d) × (𝕋 d) => T (p.1 - p.2 + (q.1 - q.2)) * η p.1 * η p.2) q]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [show p.1 - q.1 - (p.2 - q.2) + (q.1 - q.2) = p.1 - p.2 by abel]
        ring

/-- `K_n(w) → T(w)` for `w ≠ 0`. -/
theorem tendsto_kerMol {T : (𝕋 d) → ℝ} (hTc : ContinuousOn T {0}ᶜ) (hTm : Measurable T)
    (hTi : Integrable T) {w : 𝕋 d} (hw : w ≠ 0) {η : ℕ → (𝕋 d) → ℝ} {r : ℕ → ℝ}
    (hηc : ∀ n, Continuous (η n)) (hη : ∀ n, IsMollifier (η n) (r n))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => kerMol T (η n) w) atTop (𝓝 (T w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h0 : torusProj d (0 : E d) = 0 := by funext j; simp [torusProj]
  have hcont : ContinuousAt (fun y : E d => T (w + torusProj d y)) 0 := by
    have h1 : ContinuousAt T (w + torusProj d 0) := by
      rw [h0, add_zero]
      exact hTc.continuousAt (isOpen_compl_singleton.mem_nhds hw)
    have h2 : ContinuousAt (fun y : E d => w + torusProj d y) 0 :=
      (continuous_const.add Ann.continuous_torusProj).continuousAt
    exact ContinuousAt.comp (g := T) (f := fun y : E d => w + torusProj d y) h1 h2
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  have hclose : ∀ z : 𝕋 d, torusDist z 0 < δ → |T (z + w) - T w| < ε / 2 := by
    intro z hz
    have := hδε (x := shortLift d z) (by
      rw [dist_zero_right]
      rw [torusDist_eq, sub_zero] at hz
      exact hz)
    rw [torusProj_shortLift, h0, add_zero, Real.dist_eq] at this
    rwa [add_comm]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  obtain ⟨-, hη0, hη1, hηs⟩ := hη n
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuous (hηc n)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hone := integral_mul_mul_eq_one hη1
  have hηη : Integrable (fun p : (𝕋 d) × (𝕋 d) => η n p.1 * η n p.2) (volume.prod volume) :=
    ((hηc n).comp continuous_fst).mul ((hηc n).comp continuous_snd)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTw : Integrable (fun z => T (z + w)) := hTi.comp_add_right w
  have hI1 : Integrable (fun p : (𝕋 d) × (𝕋 d) => T (p.1 - p.2 + w) * η n p.1 * η n p.2)
      (volume.prod volume) := by
    refine ((integrable_comp_sub_prod hTw).norm.mul_const (M * M)).mono'
      (((hTm.comp (measurable_sub.add_const w)).mul ((hηc n).measurable.comp measurable_fst)).mul
        ((hηc n).measurable.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    have h2 := hM p.1
    have h3 := hM p.2
    calc |T (p.1 - p.2 + w)| * |η n p.1| * |η n p.2| ≤ |T (p.1 - p.2 + w)| * M * M := by gcongr
      _ = _ := by ring
  have e : kerMol T (η n) w - T w =
      ∫ p : (𝕋 d) × (𝕋 d), (T (p.1 - p.2 + w) - T w) * (η n p.1 * η n p.2) := by
    calc kerMol T (η n) w - T w
        = kerMol T (η n) w - T w * ∫ p : (𝕋 d) × (𝕋 d), η n p.1 * η n p.2 := by
          rw [hone, mul_one]
      _ = ∫ p : (𝕋 d) × (𝕋 d), (T (p.1 - p.2 + w) * η n p.1 * η n p.2 -
            T w * (η n p.1 * η n p.2)) := by
          have h := integral_sub hI1 (hηη.const_mul (T w))
          simp only [integral_const_mul] at h
          unfold kerMol
          exact h.symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  rw [e]
  calc |∫ p : (𝕋 d) × (𝕋 d), (T (p.1 - p.2 + w) - T w) * (η n p.1 * η n p.2)|
      ≤ ∫ p : (𝕋 d) × (𝕋 d), ε / 2 * (η n p.1 * η n p.2) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hηη.const_mul _) (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hη0 _) (hη0 _))]
        by_cases hp : η n p.1 * η n p.2 = 0
        · rw [hp]; simp
        · have h1 : torusDist p.1 0 < r n := by
            by_contra h; push Not at h; apply hp; rw [hηs _ h, zero_mul]
          have h2 : torusDist p.2 0 < r n := by
            by_contra h; push Not at h; apply hp; rw [hηs _ h, mul_zero]
          have h3 : torusDist (p.1 - p.2) 0 < δ :=
            (td_sub_le _ _).trans_lt (by linarith [hN n hn])
          exact mul_le_mul_of_nonneg_right (hclose _ h3).le
            (mul_nonneg (hη0 _) (hη0 _))
    _ = ε / 2 := by rw [integral_const_mul, hone, mul_one]
    _ < ε := half_lt_self hε

/-! ### Domination -/

/-- The inner local integral: `∫ |x + (w - y)|^{-s} η_r(x) dx ≤ A |w|^{-s}` for `|y| < r ≤ 1/6`. -/
theorem inner_le (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ x : 𝕋 d, molT d r x ≤ M * (r ^ d)⁻¹)
    {r : ℝ} (hr : 0 < r) (hr6 : r ≤ 1 / 6) {w y : 𝕋 d} (hw : w ≠ 0) (hy : torusDist y 0 < r) :
    ∫⁻ x, ENNReal.ofReal (torusDist (x + (w - y)) 0 ^ (-s) * molT d r x) ≤
      ENNReal.ofReal ((3 ^ s + M * 3 ^ ((d : ℝ) - s) *
        (∫ z in ball (0 : E d) 1, ‖z‖ ^ (-s)) * 3 ^ s) * torusDist w 0 ^ (-s)) := by
  set η := molT d r
  set I1 := ∫ z in ball (0 : E d) 1, ‖z‖ ^ (-s)
  have hI1 : 0 ≤ I1 :=
    setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (norm_nonneg _) _
  set tw := torusDist w 0
  have htw : 0 < tw := by
    show 0 < torusDist w 0
    exact torusDist_pos hw
  obtain ⟨-, hη0, hη1, hηs⟩ := isMollifier_molT (d := d) hr
  set c := w - y
  have hc1 : tw - r < torusDist c 0 := by
    have := td_add_le c y
    rw [show c + y = w by simp [c]] at this
    linarith
  have hηlint : ∫⁻ x, ENNReal.ofReal (η x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_molT r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ hη0), hη1, ENNReal.ofReal_one]
  have h3s : (tw / 3) ^ (-s) = 3 ^ s * tw ^ (-s) := by
    rw [Real.div_rpow htw.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp
  have hA1 : 0 ≤ M * 3 ^ ((d : ℝ) - s) * I1 * 3 ^ s := by positivity
  have htws : 0 ≤ tw ^ (-s) := Real.rpow_nonneg htw.le _
  by_cases hc : 2 * r ≤ torusDist c 0
  · -- far: all distances comparable
    have hcw : tw / 3 ≤ torusDist c 0 / 2 := by
      rcases le_or_gt tw (3 * r) with h | h
      · linarith
      · linarith
    have hpt : ∀ x, ENNReal.ofReal (torusDist (x + c) 0 ^ (-s) * η x) ≤
        ENNReal.ofReal ((tw / 3) ^ (-s)) * ENNReal.ofReal (η x) := by
      intro x
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : η x = 0
      · rw [hx]; simp
      · have hxr : torusDist x 0 < r := by
          by_contra h; push Not at h; exact hx (hηs x h)
        have hge := td_ge x c
        have hpos : 0 < tw / 3 := by positivity
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hpos ?_ (by linarith))
          (hη0 x)
        linarith
    calc ∫⁻ x, ENNReal.ofReal (torusDist (x + (w - y)) 0 ^ (-s) * η x)
        ≤ ∫⁻ x, ENNReal.ofReal ((tw / 3) ^ (-s)) * ENNReal.ofReal (η x) := lintegral_mono hpt
      _ = ENNReal.ofReal ((tw / 3) ^ (-s)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hηlint, mul_one]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [h3s]
          nlinarith
  · -- near: local integration
    push Not at hc
    have htw3 : tw < 3 * r := by
      have := td_add_le c y
      rw [show c + y = w by simp [c]] at this
      linarith
    set G : ℝ → ℝ≥0∞ := (Iio (3 * r)).indicator fun t => ENNReal.ofReal (t ^ (-s))
    have hGm : Measurable G :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Iio
    have hpt : ∀ x, ENNReal.ofReal (torusDist (x + c) 0 ^ (-s) * η x) ≤
        ENNReal.ofReal (M * (r ^ d)⁻¹) * G (torusDist (x + c) 0) := by
      intro x
      by_cases hx : η x = 0
      · rw [hx, mul_zero, ENNReal.ofReal_zero]; exact zero_le
      · have hxr : torusDist x 0 < r := by
          by_contra h; push Not at h; exact hx (hηs x h)
        have hxc : torusDist (x + c) 0 < 3 * r := (td_add_le x c).trans_lt (by linarith)
        simp only [G, Set.indicator_of_mem (show torusDist (x + c) 0 ∈ Iio (3 * r) from hxc)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hM r hr (by linarith) x
        have h0 := Real.rpow_nonneg (torusDist_nonneg (x + c) 0) (-s)
        nlinarith
    have hshift : ∫⁻ x, G (torusDist (x + c) 0) = ∫⁻ x, G (torusDist x 0) :=
      lintegral_add_right_eq_self (fun x => G (torusDist x 0)) c
    have hball := lintegral_torusBall_rpow (d := d) hd hsd (ρ := 3 * r) (by positivity)
      (by linarith)
    calc ∫⁻ x, ENNReal.ofReal (torusDist (x + (w - y)) 0 ^ (-s) * η x)
        ≤ ∫⁻ x, ENNReal.ofReal (M * (r ^ d)⁻¹) * G (torusDist (x + c) 0) := lintegral_mono hpt
      _ = ENNReal.ofReal (M * (r ^ d)⁻¹) * ENNReal.ofReal ((3 * r) ^ ((d : ℝ) - s) * I1) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift, hball]
      _ = ENNReal.ofReal (M * 3 ^ ((d : ℝ) - s) * I1 * r ^ (-s)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hr.le, sub_eq_add_neg, Real.rpow_add hr,
            Real.rpow_natCast]
          field_simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrs : r ^ (-s) ≤ (tw / 3) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          rw [h3s] at hrs
          have h1 : M * 3 ^ ((d : ℝ) - s) * I1 * r ^ (-s) ≤
              M * 3 ^ ((d : ℝ) - s) * I1 * (3 ^ s * tw ^ (-s)) :=
            mul_le_mul_of_nonneg_left hrs (by positivity)
          have h2 : 0 ≤ 3 ^ s * tw ^ (-s) := by positivity
          nlinarith

/-- **Uniform domination**: `|K_r(w)| ≤ C_T (1 + A |w|^{-s})` for `0 < r ≤ 1/6`, `w ≠ 0`. -/
theorem kerMol_abs_le (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d) {T : (𝕋 d) → ℝ}
    (hTm : Measurable T) {CT : ℝ} (hCT : 0 ≤ CT)
    (hTb : ∀ z, |T z| ≤ CT * (1 + torusDist z 0 ^ (-s))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 6 → ∀ w : 𝕋 d, w ≠ 0 →
      |kerMol T (molT d r) w| ≤ CT * (1 + A * torusDist w 0 ^ (-s)) := by
  obtain ⟨M, hM0, hM⟩ := exists_molT_le (d := d)
  set I1 := ∫ z in ball (0 : E d) 1, ‖z‖ ^ (-s)
  have hI1 : 0 ≤ I1 :=
    setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (norm_nonneg _) _
  set A := 3 ^ s + M * 3 ^ ((d : ℝ) - s) * I1 * 3 ^ s with hA
  refine ⟨A, by positivity, fun r hr hr6 w hw => ?_⟩
  set η := molT d r
  obtain ⟨-, hη0, hη1, hηs⟩ := isMollifier_molT (d := d) hr
  have hηm : Measurable η := (continuous_molT r).measurable
  set tw := torusDist w 0
  have htws : 0 ≤ tw ^ (-s) := Real.rpow_nonneg (torusDist_nonneg _ _) _
  set f : (𝕋 d) × (𝕋 d) → ℝ := fun p => |T (p.1 - p.2 + w)| * (η p.1 * η p.2) with hf
  have hfm : Measurable f :=
    ((hTm.comp (measurable_sub.add_const w)).abs).mul
      ((hηm.comp measurable_fst).mul (hηm.comp measurable_snd))
  have hf0 : ∀ p, 0 ≤ f p := fun p => mul_nonneg (abs_nonneg _) (mul_nonneg (hη0 _) (hη0 _))
  have hηlint : ∫⁻ x, ENNReal.ofReal (η x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_molT r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ hη0), hη1, ENNReal.ofReal_one]
  -- the singular part of the bound
  have hsing : ∫⁻ p : (𝕋 d) × (𝕋 d), ENNReal.ofReal (torusDist (p.1 - p.2 + w) 0 ^ (-s) *
      (η p.1 * η p.2)) ≤ ENNReal.ofReal (A * tw ^ (-s)) := by
    have hm : Measurable (fun p : (𝕋 d) × (𝕋 d) => ENNReal.ofReal
        (torusDist (p.1 - p.2 + w) 0 ^ (-s) * (η p.1 * η p.2))) := by
      refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
      · exact (continuous_torusDist_zero.measurable.comp
          (measurable_sub.add_const w)).pow_const (-s)
      · exact (hηm.comp measurable_fst).mul (hηm.comp measurable_snd)
    rw [volume_prod_eq, lintegral_prod_symm' _ hm]
    have hpt : ∀ y x : 𝕋 d, ENNReal.ofReal (torusDist ((x, y).1 - (x, y).2 + w) 0 ^ (-s) *
        (η (x, y).1 * η (x, y).2)) =
        ENNReal.ofReal (torusDist (x + (w - y)) 0 ^ (-s) * η x) * ENNReal.ofReal (η y) := by
      intro y x
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (torusDist_nonneg _ _) _) (hη0 x)),
        show x - y + w = x + (w - y) by abel]
      congr 1
      ring
    simp only [hpt]
    calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (torusDist (x + (w - y)) 0 ^ (-s) * η x) *
          ENNReal.ofReal (η y)
        = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (torusDist (x + (w - y)) 0 ^ (-s) * η x)) *
            ENNReal.ofReal (η y) := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ y, ENNReal.ofReal (A * tw ^ (-s)) * ENNReal.ofReal (η y) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : η y = 0
          · rw [hy, ENNReal.ofReal_zero, mul_zero, mul_zero]
          · have hyr : torusDist y 0 < r := by
              by_contra h; push Not at h; exact hy (hηs y h)
            exact mul_le_mul_left (inner_le hd hs0 hsd hM0 hM hr hr6 hw hyr) _
      _ = ENNReal.ofReal (A * tw ^ (-s)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hηlint, mul_one]
  have hreg : ∫⁻ p : (𝕋 d) × (𝕋 d), ENNReal.ofReal (η p.1 * η p.2) = 1 := by
    have hηη : Integrable (fun p : (𝕋 d) × (𝕋 d) => η p.1 * η p.2) (volume.prod volume) :=
      ((continuous_molT r).comp continuous_fst).mul ((continuous_molT r).comp continuous_snd)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [volume_prod_eq, ← ofReal_integral_eq_lintegral_ofReal hηη
      (ae_of_all _ fun p => mul_nonneg (hη0 _) (hη0 _)), ← volume_prod_eq,
      integral_mul_mul_eq_one hη1,
      ENNReal.ofReal_one]
  have hlin : ∫⁻ p, ENNReal.ofReal (f p) ≤ ENNReal.ofReal (CT * (1 + A * tw ^ (-s))) := by
    calc ∫⁻ p, ENNReal.ofReal (f p)
        ≤ ∫⁻ p : (𝕋 d) × (𝕋 d), (ENNReal.ofReal CT * ENNReal.ofReal (η p.1 * η p.2) +
            ENNReal.ofReal CT * ENNReal.ofReal (torusDist (p.1 - p.2 + w) 0 ^ (-s) *
              (η p.1 * η p.2))) := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_mul hCT, ← ENNReal.ofReal_mul hCT]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le)
          have h := hTb (p.1 - p.2 + w)
          have hηη0 : 0 ≤ η p.1 * η p.2 := mul_nonneg (hη0 _) (hη0 _)
          calc f p ≤ CT * (1 + torusDist (p.1 - p.2 + w) 0 ^ (-s)) * (η p.1 * η p.2) :=
                mul_le_mul_of_nonneg_right h hηη0
            _ = _ := by ring
      _ = ENNReal.ofReal CT * 1 + ENNReal.ofReal CT *
            ∫⁻ p : (𝕋 d) × (𝕋 d), ENNReal.ofReal (torusDist (p.1 - p.2 + w) 0 ^ (-s) *
              (η p.1 * η p.2)) := by
          have hm1 : Measurable (fun p : (𝕋 d) × (𝕋 d) =>
              ENNReal.ofReal CT * ENNReal.ofReal (η p.1 * η p.2)) :=
            ((hηm.comp measurable_fst).mul (hηm.comp measurable_snd)).ennreal_ofReal.const_mul _
          rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hreg,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal CT * 1 + ENNReal.ofReal CT * ENNReal.ofReal (A * tw ^ (-s)) := by
          gcongr
      _ = ENNReal.ofReal (CT * (1 + A * tw ^ (-s))) := by
          rw [mul_one, ← ENNReal.ofReal_mul hCT, ← ENNReal.ofReal_add hCT (by positivity)]
          congr 1; ring
  have hint : ∫ p, f p ∂(volume.prod volume) =
      (∫⁻ p, ENNReal.ofReal (f p) ∂(volume.prod volume)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable
  calc |kerMol T η w| ≤ ∫ p, f p ∂(volume.prod volume) := by
        unfold kerMol
        refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [hf]
        rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (hη0 _) (hη0 _))]
    _ ≤ CT * (1 + A * tw ^ (-s)) := by
        rw [hint]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

/-! ### The convergence -/

/-- **`eq:macrobnd#mollified-energy-convergence` for the torus mollifiers** (L704–L710). -/
theorem molTEnergyConvergence : MolTEnergyConvergence := by
  intro d hd s a hs hsd ha
  refine ⟨0, fun R _ μ hμ => ?_⟩
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by linarith
  set u : ℝ := ((d : ℝ) + s) / 2 with hu_def
  have hsu : s < u := by rw [hu_def]; linarith
  have hu : 0 < u := by linarith
  set T := MacroBnd.annT d s a R with hT
  have hTc : ContinuousOn T {0}ᶜ := continuousOn_macroAnnT hsd a R
  have hTm : Measurable T := measurable_of_continuousOn_compl hTc
  have hTi : Integrable T := integrable_macroAnnT hd hs hsd ha R
  obtain ⟨CT, hCT, hTb⟩ := macroAnnT_abs_le hd hs hsd ha R
  obtain ⟨A, hA, hdom⟩ := kerMol_abs_le hd1 hs0 hsd hTm hCT hTb
  have hid : ∀ n, ∫ q, kerMol T (molT d (rSeq n)) (q.1 - q.2) ∂(μ.toMeasure.prod μ.toMeasure) =
      ∫ x, ∫ y, T (x - y) * mollify (molT d (rSeq n)) μ x * mollify (molT d (rSeq n)) μ y :=
    fun n => by
      obtain ⟨M, hM⟩ := exists_abs_le_of_continuous (continuous_molT (d := d) (rSeq n))
      exact (kerMol_identity hTm hTi (continuous_molT _) hM μ).symm
  refine Tendsto.congr hid ?_
  have hΨ : ∫ x, ∫ y, T (x - y) ∂μ.toMeasure ∂μ.toMeasure =
      ∫ q, T (q.1 - q.2) ∂(μ.toMeasure.prod μ.toMeasure) :=
    (integral_prod _ (integrable_K_prod hTc hTb hs0 hsu.le hμ)).symm
  rw [hΨ]
  -- the diagonal is null
  have hdiag : ∀ᵐ q ∂(μ.toMeasure.prod μ.toMeasure), q.1 ≠ q.2 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    show (μ.toMeasure.prod μ.toMeasure) (Set.diagonal (𝕋 d)) = 0
    rw [Measure.prod_apply (measurableSet_diagonal (α := 𝕋 d))]
    have : ∀ x : 𝕋 d, Prod.mk x ⁻¹' Set.diagonal (𝕋 d) = {x} := fun x => by
      ext y; simp [eq_comm]
    simp only [this, measure_singleton_eq_zero hu hμ, lintegral_zero]
  have hrpow : Integrable (fun q : (𝕋 d) × (𝕋 d) => torusDist q.1 q.2 ^ (-s))
      (μ.toMeasure.prod μ.toMeasure) := by
    refine ((integrable_const (1 : ℝ)).add (integrable_rpow_prod hu hμ)).mono'
      (continuous_torusDist.measurable.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (torusDist_nonneg _ _) _)]
    exact rpow_neg_le_one_add (torusDist_nonneg _ _) hs0 hsu.le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => CT * (1 + A * torusDist q.1 q.2 ^ (-s))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n =>
      ((measurable_kerMol hTm (continuous_molT _)).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  · filter_upwards [(tendsto_order.1 tendsto_rSeq).2 (1 / 6) (by norm_num)] with n hn
    filter_upwards [hdiag] with q hq
    rw [Real.norm_eq_abs, ← torusDist_sub_zero]
    exact hdom (rSeq n) (rSeq_pos n) hn.le _ (sub_ne_zero.2 hq)
  · exact ((integrable_const 1).add (hrpow.const_mul A)).const_mul CT
  · filter_upwards [hdiag] with q hq
    exact tendsto_kerMol hTc hTm hTi (sub_ne_zero.2 hq) (fun n => continuous_molT _)
      (fun n => isMollifier_molT (rSeq_pos n)) tendsto_rSeq

/-- **`eq:macrobnd#fourier-sobolev-bound`** (L704–L722) with the only premise the residual
far-range lattice inequality of `lem:ann` (`Ann.AnnLatticeFarStmt`). -/
theorem fourierSobolev_of_far (h : Ann.AnnLatticeFarStmt) : FourierSobolevStmt :=
  fourierSobolev_of_molT limitTREnergy molTEnergyConvergence (macroAnn_of_far h)

end RieszPoincare.Providers.SmoothCase.MBFourier
