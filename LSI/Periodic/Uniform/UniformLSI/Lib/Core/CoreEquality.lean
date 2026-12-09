module

public import Mathlib
public import UniformLSI.Frozen.SmoothGraph
public import UniformLSI.Frozen.CollisionFreeGraph
public import UniformLSI.Frozen.GradientGraphClosure
public import UniformLSI.Lib.Core.IBP
public import UniformLSI.Lib.Core.Cutoff
public import UniformLSI.Lib.Port.Collision

/-!
# Collision-free smooth tests form a core

For `P = ρ m^{⊗N}` with `ρ ≤ R` and the collision set `m^{⊗N}`-null,
`closure (collisionFreeGraph P) = gradientGraphClosure P` (`d ≥ 2`).

Each smooth test `h` is approximated by `h χ_n`, where `χ_n = ∏_{i<j} Φ_n(S(X_i - X_j))`
(radial cutoff for `d > 2`, log cutoff for `d = 2`):
`h χ_n → h` and `(χ_n - 1)∇h → 0` by dominated convergence, and
`∫ h² |∇χ_n|² dP ≤ ‖h‖∞² R ∫ |∇χ_n|² dm^{⊗N} → 0` by the capacity estimate.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ContDiff

namespace UniformLSI.Lib.Core

open UniformLSI UniformLSI.Lib.Calculus

variable {d N : ℕ}

/-- `L²` convergence from convergence of `∫ ‖Fₙ - f‖²`. -/
theorem tendsto_toLp_of_integral_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : ℕ → α → E} {f : α → E}
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ n, ‖(hF n).toLp (F n) - hf.toLp f‖ = √(∫ x, ‖F n x - f x‖ ^ 2 ∂μ) := by
    intro n
    have h1 : ‖(hF n).toLp (F n) - hf.toLp f‖ ^ 2 = ∫ x, ‖F n x - f x‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hF n).toLp (F n)) (hf.toLp f), (hF n).coeFn_toLp,
        hf.coeFn_toLp] with x h1 h2 h3
      rw [real_inner_self_eq_norm_sq, h1, Pi.sub_apply, h2, h3]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [key]
  have := h.sqrt
  rwa [Real.sqrt_zero] at this

theorem exists_bound_comp_rep {g : Cover d N → ℝ} (hg : Continuous g) :
    ∃ C, ∀ X : Config d N, |g (coverRep X)| ≤ C := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin N × Fin d → ℝ) → Cover d N) ''
      Set.Icc (0 : Fin N × Fin d → ℝ) 1) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin d => ℝ))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun X => by rw [← Real.norm_eq_abs]; exact hC _ (coverRep_mem_Icc X)⟩

theorem integrable_comp_rep {g : Cover d N → ℝ} (hg : Continuous g) (μ : Measure (Config d N))
    [IsFiniteMeasure μ] : Integrable (fun X => g (coverRep X)) μ :=
  memLp_one_iff_integrable.1 (memLp_comp_coverRep g hg μ 1)

/-- Gradient of a product with a cutoff, minus the gradient. -/
theorem norm_labeledGradient_mul_sub_sq_le {h χ : Config d N → ℝ} (hs : IsSmoothTest h)
    (hχ : IsSmoothTest χ) (hm : IsSmoothTest fun X => h X * χ X) {Hb : ℝ}
    (hHb : ∀ X, |h X| ≤ Hb) (X : Config d N) :
    ‖labeledGradient (fun X => h X * χ X) hm X - labeledGradient h hs X‖ ^ 2 ≤
      2 * Hb ^ 2 * ‖fderiv ℝ (χ ∘ coverProj) (coverRep X)‖ ^ 2 +
        2 * (χ X - 1) ^ 2 * ‖fderiv ℝ (h ∘ coverProj) (coverRep X)‖ ^ 2 := by
  unfold labeledGradient gradient
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have he : (fun X => h X * χ X) ∘ coverProj =
      fun y => (h ∘ coverProj) y * (χ ∘ coverProj) y := rfl
  rw [he, fderiv_fun_mul ((hs.differentiable (by simp)) _) ((hχ.differentiable (by simp)) _)]
  have hy1 : (h ∘ coverProj) (coverRep X) = h X := by simp [coverProj_coverRep]
  have hy2 : (χ ∘ coverProj) (coverRep X) = χ X := by simp [coverProj_coverRep]
  rw [hy1, hy2]
  set A := fderiv ℝ (χ ∘ coverProj) (coverRep X)
  set D := fderiv ℝ (h ∘ coverProj) (coverRep X)
  have hHb0 : 0 ≤ Hb := (abs_nonneg _).trans (hHb X)
  have hid : h X • A + χ X • D - D = h X • A + (χ X - 1) • D := by
    rw [sub_smul, one_smul]; abel
  have hn : ‖h X • A + χ X • D - D‖ ≤ Hb * ‖A‖ + |χ X - 1| * ‖D‖ := by
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    exact hHb X
  calc ‖h X • A + χ X • D - D‖ ^ 2 ≤ (Hb * ‖A‖ + |χ X - 1| * ‖D‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ 2 * (Hb * ‖A‖) ^ 2 + 2 * (|χ X - 1| * ‖D‖) ^ 2 := by
        nlinarith [sq_nonneg (Hb * ‖A‖ - |χ X - 1| * ‖D‖)]
    _ = 2 * Hb ^ 2 * ‖A‖ ^ 2 + 2 * (χ X - 1) ^ 2 * ‖D‖ ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring

theorem continuous_profD (M : ℕ) (a : ℝ) : Continuous (profD M a) := by
  unfold profD
  exact continuous_const.mul (continuous_finsetSum _ fun m _ => continuous_const.mul
    (continuous_sd.comp ((continuous_const.mul continuous_id).sub continuous_const)))

/-- **Approximation of a smooth test by collision-free ones.** -/
theorem smooth_mem_closure_collisionFree {ρ : Config d N → ℝ} (hρm : Measurable ρ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ᵐ X ∂configHaar d N, ρ X ≤ R)
    (hnull : configHaar d N (collisionSet d N) = 0) (hd : 2 ≤ d)
    (P : Measure (Config d N)) [IsFiniteMeasure P]
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X)) :
    smoothGraph P ⊆ closure (collisionFreeGraph P) := by
  rintro _ ⟨h, hs, hf, hg, rfl⟩
  have hac : P ≪ configHaar d N := hP ▸ withDensity_absolutelyContinuous _ _
  have hoff : ∀ᵐ X ∂P, X ∉ collisionSet d N :=
    hac.ae_le (measure_eq_zero_iff_ae_notMem.1 hnull)
  have hPint : ∀ G : Config d N → ℝ,
      ∫ X, G X ∂P = ∫ X, max (ρ X) 0 * G X ∂configHaar d N := fun G => by
    rw [hP]; exact integral_withDensity_ofReal hρm G
  obtain ⟨K, -, hK⟩ := exists_sd_bound
  -- the profiles
  set Φ : ℕ → ℝ → ℝ := fun n => prof (Mseq d n) (aseq d n) with hΦdef
  set Φ' : ℕ → ℝ → ℝ := fun n => profD (Mseq d n) (aseq d n) with hΦ'def
  set B : ℕ → ℝ := fun n => ((Mseq d n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range (Mseq d n),
    2 * K ^ 2 * scl (aseq d n) m * √(2 / scl (aseq d n) m) ^ d with hBdef
  have hΦs : ∀ n, ContDiff ℝ ∞ (Φ n) := fun n => contDiff_prof _ _
  have hΦ' : ∀ n t, HasDerivAt (Φ n) (Φ' n t) t := fun n t => hasDerivAt_prof _ _ t
  have hΦ0 : ∀ n t, 0 ≤ Φ n t := fun n t => prof_nonneg _ _ t
  have hΦ1 : ∀ n t, Φ n t ≤ 1 := fun n t => prof_le_one (one_le_Mseq d n) _ t
  have hΦb : ∀ n t, |Φ n t| ≤ 1 := fun n t => by
    rw [abs_of_nonneg (hΦ0 n t)]; exact hΦ1 n t
  have hB0 : ∀ n, 0 ≤ B n := fun n => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
    have := scl_pos (aseq_pos d n) m
    positivity
  have hB : ∀ n, ∫ x, Φ' n (sTor x) ^ 2 * sTor x ∂torusHaar d ≤ B n := fun n =>
    integral_profD_sTor_le hK _ (aseq_pos d n)
  have hBt : Tendsto B atTop (𝓝 0) := tendsto_energyBound hd K
  -- the approximants
  have hχs : ∀ n, IsSmoothTest (cutoff (d := d) (N := N) (Φ n)) := fun n =>
    isSmoothTest_cutoff (hΦs n)
  have hfs : ∀ n, IsSmoothTest fun X => h X * cutoff (Φ n) X := fun n =>
    (hs.mul (hχs n) :)
  choose h1 h2 _ using fun n => smooth_mem_smoothGraph' P _ (hfs n)
  have hmem : ∀ n, ((h1 n).toLp _, (h2 n).toLp (labeledGradient _ (hfs n))) ∈
      collisionFreeGraph P := fun n =>
    ⟨_, hfs n, h1 n, h2 n,
      disjoint_tsupport_mul_cutoff (τ := aseq d n / 4 ^ Mseq d n)
        (by have := aseq_pos d n; positivity) (fun t ht => prof_eq_zero (aseq_pos d n) ht) h,
      rfl⟩
  -- bounds on `h` and `∇h`
  have hhc : Continuous (h ∘ coverProj) := hs.continuous
  have hDc : Continuous fun y => fderiv ℝ (h ∘ coverProj) y := hs.continuous_fderiv (by simp)
  obtain ⟨Hb, hHb'⟩ := exists_bound_comp_rep hhc
  have hHb : ∀ X, |h X| ≤ Hb := fun X => by
    have := hHb' X; simpa [coverProj_coverRep] using this
  obtain ⟨Db, hDb⟩ := exists_bound_comp_rep (hDc.norm)
  have hχlim : ∀ X, X ∉ collisionSet d N →
      Tendsto (fun n => cutoff (Φ n) X) atTop (𝓝 1) := fun X hX =>
    tendsto_cutoff (fun t ht => tendsto_prof_one d ht) hX
  have hχ01 : ∀ n (X : Config d N), |cutoff (Φ n) X - 1| ≤ 1 := fun n X => by
    have a0 : 0 ≤ cutoff (Φ n) X := cutoff_nonneg (hΦ0 n) X
    have a1 : cutoff (Φ n) X ≤ 1 := cutoff_le_one (hΦ0 n) (hΦ1 n) X
    rw [abs_le]; constructor <;> linarith
  refine mem_closure_of_tendsto (b := (atTop : Filter ℕ)) (Tendsto.prodMk_nhds ?_ ?_)
    (Eventually.of_forall hmem)
  · -- the functions
    refine tendsto_toLp_of_integral_sq h1 hf ?_
    have hlim := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n X => ‖h X * cutoff (Φ n) X - h X‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => Hb ^ 2)
      (fun n => (((measurable_smoothTest _ (hfs n)).sub
        (measurable_smoothTest h hs)).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        have e : h X * cutoff (Φ n) X - h X = h X * (cutoff (Φ n) X - 1) := by ring
        rw [e, mul_pow]
        have hh : h X ^ 2 ≤ Hb ^ 2 := by
          have := hHb X
          exact sq_le_sq' (by linarith [neg_abs_le (h X)]) (le_trans (le_abs_self _) this)
        have hc : (cutoff (Φ n) X - 1) ^ 2 ≤ 1 := by
          have := hχ01 n X
          nlinarith [sq_abs (cutoff (Φ n) X - 1), abs_nonneg (cutoff (Φ n) X - 1)]
        nlinarith [sq_nonneg (h X), sq_nonneg (cutoff (Φ n) X - 1)])
      (hoff.mono fun X hX => by
        have := (((tendsto_const_nhds (x := h X)).mul (hχlim X hX)).sub
          (tendsto_const_nhds (x := h X))).norm.pow 2
        simpa using this)
    simpa using hlim
  · -- the gradients
    refine tendsto_toLp_of_integral_sq h2 hg ?_
    set g1 : ℕ → Config d N → ℝ := fun n X =>
      ‖fderiv ℝ (cutCov (d := d) (N := N) (Φ n)) (coverRep X)‖ ^ 2 with hg1
    set g2 : ℕ → Config d N → ℝ := fun n X =>
      (cutCov (Φ n) (coverRep X) - 1) ^ 2 * ‖fderiv ℝ (h ∘ coverProj) (coverRep X)‖ ^ 2
      with hg2
    have hcc : ∀ n, Continuous (cutCov (d := d) (N := N) (Φ n)) := fun n =>
      (contDiff_cutCov (hΦs n)).continuous
    have hg1c : ∀ n, Continuous fun y =>
        ‖fderiv ℝ (cutCov (d := d) (N := N) (Φ n)) y‖ ^ 2 := fun n =>
      ((contDiff_cutCov (hΦs n)).continuous_fderiv (by simp)).norm.pow 2
    have hg2c : ∀ n, Continuous fun y =>
        (cutCov (d := d) (N := N) (Φ n) y - 1) ^ 2 * ‖fderiv ℝ (h ∘ coverProj) y‖ ^ 2 :=
      fun n => (((hcc n).sub continuous_const).pow 2).mul (hDc.norm.pow 2)
    -- energy term
    have hE : ∀ n, ∫ X, g1 n X ∂P ≤
        R * (((N : ℝ) * N) * (16 * π ^ 2 * d * ((N : ℝ) * N * B n))) := by
      intro n
      rw [hPint]
      calc ∫ X, max (ρ X) 0 * g1 n X ∂configHaar d N ≤ ∫ X, R * g1 n X ∂configHaar d N := by
            refine integral_mono_of_nonneg (ae_of_all _ fun X => ?_)
              ((integrable_comp_rep (hg1c n) _).const_mul R) ?_
            · exact mul_nonneg (le_max_right _ _) (sq_nonneg _)
            · filter_upwards [hR] with X hX
              exact mul_le_mul_of_nonneg_right (max_le hX hR0) (sq_nonneg _)
        _ = R * ∫ X, g1 n X ∂configHaar d N := integral_const_mul _ _
        _ ≤ R * (((N : ℝ) * N) * (16 * π ^ 2 * d * ((N : ℝ) * N * B n))) :=
            mul_le_mul_of_nonneg_left (integral_norm_fderiv_cutCov_sq_le (hΦs n) (hΦ' n)
              (hΦb n) (continuous_profD _ _) (hB0 n) (hB n)) hR0
    -- dominated term
    have hD2 : Tendsto (fun n => ∫ X, g2 n X ∂P) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence (μ := P)
        (F := g2) (f := fun _ => (0 : ℝ)) (fun _ => Db ^ 2)
        (fun n => ((hg2c n).measurable.comp measurable_coverRep).aestronglyMeasurable)
        (integrable_const _)
        (fun n => ae_of_all _ fun X => by
          have hc : (cutCov (Φ n) (coverRep X) - 1) ^ 2 ≤ 1 := by
            have := hχ01 n X
            rw [cutoff_eq_cutCov_coverRep] at this
            nlinarith [sq_abs (cutCov (Φ n) (coverRep X) - 1),
              abs_nonneg (cutCov (Φ n) (coverRep X) - 1)]
          have hd2 : ‖fderiv ℝ (h ∘ coverProj) (coverRep X)‖ ^ 2 ≤ Db ^ 2 := by
            have := hDb X
            rw [abs_of_nonneg (norm_nonneg _)] at this
            exact pow_le_pow_left₀ (norm_nonneg _) this 2
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          calc g2 n X ≤ 1 * Db ^ 2 :=
                mul_le_mul hc hd2 (sq_nonneg _) zero_le_one
            _ = Db ^ 2 := one_mul _)
        (hoff.mono fun X hX => by
          have h3 := hχlim X hX
          simp_rw [cutoff_eq_cutCov_coverRep] at h3
          have := ((h3.sub_const 1).pow 2).mul_const
            (‖fderiv ℝ (h ∘ coverProj) (coverRep X)‖ ^ 2)
          simpa using this)
      simpa using hlim
    -- squeeze
    have hlimB := (hBt.const_mul (2 * Hb ^ 2 * R * ((N : ℝ) * N) * (16 * π ^ 2 * d) *
      ((N : ℝ) * N))).add (hD2.const_mul 2)
    rw [mul_zero, mul_zero, add_zero] at hlimB
    refine squeeze_zero (fun n => integral_nonneg fun X => sq_nonneg _) (fun n => ?_) hlimB
    · show _ ≤ 2 * Hb ^ 2 * R * ((N : ℝ) * N) * (16 * π ^ 2 * d) * ((N : ℝ) * N) * B n +
        2 * ∫ X, g2 n X ∂P
      have hint1 := integrable_comp_rep (hg1c n) P
      have hint2 := integrable_comp_rep (hg2c n) P
      calc ∫ X, ‖labeledGradient _ (hfs n) X - labeledGradient h hs X‖ ^ 2 ∂P
          ≤ ∫ X, (2 * Hb ^ 2 * g1 n X + 2 * g2 n X) ∂P := by
            refine integral_mono_of_nonneg (ae_of_all _ fun X => sq_nonneg _)
              ((hint1.const_mul _).add (hint2.const_mul _)) (ae_of_all _ fun X => ?_)
            have := norm_labeledGradient_mul_sub_sq_le hs (hχs n) (hfs n) hHb X
            rw [cutoff_comp_coverProj, cutoff_eq_cutCov_coverRep] at this
            simp only [hg1, hg2]
            linarith
        _ = 2 * Hb ^ 2 * ∫ X, g1 n X ∂P + 2 * ∫ X, g2 n X ∂P := by
            rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
              integral_const_mul]
        _ ≤ 2 * Hb ^ 2 * (R * (((N : ℝ) * N) * (16 * π ^ 2 * d * ((N : ℝ) * N * B n)))) +
              2 * ∫ X, g2 n X ∂P := by
            gcongr
            exact hE n
        _ = _ := by ring

/-- **Core equality** for `P = ρ m^{⊗N}`. -/
theorem core_of_density {ρ : Config d N → ℝ} (hρm : Measurable ρ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ᵐ X ∂configHaar d N, ρ X ≤ R) (hnull : configHaar d N (collisionSet d N) = 0)
    (hd : 2 ≤ d) (P : Measure (Config d N)) [IsFiniteMeasure P]
    (hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X)) :
    closure (collisionFreeGraph P) = gradientGraphClosure P := by
  unfold gradientGraphClosure
  refine le_antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨f, hs, hf, hg, -, rfl⟩
    exact ⟨f, hs, hf, hg, rfl⟩
  · exact smooth_mem_closure_collisionFree hρm hR0 hR hnull hd P hP

end UniformLSI.Lib.Core
