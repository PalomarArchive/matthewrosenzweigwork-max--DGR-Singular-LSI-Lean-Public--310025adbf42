module

public import Mathlib
public import UniformLSI.Lib.CondPI.Fejer
public import UniformLSI.Frozen.ConfigHaar

/-!
# Fejér mollification of an integrable potential on `𝕋^d`

`moll n U x = ∫ fejer n (u) U(u + x) dm(u)`. Since `fejer n` is a trigonometric polynomial,
`moll n U` is a trigonometric polynomial in `x`: read on `Config d 1` it is a smooth test whose
cover Laplacian is explicit. We prove `moll n U ≥ 0`, `m(moll n U) = m(U)`, the Laplacian bound
`Δ moll n U ≤ L` whenever `ΔU ≤ L` against nonnegative trigonometric tests (`DistLapTrig`), and
`moll n U → U` in `L¹(m)` (approximate identity, via bounded continuous approximation).
-/

@[expose] public section

open MeasureTheory Complex Filter Topology

namespace UniformLSI.Lib.CondPI

open UniformLSI UniformLSI.Lib.GroundState

variable {d : ℕ}

instance instIsAddRightInvariantTorusHaar : (torusHaar d).IsAddRightInvariant := by
  unfold torusHaar; infer_instance

instance instIsAddLeftInvariantTorusHaar : (torusHaar d).IsAddLeftInvariant := by
  unfold torusHaar; infer_instance

/-- Integrals over `Config d 1` of functions of the single particle. -/
theorem integral_config_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Torus d → E) : ∫ X, h (X 0) ∂configHaar d 1 = ∫ z, h z ∂torusHaar d := by
  have hmp := measurePreserving_funUnique (torusHaar d) (Fin 1)
  have h1 := hmp.integral_comp' h
  show ∫ X, h (X 0) ∂(Measure.pi fun _ : Fin 1 => torusHaar d) = _
  exact h1

/-! ### Fourier coefficients against an integrable function -/

/-- `Û(k) = ∫ e_k U dm`. -/
noncomputable def fc (U : Torus d → ℝ) (k : Fin d → ℤ) : ℂ :=
  ∫ s, UnitAddTorus.mFourier k s * (U s : ℂ) ∂torusHaar d

theorem integrable_mFourier_mul_ofReal {U : Torus d → ℝ} (hUi : Integrable U (torusHaar d))
    (k : Fin d → ℤ) :
    Integrable (fun s => UnitAddTorus.mFourier k s * (U s : ℂ)) (torusHaar d) :=
  hUi.ofReal.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Eventually.of_forall fun s => (Port.norm_mFourier_apply k s).le)

/-- Pairing with a Laplacian symbol. -/
theorem integral_mul_trigLap {U : Torus d → ℝ} (hUi : Integrable U (torusHaar d))
    {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) :
    ∫ s, U s * trigLap κ c s ∂torusHaar d =
      (∑ i, c i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) * fc U (κ i)).re := by
  have hpt : ∀ s, U s * trigLap κ c s = RCLike.re (∑ i, c i *
      ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
        (UnitAddTorus.mFourier (κ i) s * (U s : ℂ))) := by
    intro s
    unfold trigLap
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    show _ = Complex.re _
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hpt]
  have hint : ∀ i, Integrable (fun s => c i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
      (UnitAddTorus.mFourier (κ i) s * (U s : ℂ))) (torusHaar d) := fun i =>
    (integrable_mFourier_mul_ofReal hUi (κ i)).const_mul _
  rw [integral_re (integrable_finsetSum _ fun i _ => hint i), integral_finsetSum _ fun i _ => hint i]
  show Complex.re _ = Complex.re _
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  rfl

/-! ### The mollifier -/

/-- Fejér mollification `moll n U x = ∫ fejer n (u) U(u + x) dm(u)`. -/
noncomputable def moll (n : ℕ) (U : Torus d → ℝ) (x : Torus d) : ℝ :=
  ∫ u, fejer n u * U (u + x) ∂torusHaar d

section Moll

variable {U : Torus d → ℝ}

theorem integrable_fejer_mul_translate (hUi : Integrable U (torusHaar d)) (n : ℕ) (x : Torus d) :
    Integrable (fun u => fejer n u * U (u + x)) (torusHaar d) := by
  obtain ⟨C, _, hC⟩ := exists_bound_fejer (d := d) n
  exact (hUi.comp_add_right x).bdd_mul (continuous_fejer n).aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hC u)

theorem moll_eq (n : ℕ) (x : Torus d) :
    moll n U x = ∫ s, fejer n (s - x) * U s ∂torusHaar d := by
  unfold moll
  rw [← integral_add_right_eq_self (fun s => fejer n (s - x) * U s) x]
  simp only [add_sub_cancel_right]

theorem moll_nonneg (hU0 : ∀ z, 0 ≤ U z) (n : ℕ) (x : Torus d) : 0 ≤ moll n U x :=
  integral_nonneg fun u => mul_nonneg (fejer_nonneg n u) (hU0 _)

theorem moll_rep (hUi : Integrable U (torusHaar d)) (n : ℕ) {ι : Type*} [Fintype ι]
    (κ : ι → Fin d → ℤ) (c : ι → ℂ)
    (hF : ∀ z, (fejer n z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) (x : Torus d) :
    (moll n U x : ℂ) =
      ∑ i, (c i * fc U (κ i)) * UnitAddTorus.mFourier (-κ i) x := by
  rw [moll_eq, ← integral_complex_ofReal]
  have hpt : ∀ s, ((fejer n (s - x) * U s : ℝ) : ℂ) = ∑ i, (c i *
      UnitAddTorus.mFourier (-κ i) x) * (UnitAddTorus.mFourier (κ i) s * (U s : ℂ)) := by
    intro s
    rw [Complex.ofReal_mul, hF, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mFourier_sub_apply]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (integrable_mFourier_mul_ofReal hUi (κ i)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, fc]
  ring

theorem measurable_prod_fejer (hUm : Measurable U) (n : ℕ) :
    Measurable (fun p : Torus d × Torus d => fejer n p.2 * U (p.2 + p.1)) :=
  ((continuous_fejer n).measurable.comp measurable_snd).mul
    (hUm.comp (measurable_snd.add measurable_fst))

theorem integrable_prod_fejer (hUm : Measurable U) (hUi : Integrable U (torusHaar d)) (n : ℕ) :
    Integrable (fun p : Torus d × Torus d => fejer n p.2 * U (p.2 + p.1))
      ((torusHaar d).prod (torusHaar d)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fejer (d := d) n
  rw [integrable_prod_iff' (measurable_prod_fejer hUm n).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun u => ?_, ?_⟩
  · show Integrable (fun x => fejer n u * U (u + x)) (torusHaar d)
    exact (hUi.comp_add_left u).const_mul (fejer n u)
  have e : (fun u => ∫ x, ‖fejer n u * U (u + x)‖ ∂torusHaar d) =
      fun u => |fejer n u| * ∫ x, |U x| ∂torusHaar d := by
    funext u
    simp_rw [norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul, integral_add_left_eq_self (fun x => |U x|) u]
  rw [e]
  exact (integrable_of_bound (continuous_fejer n).measurable hC).abs.mul_const _

theorem integrable_moll (hUm : Measurable U) (hUi : Integrable U (torusHaar d)) (n : ℕ) :
    Integrable (moll n U) (torusHaar d) :=
  (integrable_prod_fejer hUm hUi n).integral_prod_left

theorem integral_moll (hUm : Measurable U) (hUi : Integrable U (torusHaar d)) (n : ℕ) :
    ∫ x, moll n U x ∂torusHaar d = ∫ z, U z ∂torusHaar d := by
  unfold moll
  rw [integral_integral_swap (integrable_prod_fejer hUm hUi n)]
  simp_rw [integral_const_mul, integral_add_left_eq_self U]
  rw [integral_mul_const, integral_fejer, one_mul]

theorem moll_sub {g : Torus d → ℝ} (hUi : Integrable U (torusHaar d))
    (hgi : Integrable g (torusHaar d)) (n : ℕ) (x : Torus d) :
    moll n (fun z => U z - g z) x = moll n U x - moll n g x := by
  unfold moll
  rw [← integral_sub (integrable_fejer_mul_translate hUi n x)
    (integrable_fejer_mul_translate hgi n x)]
  simp_rw [mul_sub]

theorem integral_abs_moll_le (hUm : Measurable U) (hUi : Integrable U (torusHaar d)) (n : ℕ) :
    ∫ x, |moll n U x| ∂torusHaar d ≤ ∫ z, |U z| ∂torusHaar d := by
  have hpt : ∀ x, |moll n U x| ≤ moll n (fun z => |U z|) x := by
    intro x
    unfold moll
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    simp_rw [abs_mul, abs_of_nonneg (fejer_nonneg n _)]
  calc ∫ x, |moll n U x| ∂torusHaar d ≤ ∫ x, moll n (fun z => |U z|) x ∂torusHaar d :=
        integral_mono (integrable_moll hUm hUi n).abs
          (integrable_moll hUm.abs hUi.abs n) hpt
    _ = ∫ z, |U z| ∂torusHaar d := integral_moll hUm.abs hUi.abs n

end Moll

/-! ### Smoothness, mass and the Laplacian bound -/

/-- `ΔU ≤ L` tested against nonnegative trigonometric polynomials. -/
def DistLapTrig (U : Torus d → ℝ) (L : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) (φ : Torus d → ℝ),
    (∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) → (∀ z, 0 ≤ φ z) →
      ∫ z, U z * trigLap κ c z ∂torusHaar d ≤ L * ∫ z, φ z ∂torusHaar d

section MollSmooth

variable {U : Torus d → ℝ}

theorem isSmoothTest_moll (hUi : Integrable U (torusHaar d)) (n : ℕ) :
    IsSmoothTest (fun X : Config d 1 => moll n U (X 0)) := by
  obtain ⟨ι, _, κ, c, hF⟩ := isTrig_fejer (d := d) n
  exact isSmoothTest_trig (fun i => -κ i) (fun i => c i * fc U (κ i))
    (moll_rep hUi n κ c hF)

theorem covLap_moll_le (hUi : Integrable U (torusHaar d)) {L : ℝ} (hD : DistLapTrig U L)
    (n : ℕ) (X : Config d 1) : covLap (fun X : Config d 1 => moll n U (X 0)) X ≤ L := by
  obtain ⟨ι, _, κ, c, hF⟩ := isTrig_fejer (d := d) n
  rw [covLap_trig (fun i => -κ i) (fun i => c i * fc U (κ i)) (moll_rep hUi n κ c hF)]
  set x := X 0
  have hrep : ∀ s, (fejer n (s - x) : ℂ) =
      ∑ i, (c i * UnitAddTorus.mFourier (κ i) (-x)) * UnitAddTorus.mFourier (κ i) s := by
    intro s
    rw [sub_eq_add_neg]
    exact trig_translate κ c hF (-x) s
  have h := hD ι κ (fun i => c i * UnitAddTorus.mFourier (κ i) (-x)) (fun s => fejer n (s - x))
    hrep fun s => fejer_nonneg n _
  have hmass : ∫ s, fejer n (s - x) ∂torusHaar d = 1 := by
    rw [integral_sub_right_eq_self (fun s => fejer n s) x, integral_fejer]
  rw [hmass, mul_one, integral_mul_trigLap hUi] at h
  refine le_of_eq_of_le ?_ h
  unfold trigLap
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mFourier_neg_apply, freqSq_neg]
  ring

theorem integral_config_moll (hUm : Measurable U) (hUi : Integrable U (torusHaar d)) (n : ℕ) :
    ∫ X, moll n U (X 0) ∂configHaar d 1 = ∫ z, U z ∂torusHaar d := by
  rw [integral_config_one (moll n U), integral_moll hUm hUi]

end MollSmooth

/-! ### `L¹` convergence -/

theorem abs_moll_sub_le_of_uniform (g : Torus d → ℝ) (hgc : Continuous g) {Mg : ℝ}
    (hMg : ∀ z, |g z| ≤ Mg) {η δ : ℝ} (hη : 0 ≤ η)
    (hu : ∀ u x : Torus d, ‖u‖ < δ → |g (u + x) - g x| < η) (n : ℕ) (x : Torus d) :
    |moll n g x - g x| ≤
      η + 2 * Mg * ∫ u, Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) u ∂torusHaar d := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_bound_fejer (d := d) n
  have hgi : Integrable g (torusHaar d) := integrable_of_bound hgc.measurable hMg
  have hFi : Integrable (fejer (d := d) n) (torusHaar d) :=
    integrable_of_bound (continuous_fejer n).measurable hCF
  have hmeas : MeasurableSet {z : Torus d | δ ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hIi : Integrable (Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n)) (torusHaar d) :=
    hFi.indicator hmeas
  have e1 : moll n g x - g x = ∫ u, fejer n u * (g (u + x) - g x) ∂torusHaar d := by
    unfold moll
    simp_rw [mul_sub]
    rw [integral_sub (integrable_fejer_mul_translate hgi n x) (hFi.mul_const _),
      integral_mul_const, integral_fejer, one_mul]
  have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans (hMg 0)
  have hI : Integrable (fun u => fejer n u * (g (u + x) - g x)) (torusHaar d) :=
    ((hgi.comp_add_right x).sub (integrable_const (g x))).bdd_mul
      (continuous_fejer n).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hCF u)
  have hpt : ∀ u, |fejer n u * (g (u + x) - g x)| ≤
      η * fejer n u + 2 * Mg * Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) u := by
    intro u
    rw [abs_mul, abs_of_nonneg (fejer_nonneg n u)]
    have hF0 := fejer_nonneg n u
    by_cases hu' : δ ≤ ‖u‖
    · rw [Set.indicator_of_mem (show u ∈ {z : Torus d | δ ≤ ‖z‖} from hu')]
      have h2 : |g (u + x) - g x| ≤ 2 * Mg := by
        refine (abs_sub _ _).trans ?_
        linarith [hMg (u + x), hMg x]
      have := mul_le_mul_of_nonneg_left h2 hF0
      nlinarith
    · rw [Set.indicator_of_notMem (show u ∉ {z : Torus d | δ ≤ ‖z‖} from hu'), mul_zero, add_zero]
      push Not at hu'
      have := (hu u x hu').le
      nlinarith
  rw [e1]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ u, |fejer n u * (g (u + x) - g x)| ∂torusHaar d
      ≤ ∫ u, (η * fejer n u + 2 * Mg * Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) u)
          ∂torusHaar d :=
        integral_mono hI.abs ((hFi.const_mul η).add (hIi.const_mul _)) hpt
    _ = η + 2 * Mg * ∫ u, Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) u ∂torusHaar d := by
        rw [integral_add (hFi.const_mul η) (hIi.const_mul _), integral_const_mul,
          integral_const_mul, integral_fejer, mul_one]

/-- Fejér means converge in `L¹(m)`. -/
theorem tendsto_integral_abs_moll_sub {U : Torus d → ℝ} (hUm : Measurable U)
    (hUi : Integrable U (torusHaar d)) :
    Tendsto (fun n => ∫ x, |moll n U x - U x| ∂torusHaar d) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / 5 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨g, hg1, hgi⟩ := hUi.exists_boundedContinuous_integral_sub_le hε'0
  have hgc : Continuous g := g.continuous
  set Mg := ‖g‖ with hMgdef
  have hMg : ∀ z, |g z| ≤ Mg := fun z => by
    rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm z
  have hMg0 : 0 ≤ Mg := norm_nonneg _
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hgc) ε' hε'0
  have hu : ∀ u x : Torus d, ‖u‖ < δ → |g (u + x) - g x| < ε' := by
    intro u x hux
    have h := hδu (a := u + x) (b := x) (by rw [dist_add_self_left]; exact hux)
    rwa [Real.dist_eq] at h
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Mg * (d / (4 * δ ^ 2)) / ε')
  refine ⟨N, fun n hn => ?_⟩
  have hgm : Measurable (fun z => g z) := hgc.measurable
  have hdiff : Measurable (fun z => U z - g z) := hUm.sub hgm
  have hdi : Integrable (fun z => U z - g z) (torusHaar d) := hUi.sub hgi
  -- the three pieces
  have hfar := integral_indicator_fejer_le (d := d) n hδ
  have hpt : ∀ x, |moll n U x - U x| ≤ |moll n (fun z => U z - g z) x| + |moll n g x - g x| +
      |U x - g x| := by
    intro x
    rw [moll_sub hUi hgi n x]
    have := abs_sub_le (moll n U x - moll n g x + (moll n g x - g x)) 0 0
    calc |moll n U x - U x| = |(moll n U x - moll n g x) + (moll n g x - g x) - (U x - g x)| := by
          ring_nf
      _ ≤ |(moll n U x - moll n g x) + (moll n g x - g x)| + |U x - g x| := abs_sub _ _
      _ ≤ |moll n U x - moll n g x| + |moll n g x - g x| + |U x - g x| := by
          gcongr; exact abs_add_le _ _
  have hmg : ∀ x, |moll n g x - g x| ≤ ε' + 2 * Mg * (d * (1 / (4 * (n + 1) * δ ^ 2))) := by
    intro x
    refine (abs_moll_sub_le_of_uniform g hgc hMg hε'0.le hu n x).trans ?_
    gcongr
  have hI1 := integral_abs_moll_le hdiff hdi n
  have hgabs : ∫ z, |U z - g z| ∂torusHaar d ≤ ε' := by
    simpa [Real.norm_eq_abs] using hg1
  have hintA : Integrable (fun x => |moll n (fun z => U z - g z) x|) (torusHaar d) :=
    (integrable_moll hdiff hdi n).abs
  have hintB : Integrable (fun x => |moll n g x - g x|) (torusHaar d) :=
    ((integrable_moll hgm hgi n).sub hgi).abs
  have hintC : Integrable (fun x => |U x - g x|) (torusHaar d) := hdi.abs
  have hintAB : Integrable (fun x => |moll n (fun z => U z - g z) x| + |moll n g x - g x|)
      (torusHaar d) := hintA.add hintB
  have hintABC : Integrable (fun x => |moll n (fun z => U z - g z) x| + |moll n g x - g x| +
      |U x - g x|) (torusHaar d) := hintAB.add hintC
  have hmain : ∫ x, |moll n U x - U x| ∂torusHaar d ≤
      ε' + (ε' + 2 * Mg * (d * (1 / (4 * (n + 1) * δ ^ 2)))) + ε' := by
    calc ∫ x, |moll n U x - U x| ∂torusHaar d
        ≤ ∫ x, (|moll n (fun z => U z - g z) x| + |moll n g x - g x| + |U x - g x|)
            ∂torusHaar d :=
          integral_mono ((integrable_moll hUm hUi n).sub hUi).abs hintABC hpt
      _ = ∫ x, |moll n (fun z => U z - g z) x| ∂torusHaar d +
            ∫ x, |moll n g x - g x| ∂torusHaar d + ∫ x, |U x - g x| ∂torusHaar d := by
          rw [integral_add hintAB hintC, integral_add hintA hintB]
      _ ≤ ε' + (ε' + 2 * Mg * (d * (1 / (4 * (n + 1) * δ ^ 2)))) + ε' := by
          have hB : ∫ x, |moll n g x - g x| ∂torusHaar d ≤
              ε' + 2 * Mg * (d * (1 / (4 * (n + 1) * δ ^ 2))) := by
            calc ∫ x, |moll n g x - g x| ∂torusHaar d ≤
                ∫ _x, (ε' + 2 * Mg * (d * (1 / (4 * (n + 1) * δ ^ 2)))) ∂torusHaar d :=
                  integral_mono hintB (integrable_const _) hmg
              _ = _ := by simp
          linarith
  -- the Fejér tail is below `ε'` for `n ≥ N`
  have htail : 2 * Mg * (d * (1 / (4 * (n + 1) * δ ^ 2))) ≤ ε' := by
    have hn1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 4 * (n + 1) * δ ^ 2 := by positivity
    have e : 2 * Mg * (d * (1 / (4 * (n + 1) * δ ^ 2))) =
        2 * Mg * (d / (4 * δ ^ 2)) / (n + 1) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : 2 * Mg * (d / (4 * δ ^ 2)) < ε' * N := by
      rw [div_lt_iff₀ hε'0] at hN
      linarith
    nlinarith
  have hnn : 0 ≤ ∫ x, |moll n U x - U x| ∂torusHaar d := integral_nonneg fun x => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end UniformLSI.Lib.CondPI
