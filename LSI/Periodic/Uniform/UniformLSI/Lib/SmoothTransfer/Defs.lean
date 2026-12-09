module

public import Mathlib
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Frozen.GradientGraphClosure
public import UniformLSI.Lib.ReplGap.Defs
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.Gibbs.WellDefined

/-!
# Smooth positive interaction: definitions

The constants `D_K` (`fourierDefect`) and `L_K` (`fourierLip`) of `lem:common-smooth-transfer`,
written as explicit Fourier sums; the convolution `K * r` of a kernel with a probability measure;
the tilted references `q_{i,r} ∝ q_i e^{-β K * r}` and the tilted laws `Q_r`. Support lemmas:
the tilted references are measurable probability densities with explicit two-sided bounds, and
the tilted laws are probability measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState

variable {d N : ℕ}

/-- `K̂(k)` as a real number (`K` real and even, so `K̂(k)` is real). -/
noncomputable def fcoef (K : Torus d → ℝ) (k : Fin d → ℤ) : ℝ :=
  (UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k).re

/-- `D_K = ∑_{k ≠ 0} (1 + 2√2 π |k|) √K̂(k)`. -/
noncomputable def fourierDefect (K : Torus d → ℝ) : ℝ :=
  ∑' k : Fin d → ℤ,
    if k = 0 then 0 else (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq k)) *
      Real.sqrt (fcoef K k)

/-- `L_K = sup_{‖v‖ ≤ 1} (∑_k 4π² K̂(k) (k·v)²)^{1/2}` (`= sup_x ‖dΦ(x)‖`). -/
noncomputable def fourierLip (K : Torus d → ℝ) : ℝ :=
  ⨆ v : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ ≤ 1},
    Real.sqrt (∑' k : Fin d → ℤ,
      4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * v.1 j) ^ 2)

/-- `(K * r)(x) = ∫ K(x - y) r(dy)`. -/
noncomputable def convMeas (K : Torus d → ℝ) (r : Measure (Torus d)) (x : Torus d) : ℝ :=
  ∫ y, K (x - y) ∂r

/-- `q_{i,r} = q_i e^{-β K*r} / ∫ q_i e^{-β K*r} dm`. -/
noncomputable def tiltRef (K : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (r : Measure (Torus d)) (i : Fin N) (x : Torus d) : ℝ :=
  q i x * Real.exp (-β * convMeas K r x) /
    ∫ z, q i z * Real.exp (-β * convMeas K r z) ∂torusHaar d

/-- `Q_r`: pair kernel `S`, coefficient `β/N`, references `q_{i,r}`. -/
noncomputable def tiltLaw (S K : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (r : Measure (Torus d)) : Measure (Config d N) :=
  repLaw S β (tiltRef K β q r)

/-! ### Bounds and continuity of `K * r` -/

theorem exists_abs_le_of_continuous {K : Torus d → ℝ} (hKc : Continuous K) :
    ∃ M, 0 ≤ M ∧ ∀ x, |K x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hKc.continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 (Set.mem_univ _)), fun x => by
    simpa [Real.norm_eq_abs] using hM x (Set.mem_univ _)⟩

theorem abs_convMeas_le {K : Torus d → ℝ} (hKc : Continuous K) {M : ℝ}
    (hKM : ∀ x, |K x| ≤ M) (r : Measure (Torus d)) [IsProbabilityMeasure r] (x : Torus d) :
    |convMeas K r x| ≤ M := by
  unfold convMeas
  have hi : Integrable (fun y => K (x - y)) r :=
    Integrable.of_bound (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hKM _)
  calc |∫ y, K (x - y) ∂r| ≤ ∫ y, |K (x - y)| ∂r := abs_integral_le_integral_abs
    _ ≤ ∫ _y, M ∂r := integral_mono hi.abs (integrable_const M) fun y => hKM _
    _ = M := by simp

theorem continuous_convMeas {K : Torus d → ℝ} (hKc : Continuous K) (r : Measure (Torus d))
    [IsFiniteMeasure r] : Continuous (convMeas K r) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  unfold convMeas
  refine continuous_of_dominated (bound := fun _ => M) (fun x => ?_) (fun x => ?_)
    (integrable_const M) (Filter.Eventually.of_forall fun y => ?_)
  · exact (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM _
  · exact hKc.comp (continuous_id.sub continuous_const)

/-! ### Tilted references -/

section Tilt

variable {K : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ}

theorem integrable_of_integral_eq_one {f : Torus d → ℝ} (h : ∫ x, f x ∂torusHaar d = 1) :
    Integrable f (torusHaar d) := by
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

theorem integrable_mul_exp_convMeas (hKc : Continuous K) (β : ℝ) {f : Torus d → ℝ}
    (hf : Integrable f (torusHaar d)) (r : Measure (Torus d)) [IsProbabilityMeasure r] :
    Integrable (fun z => f z * Real.exp (-β * convMeas K r z)) (torusHaar d) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  refine hf.mul_bdd (c := Real.exp (|β| * M))
    ((continuous_const.mul (continuous_convMeas hKc r)).rexp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h1 := abs_convMeas_le hKc hM r z
  have h2 : |β * convMeas K r z| ≤ |β| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have := neg_abs_le (β * convMeas K r z)
  linarith [le_abs_self (-(β * convMeas K r z)), abs_neg (β * convMeas K r z)]

/-- The normalizer of `q_{i,r}` is positive. -/
theorem tiltZ_pos (hKc : Continuous K) (β : ℝ) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (r : Measure (Torus d)) [IsProbabilityMeasure r]
    (i : Fin N) : 0 < ∫ z, q i z * Real.exp (-β * convMeas K r z) ∂torusHaar d := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  have hqi := integrable_of_integral_eq_one (hq1 i)
  have hlow : ∫ z, q i z * Real.exp (-(|β| * M)) ∂torusHaar d ≤
      ∫ z, q i z * Real.exp (-β * convMeas K r z) ∂torusHaar d := by
    refine integral_mono_ae (hqi.mul_const _) (integrable_mul_exp_convMeas hKc β hqi r) ?_
    filter_upwards [hq0 i] with z hz
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz
    have h1 := abs_convMeas_le hKc hM r z
    have h2 : |β * convMeas K r z| ≤ |β| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have := le_abs_self (β * convMeas K r z)
    linarith
  rw [integral_mul_const, hq1 i, one_mul] at hlow
  exact lt_of_lt_of_le (Real.exp_pos _) hlow

theorem measurable_tiltRef {K : Torus d → ℝ} (hKc : Continuous K) (β : ℝ)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (r : Measure (Torus d))
    [IsProbabilityMeasure r] (i : Fin N) : Measurable (tiltRef K β q r i) := by
  unfold tiltRef
  exact ((hqm i).mul (continuous_const.mul (continuous_convMeas hKc r)).rexp.measurable).div_const _

theorem tiltRef_nonneg_ae (hKc : Continuous K) (β : ℝ)
    (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    (r : Measure (Torus d)) [IsProbabilityMeasure r] (i : Fin N) :
    ∀ᵐ x ∂torusHaar d, 0 ≤ tiltRef K β q r i x := by
  filter_upwards [hq0 i] with x hx
  unfold tiltRef
  exact div_nonneg (mul_nonneg hx (Real.exp_pos _).le) (tiltZ_pos hKc β hq0 hq1 r i).le

theorem integral_tiltRef {K : Torus d → ℝ} (hKc : Continuous K) (β : ℝ)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    (r : Measure (Torus d)) [IsProbabilityMeasure r] (i : Fin N) :
    ∫ x, tiltRef K β q r i x ∂torusHaar d = 1 := by
  have _hm := hqm i
  unfold tiltRef
  rw [integral_div]
  exact div_self (tiltZ_pos hKc β hq0 hq1 r i).ne'

theorem tiltRef_bounds {K : Torus d → ℝ} (hKc : Continuous K) {M : ℝ} (hKM : ∀ x, |K x| ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    {qlo qhi : ℝ} (hqlo : 0 ≤ qlo) (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (r : Measure (Torus d)) [IsProbabilityMeasure r]
    (i : Fin N) :
    ∀ᵐ x ∂torusHaar d, qlo * Real.exp (-2 * β * M) ≤ tiltRef K β q r i x ∧
      tiltRef K β q r i x ≤ qhi * Real.exp (2 * β * M) := by
  have _hm := hqm i
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x := fun i =>
    (hqb i).mono fun _ hx => hqlo.trans hx.1
  have hqi := integrable_of_integral_eq_one (hq1 i)
  set Z := ∫ z, q i z * Real.exp (-β * convMeas K r z) ∂torusHaar d with hZ
  have hZpos : 0 < Z := tiltZ_pos hKc β hq0 hq1 r i
  have hE : ∀ z, Real.exp (-β * M) ≤ Real.exp (-β * convMeas K r z) ∧
      Real.exp (-β * convMeas K r z) ≤ Real.exp (β * M) := fun z => by
    have h1 := abs_le.1 (abs_convMeas_le hKc hKM r z)
    constructor
    · rw [Real.exp_le_exp]; nlinarith
    · rw [Real.exp_le_exp]; nlinarith
  have hZlo : Real.exp (-β * M) ≤ Z := by
    have : ∫ z, q i z * Real.exp (-β * M) ∂torusHaar d ≤ Z := by
      refine integral_mono_ae (hqi.mul_const _) (integrable_mul_exp_convMeas hKc β hqi r) ?_
      filter_upwards [hq0 i] with z hz
      exact mul_le_mul_of_nonneg_left (hE z).1 hz
    rwa [integral_mul_const, hq1 i, one_mul] at this
  have hZhi : Z ≤ Real.exp (β * M) := by
    have : Z ≤ ∫ z, q i z * Real.exp (β * M) ∂torusHaar d := by
      refine integral_mono_ae (integrable_mul_exp_convMeas hKc β hqi r) (hqi.mul_const _) ?_
      filter_upwards [hq0 i] with z hz
      exact mul_le_mul_of_nonneg_left (hE z).2 hz
    rwa [integral_mul_const, hq1 i, one_mul] at this
  filter_upwards [hqb i] with x hx
  unfold tiltRef
  rw [← hZ]
  have hqx0 : 0 ≤ q i x := hqlo.trans hx.1
  constructor
  · rw [le_div_iff₀ hZpos]
    calc qlo * Real.exp (-2 * β * M) * Z ≤ qlo * Real.exp (-2 * β * M) * Real.exp (β * M) :=
          mul_le_mul_of_nonneg_left hZhi (mul_nonneg hqlo (Real.exp_pos _).le)
      _ = qlo * Real.exp (-β * M) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ q i x * Real.exp (-β * convMeas K r x) :=
          mul_le_mul hx.1 (hE x).1 (Real.exp_pos _).le hqx0
  · rw [div_le_iff₀ hZpos]
    calc q i x * Real.exp (-β * convMeas K r x) ≤ qhi * Real.exp (β * M) :=
          mul_le_mul hx.2 (hE x).2 (Real.exp_pos _).le (hqx0.trans hx.2)
      _ = qhi * Real.exp (2 * β * M) * Real.exp (-β * M) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ qhi * Real.exp (2 * β * M) * Z :=
          mul_le_mul_of_nonneg_left hZlo (mul_nonneg (hqx0.trans hx.2) (Real.exp_pos _).le)

/-! ### Laws -/

/-- A Gibbs law with a measurable pair kernel bounded below is a probability measure. -/
theorem isProbabilityMeasure_repLaw {g : Torus d → ℝ} (hgm : Measurable g) {c : ℝ}
    (hgc : ∀ x, c ≤ g x) {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ}
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) : IsProbabilityMeasure (repLaw g β q) :=
  (Gibbs.gibbs_wellDefined_of_lowerBound hgm (L := max (-c) 0) (le_max_right _ _)
    (fun x => by have := hgc x; have := le_max_left (-c) 0; linarith) hβ hqm hq0 hq1).2.2

theorem isProbabilityMeasure_tiltLaw {S K : Torus d → ℝ} (hSm : Measurable S)
    (hS0 : ∀ x, 0 ≤ S x) (hKc : Continuous K) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    (r : Measure (Torus d)) [IsProbabilityMeasure r] :
    IsProbabilityMeasure (tiltLaw S K β q r) :=
  isProbabilityMeasure_repLaw hSm hS0 hβ (measurable_tiltRef hKc β hqm r)
    (tiltRef_nonneg_ae hKc β hq0 hq1 r) (integral_tiltRef hKc β hqm hq0 hq1 r)

end Tilt

end UniformLSI.Lib.SmoothTransfer
