module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Assemble
public import UniformLSI.Lib.GlobalPI.Basic
public import UniformLSI.Lib.GroundState.Rothaus

/-!
# `lem:common-smooth-transfer`

Smooth positive interaction transfer: if every tilted law `Q_r` satisfies the defective
inequality `Ent_{Q_r}(u²) ≤ A 𝓔_{Q_r}(u) + D Q_r(u²)` on smooth tests, then the Gibbs law `P`
with pair kernel `S + K` satisfies, on the gradient-graph closure,
`Ent_P(f²) ≤ (1+η) A ‖v‖² + (D + D_K √((1+η) A β/2 · (1 + (1+η⁻¹) A β L_K²/2))) ‖f‖²`.

The smooth-test bound (`smooth_transfer_smooth`) is first transported from a.e. nonnegative to
everywhere nonnegative references, then extended to the closure by lower semicontinuity of the
entropy in `L¹` (`Ext.entropyExt_le_liminf`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexOrder

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState UniformLSI.Lib.LSI

variable {d N : ℕ}

/-! ### `L²` facts -/

theorem norm_sq_Lp_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)

theorem norm_sq_Lp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Lp ℝ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  rw [norm_sq_Lp_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun x => by beta_reduce; rw [Real.norm_eq_abs, sq_abs])

theorem abs_sq_sub_sq_le (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    |a ^ 2 - b ^ 2| ≤ (1 + 1 / t) * (a - b) ^ 2 + t * b ^ 2 := by
  set c := a - b
  have hab : a ^ 2 - b ^ 2 = c ^ 2 + 2 * b * c := by simp only [c]; ring
  have k1 : 0 ≤ 1 / t * (c - t * b) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have k2 : 0 ≤ 1 / t * (c + t * b) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have e1 : 1 / t * (c - t * b) ^ 2 = 1 / t * c ^ 2 + t * b ^ 2 - 2 * b * c := by
    field_simp; ring
  have e2 : 1 / t * (c + t * b) ^ 2 = 1 / t * c ^ 2 + t * b ^ 2 + 2 * b * c := by
    field_simp; ring
  rw [hab, abs_le]
  constructor <;> nlinarith [sq_nonneg c]

/-- `f_k → f` in `L²` gives `f_k² → f²` in `L¹`. -/
theorem tendsto_integral_abs_sq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {fk : ℕ → Lp ℝ 2 μ} {f : Lp ℝ 2 μ} (h : Tendsto fk atTop (𝓝 f)) :
    Tendsto (fun k => ∫ x, |fk k x ^ 2 - f x ^ 2| ∂μ) atTop (𝓝 0) := by
  have hn : Tendsto (fun k => ‖fk k - f‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 h
  have hsq : ∀ g : Lp ℝ 2 μ, Integrable (fun x => g x ^ 2) μ := fun g =>
    (Lp.memLp g).integrable_sq
  have hbound : ∀ k (t : ℝ), 0 < t →
      ∫ x, |fk k x ^ 2 - f x ^ 2| ∂μ ≤ (1 + 1 / t) * ‖fk k - f‖ ^ 2 + t * ‖f‖ ^ 2 := by
    intro k t ht
    rw [norm_sq_Lp_real, norm_sq_Lp_real]
    have hsub : (fun x => (fk k - f) x ^ 2) =ᵐ[μ] fun x => (fk k x - f x) ^ 2 :=
      (Lp.coeFn_sub (fk k) f).mono fun x hx => by beta_reduce; rw [hx]; rfl
    rw [integral_congr_ae hsub, ← integral_const_mul, ← integral_const_mul]
    have i1 : Integrable (fun x => (1 + 1 / t) * (fk k x - f x) ^ 2) μ := by
      refine ((hsq (fk k - f)).congr hsub).const_mul _
    have i2 : Integrable (fun x => t * f x ^ 2) μ := (hsq f).const_mul _
    rw [← integral_add i1 i2]
    exact integral_mono ((hsq (fk k)).sub (hsq f)).abs (i1.add i2) fun x =>
      abs_sq_sub_sq_le _ _ ht
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun k =>
    lt_of_lt_of_le ha (integral_nonneg fun _ => abs_nonneg _), fun ε hε => ?_⟩
  set F := ‖f‖ ^ 2
  have hF : 0 ≤ F := sq_nonneg _
  set t := ε / (2 * (F + 1))
  have ht : 0 < t := by positivity
  have htF : t * F < ε / 2 := by
    simp only [t]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlim : Tendsto (fun k => (1 + 1 / t) * ‖fk k - f‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hn.pow 2).const_mul (1 + 1 / t)
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with k hk
  have := hbound k t ht
  linarith

/-! ### From smooth tests to the closure -/

theorem entropyExt_le_of_mem_closure {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (a b : ℝ)
    (hsm : ∀ (g : Config d N → ℝ) (hg : IsSmoothTest g),
      entropyExt P (fun X => (g X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hg).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (a * ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂P + b * ∫ X, g X ^ 2 ∂P))
    (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P) (hfv : (f, v) ∈ gradientGraphClosure P) :
    entropyExt P (fun X => ‖f X‖₊ ^ 2)
        ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
      ENNReal.ofReal (a * ‖v‖ ^ 2 + b * ‖f‖ ^ 2) := by
  unfold gradientGraphClosure at hfv
  obtain ⟨x, hxS, hx⟩ := mem_closure_iff_seq_limit.1 hfv
  choose g hg hgm hgg hxeq using hxS
  have h1 : Tendsto (fun k => (x k).1) atTop (𝓝 f) := (continuous_fst.tendsto _).comp hx
  have h2 : Tendsto (fun k => (x k).2) atTop (𝓝 v) := (continuous_snd.tendsto _).comp hx
  have hcoe : ∀ y : ℝ, ((‖y‖₊ ^ 2 : ℝ≥0) : ℝ) = y ^ 2 := fun y => by
    rw [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs]
  have hFnm : ∀ k, AEMeasurable (fun X => ‖(x k).1 X‖₊ ^ 2) P := fun k =>
    (Lp.aestronglyMeasurable _).aemeasurable.nnnorm.pow_const 2
  have hF : Integrable (fun X => ((‖f X‖₊ ^ 2 : ℝ≥0) : ℝ)) P := by
    simp only [hcoe]; exact (Lp.memLp f).integrable_sq
  have hFn : ∀ k, Integrable (fun X => ((‖(x k).1 X‖₊ ^ 2 : ℝ≥0) : ℝ)) P := fun k => by
    simp only [hcoe]; exact (Lp.memLp _).integrable_sq
  have hconv : Tendsto (fun k => ∫ X, |((‖(x k).1 X‖₊ ^ 2 : ℝ≥0) : ℝ) -
      ((‖f X‖₊ ^ 2 : ℝ≥0) : ℝ)| ∂P) atTop (𝓝 0) := by
    simp only [hcoe]; exact tendsto_integral_abs_sq_sub h1
  have hlsc := Ext.entropyExt_le_liminf (μ := P) (fun k X => ‖(x k).1 X‖₊ ^ 2) hFnm
    (fun X => ‖f X‖₊ ^ 2) ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) hF hFn
    hconv
  refine hlsc.trans ?_
  have hk : ∀ k, entropyExt P (fun X => ‖(x k).1 X‖₊ ^ 2) (hFnm k) ≤
      ENNReal.ofReal (a * ‖(x k).2‖ ^ 2 + b * ‖(x k).1‖ ^ 2) := by
    intro k
    have e1 : (x k).1 = (hgm k).toLp (g k) := by rw [hxeq k]
    have e2 : (x k).2 = (hgg k).toLp (labeledGradient (g k) (hg k)) := by rw [hxeq k]
    have hae1 : ⇑((x k).1) =ᵐ[P] g k := by rw [e1]; exact (hgm k).coeFn_toLp
    have hae2 : ⇑((x k).2) =ᵐ[P] labeledGradient (g k) (hg k) := by
      rw [e2]; exact (hgg k).coeFn_toLp
    rw [Ext.entropyExt_congr_ae P _ (fun X => (g k X ^ 2).toNNReal) (hFnm k)
      ((measurable_of_isSmoothTest (hg k)).pow_const 2).real_toNNReal.aemeasurable
      (hae1.mono fun X hX => by
        simp only
        rw [hX]
        ext
        rw [hcoe, Real.coe_toNNReal _ (sq_nonneg _)])]
    refine (hsm (g k) (hg k)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [norm_sq_Lp_eq_integral, norm_sq_Lp_real]
    congr 2
    · exact integral_congr_ae (hae2.mono fun X hX => by simp only; rw [hX])
    · exact integral_congr_ae (hae1.mono fun X hX => by simp only; rw [hX])
  have hlim : Tendsto (fun k => ENNReal.ofReal (a * ‖(x k).2‖ ^ 2 + b * ‖(x k).1‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (a * ‖v‖ ^ 2 + b * ‖f‖ ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((h2.norm.pow 2).const_mul a).add ((h1.norm.pow 2).const_mul b))
  calc liminf (fun k => entropyExt P (fun X => ‖(x k).1 X‖₊ ^ 2) (hFnm k)) atTop
      ≤ liminf (fun k => ENNReal.ofReal (a * ‖(x k).2‖ ^ 2 + b * ‖(x k).1‖ ^ 2)) atTop :=
        liminf_le_liminf (Eventually.of_forall hk)
    _ = _ := hlim.liminf_eq

/-! ### The smooth-test bound for the original references -/

theorem entropyExt_eq_zero_of_N_eq_zero {P : Measure (Config d 0)} [IsProbabilityMeasure P]
    (F : Config d 0 → ℝ≥0) (hF : AEMeasurable F P) : entropyExt P F hF = 0 := by
  rw [Ext.entropyExt_congr_ae P F (fun _ => F default) hF aemeasurable_const
    (ae_of_all _ fun X => by rw [Subsingleton.elim X default])]
  exact entropyExt_const_eq_zero _ _

theorem smooth_entropy_bound (hN : 0 < N) {S K : Torus d → ℝ} (hSm : Measurable S)
    (hS0 : ∀ x, 0 ≤ S x) (hKc : Continuous K)
    (hKF : ∀ k : Fin d → ℤ, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β q r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β q r))
    {η : ℝ} (hη : 0 < η) [hP : IsProbabilityMeasure (repLaw (fun z => S z + K z) β q)]
    (g : Config d N → ℝ) (hg : IsSmoothTest g) :
    entropyExt (repLaw (fun z => S z + K z) β q) (fun X => (g X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hg).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal ((1 + η) * A *
        ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂repLaw (fun z => S z + K z) β q +
        (D + fourierDefect K * Real.sqrt ((1 + η) * A * β / 2 *
          (1 + (1 + η⁻¹) * A * β * fourierLip K ^ 2 / 2))) *
          ∫ X, g X ^ 2 ∂repLaw (fun z => S z + K z) β q) := by
  set qp : Fin N → Torus d → ℝ := fun i x => max (q i x) 0
  have hqpm : ∀ i, Measurable (qp i) := fun i => (hqm i).max measurable_const
  have hqp0 : ∀ i x, 0 ≤ qp i x := fun i x => le_max_right _ _
  have hqae : ∀ i, q i =ᵐ[torusHaar d] qp i := fun i =>
    (hq0 i).mono fun x hx => (max_eq_left hx).symm
  have hqp1 : ∀ i, ∫ x, qp i x ∂torusHaar d = 1 := fun i =>
    (integral_congr_ae (hqae i)).symm.trans (hq1 i)
  have hPeq : repLaw (fun z => S z + K z) β q = repLaw (fun z => S z + K z) β qp :=
    GlobalPI.repLaw_congr_ae _ β hqae
  have htilt : ∀ (r : Measure (Torus d)), tiltLaw S K β qp r = tiltLaw S K β q r := by
    intro r
    unfold tiltLaw
    refine GlobalPI.repLaw_congr_ae S β fun i => ?_
    have hden : ∫ z, qp i z * Real.exp (-β * convMeas K r z) ∂torusHaar d =
        ∫ z, q i z * Real.exp (-β * convMeas K r z) ∂torusHaar d :=
      integral_congr_ae ((hqae i).mono fun z hz => by simp only; rw [hz])
    filter_upwards [hqae i] with x hx
    unfold tiltRef
    rw [hden, hx]
  have hQp : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β qp r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β qp r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β qp r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β qp r) := by
    intro r _ hT u hu
    revert hT
    rw [htilt r]
    intro hT
    exact hQ r u hu
  revert hP
  rw [hPeq]
  intro hP
  obtain ⟨Cg, -, hCg⟩ := (bm_of_isSmoothTest hg).exists_bound
  rw [entropyExt_eq_ofReal_entR _ (fun X => g X ^ 2)
    ((measurable_of_isSmoothTest hg).pow_const 2) (fun X => sq_nonneg _) (K := Cg ^ 2)
    (fun X => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCg X) 2)]
  exact ENNReal.ofReal_le_ofReal (smooth_transfer_smooth hN hSm hS0 hKc hKF hKs hβ hqpm hqp0
    hqp1 hA hD hη hQp g hg)

/-! ### The lemma -/

/-- **Smooth positive interaction transfer** (`lem:common-smooth-transfer`), `η`-form. -/
theorem smooth_transfer_eta {S K : Torus d → ℝ} (hSm : Measurable S) (hS0 : ∀ x, 0 ≤ S x)
    (hKc : Continuous K) (hKe : ∀ x, K (-x) = K x)
    (hKF : ∀ k : Fin d → ℤ, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β q r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β q r))
    {η : ℝ} (hη : 0 < η) :
    let P := repLaw (fun z => S z + K z) β q
    ∃ _ : IsProbabilityMeasure P,
    ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
      (f, v) ∈ gradientGraphClosure P →
      entropyExt P (fun X => ‖f X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal ((1 + η) * A * ‖v‖ ^ 2 +
          (D + fourierDefect K * Real.sqrt ((1 + η) * A * β / 2 *
            (1 + (1 + η⁻¹) * A * β * fourierLip K ^ 2 / 2))) * ‖f‖ ^ 2) := by
  -- `hKe` (evenness of `K`) is part of the statement but is not needed by the proof:
  -- `hKF` already forces `K̂` to be real, hence even.
  have _ := hKe
  intro P
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_repLaw (hSm.add hKc.measurable) (c := -M)
      (fun x => by show -M ≤ S x + K x; have := (abs_le.1 (hM x)).1; linarith [hS0 x])
      hβ hqm hq0 hq1
  refine ⟨hP, fun f v hfv => ?_⟩
  refine entropyExt_le_of_mem_closure _ _ (fun g hg => ?_) f v hfv
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [entropyExt_eq_zero_of_N_eq_zero]
    exact zero_le
  · exact smooth_entropy_bound hN hSm hS0 hKc hKF hKs hβ hqm hq0 hq1 hA hD hQ hη g hg

/-- **Smooth positive interaction transfer** (`lem:common-smooth-transfer`), `η = 1`. -/
theorem smooth_transfer {S K : Torus d → ℝ} (hSm : Measurable S) (hS0 : ∀ x, 0 ≤ S x)
    (hKc : Continuous K) (hKe : ∀ x, K (-x) = K x)
    (hKF : ∀ k : Fin d → ℤ, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β q r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β q r)) :
    let P := repLaw (fun z => S z + K z) β q
    ∃ _ : IsProbabilityMeasure P, ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
      (f, v) ∈ gradientGraphClosure P →
      entropyExt P (fun X => ‖f X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal (2 * A * ‖v‖ ^ 2 +
          (D + fourierDefect K * Real.sqrt (A * β + A ^ 2 * β ^ 2 * fourierLip K ^ 2)) *
            ‖f‖ ^ 2) := by
  intro P
  obtain ⟨hP, h⟩ := smooth_transfer_eta hSm hS0 hKc hKe hKF hKs hβ hqm hq0 hq1 hA hD hQ
    one_pos
  refine ⟨hP, fun f v hfv => (h f v hfv).trans (le_of_eq ?_)⟩
  have e : (1 + 1) * A * β / 2 * (1 + (1 + (1 : ℝ)⁻¹) * A * β * fourierLip K ^ 2 / 2) =
      A * β + A ^ 2 * β ^ 2 * fourierLip K ^ 2 := by
    norm_num; ring
  rw [e]
  congr 1
  ring

end UniformLSI.Lib.SmoothTransfer
