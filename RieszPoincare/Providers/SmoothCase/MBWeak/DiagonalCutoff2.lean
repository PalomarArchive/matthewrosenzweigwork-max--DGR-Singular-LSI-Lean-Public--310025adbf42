module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.DiagonalCutoff

@[expose] public section

set_option autoImplicit false

/-!


The `eq:weak` pair kernel `(v(x) - v(y))·∇g(x - y)` is not a difference kernel, so the proved
`DiagonalCutoffStmt` (kernels `K(x - y)`) does not cover it.  `DiagonalCutoff2Stmt` is the

diagonal with `|K x y| ≤ C_K(1 + |x - y|^{-s})`.  The proof generalizes
`MacroBnd/DiagonalCutoff.lean`: the cutoff is applied to `torusDist x y`; the values of `K` on
the diagonal are irrelevant (collisions are null for `f_N² P`, limit measures have no atoms), so
the measurable modification `K' = K` off the diagonal, `0` on it, is used.

* `integrable_pairInt2`: for `Q` with `∫ E_u dQ < ∞` (`s < u`) the pair functional
  `μ ↦ ∬ K dμ dμ` is `Q`-integrable (used for `eq:weak#localization` and the assembly).
* `diagonalCutoff2 : DiagonalCutoff2Stmt` — PROVED.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff

namespace RieszPoincare.Providers.SmoothCase.MBWeak

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MacroBnd

/-- Formal statement. -/
def DiagonalCutoff2Stmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
      (f : ∀ k, Configuration d (N k) → ℝ) (φ : ℕ → ℕ) (Q : ProbabilityMeasure (EmpSpace d))
      (βlim : ℝ),
      MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f φ Q βlim → 0 < βlim →
      ∀ (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ) (CK : ℝ),
        ContinuousOn (Function.uncurry K) {p | p.1 ≠ p.2} →
        (∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) →
        ∀ F : EmpSpace d →ᵇ ℝ,
          Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * F (emp X) *
              (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0))
              ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
            atTop (𝓝 (∫ μ, F μ * ∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure
              ∂(Q : Measure (EmpSpace d))))

variable {d : ℕ}

attribute [local instance] topPMProd topPMPair

/-! ### Cutoffs of two-variable kernels -/

/-- The far part `K(x, y)(1 - χ_r(x - y))`. -/
noncomputable def kfar2 (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ) (r : ℝ)
    (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) : ℝ :=
  K p.1 p.2 * (1 - cutoff r (p.1 - p.2))

theorem isOpen_offDiag2 :
    IsOpen {p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) | p.1 ≠ p.2} :=
  isOpen_ne_fun continuous_fst continuous_snd

theorem continuous_kfar2 {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hK : ContinuousOn (Function.uncurry K) {p | p.1 ≠ p.2}) {r : ℝ} (hr : 0 < r) :
    Continuous (kfar2 K r) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 = p.2
  · have hopen : IsOpen {q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) |
        torusDist q.1 q.2 < r / 2} := isOpen_lt continuous_torusDist continuous_const
    have hmem : p ∈ {q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) |
        torusDist q.1 q.2 < r / 2} := by
      simp only [Set.mem_ofPred_eq, hp, torusDist_self]; positivity
    have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 p] kfar2 K r := by
      filter_upwards [hopen.mem_nhds hmem] with q hq
      have h' : torusDist (q.1 - q.2) 0 < r / 2 := by rwa [torusDist_sub_zero]
      simp [kfar2, cutoff_eq_one hr h']
    exact continuousAt_const.congr hev
  · have h1 : ContinuousAt (Function.uncurry K) p := hK.continuousAt (isOpen_offDiag2.mem_nhds hp)
    have h2 : ContinuousAt (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
        1 - cutoff r (q.1 - q.2)) p :=
      (continuous_const.sub ((continuous_cutoff r).comp
        (continuous_fst.sub continuous_snd))).continuousAt
    exact h1.mul h2

theorem abs_sub_kfar2_le (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ) {r : ℝ}
    (hr : 0 < r) (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) :
    |K p.1 p.2 - kfar2 K r p| ≤ if torusDist p.1 p.2 < r then |K p.1 p.2| else 0 := by
  have e : K p.1 p.2 - kfar2 K r p = K p.1 p.2 * cutoff r (p.1 - p.2) := by rw [kfar2]; ring
  rw [e, abs_mul, abs_of_nonneg (cutoff_nonneg r _)]
  split_ifs with h
  · exact mul_le_of_le_one_right (abs_nonneg _) (cutoff_le_one r _)
  · rw [cutoff_eq_zero hr (by rw [torusDist_sub_zero]; exact not_lt.1 h), mul_zero]

theorem ck2_nonneg {s CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s) : 0 ≤ CK := by
  have := hKb 0 0
  rw [torusDist_self, Real.zero_rpow (by linarith), add_zero, mul_one] at this
  exact (abs_nonneg _).trans this

theorem abs_kfar2_le {s CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s) {r : ℝ} (hr : 0 < r)
    (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) :
    |kfar2 K r p| ≤ CK * (1 + (r / 2) ^ (-s)) := by
  have hCK := ck2_nonneg hKb hs
  by_cases h : torusDist p.1 p.2 < r / 2
  · have h' : torusDist (p.1 - p.2) 0 < r / 2 := by rwa [torusDist_sub_zero]
    simp only [kfar2, cutoff_eq_one hr h', sub_self, mul_zero, abs_zero]; positivity
  · push Not at h
    have h0 : |kfar2 K r p| ≤ |K p.1 p.2| := by
      rw [kfar2, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith [cutoff_nonneg r (p.1 - p.2),
        cutoff_le_one r (p.1 - p.2)]
    refine h0.trans ((hKb _ _).trans ?_)
    have : torusDist p.1 p.2 ^ (-s) ≤ (r / 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) hCK

/-- Near the diagonal: `k ≤ C_K(1 + ρ^{-s})`, `0 < ρ < r ≤ 1` gives `k ≤ 2 C_K r^{u-s} ρ^{-u}`. -/
theorem near_le {s u CK ρ r k : ℝ} (hk : k ≤ CK * (1 + ρ ^ (-s))) (hCK : 0 ≤ CK)
    (hs : 0 < s) (hsu : s < u) (hr1 : r ≤ 1) (hρ0 : 0 < ρ) (hρr : ρ < r) :
    k ≤ 2 * CK * r ^ (u - s) * ρ ^ (-u) := by
  have h1 : 1 ≤ ρ ^ (-s) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 (by linarith) (by linarith)
  have h2 : ρ ^ (-s) = ρ ^ (u - s) * ρ ^ (-u) := by
    rw [← Real.rpow_add hρ0]; congr 1; ring
  have h3 : ρ ^ (u - s) ≤ r ^ (u - s) := Real.rpow_le_rpow hρ0.le hρr.le (by linarith)
  have h4 : 0 ≤ ρ ^ (-u) := Real.rpow_nonneg hρ0.le _
  calc k ≤ CK * (1 + ρ ^ (-s)) := hk
    _ ≤ CK * (2 * ρ ^ (-s)) := mul_le_mul_of_nonneg_left (by linarith) hCK
    _ = 2 * CK * (ρ ^ (u - s) * ρ ^ (-u)) := by rw [h2]; ring
    _ ≤ 2 * CK * (r ^ (u - s) * ρ ^ (-u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h4) (by positivity)
    _ = _ := by ring

theorem ofReal_K2_near_le {s u CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s) (hsu : s < u)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x y : UnitAddTorus (Fin d)) :
    ENNReal.ofReal (if torusDist x y < r then |K x y| else 0) ≤
      ENNReal.ofReal (2 * CK * r ^ (u - s)) * (ENNReal.ofReal (torusDist x y)) ^ (-u) := by
  have hCK := ck2_nonneg hKb hs
  split_ifs with h
  · rcases (torusDist_nonneg x y).eq_or_lt with h0 | h0
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
      rcases hCK.eq_or_lt with hc | hc
      · have := hKb x y
        rw [← h0, Real.zero_rpow (by linarith), add_zero, mul_one, ← hc] at this
        rw [abs_nonpos_iff.1 this, abs_zero, ENNReal.ofReal_zero]; exact zero_le
      · rw [ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
        exact le_top
    · rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (near_le (hKb x y) hCK hs hsu hr1 h0 h)
  · rw [ENNReal.ofReal_zero]; exact zero_le

theorem integrable_K2_prod {s u CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s) (hsu : s ≤ u)
    {μ : EmpSpace d} (hμ : uEnergy u μ ≠ ⊤) :
    Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => K p.1 p.2)
      (μ.toMeasure.prod μ.toMeasure) := by
  have hCK := ck2_nonneg hKb hs
  have hR := ((integrable_rpow_prod (by linarith) hμ).add (integrable_const 2)).const_mul CK
  refine hR.mono' hKm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (hKb _ _).trans (mul_le_mul_of_nonneg_left ?_ hCK)
  have := rpow_neg_le_one_add (torusDist_nonneg p.1 p.2) hs hsu
  simp only [Pi.add_apply]
  linarith

/-! ### Pair functionals of continuous two-variable kernels -/

/-- `∬ H(x, y) dμ dμ`, as an integral over `μ ⊗ μ`. -/
noncomputable def pairFun2 (H : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ)
    (μ : EmpSpace d) : ℝ :=
  ∫ p, H p ∂(μ.toMeasure.prod μ.toMeasure)

noncomputable def bcf2 {H : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ}
    (hH : Continuous H) : (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨H, hH⟩

theorem continuous_pairFun2 {H : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ}
    (hH : Continuous H) : Continuous (pairFun2 (d := d) H) := by
  have h1 := @ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) _ _ Prod.opensMeasurableSpace (bcf2 hH)
  have h2 : Continuous (fun μ : ProbabilityMeasure (UnitAddTorus (Fin d)) =>
      ProbabilityMeasure.prod μ μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact h1.comp h2

noncomputable def pairFun2BCF {H : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ}
    (hH : Continuous H) : EmpSpace d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨pairFun2 H, continuous_pairFun2 hH⟩

theorem pairFun2_emp {n : ℕ} (hn : n ≠ 0)
    {H : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ} (hH : Continuous H)
    (X : Fin n → UnitAddTorus (Fin d)) :
    pairFun2 H (emp X) = ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, H (X i, X j) := by
  unfold pairFun2
  rw [emp_toMeasure hn X]
  have : IsProbabilityMeasure (empMeasure X) := isProbabilityMeasure_empMeasure hn X
  rw [integral_prod H ((bcf2 hH).integrable _)]
  have hin : ∀ x, ∫ y, H (x, y) ∂(empMeasure X) = (n : ℝ)⁻¹ * ∑ j, H (x, X j) := fun x => by
    have := integral_empMeasure X (BoundedContinuousFunction.mkOfCompact
      ⟨fun y => H (x, y), hH.comp (Continuous.prodMk_right x)⟩)
    simpa using this
  simp_rw [hin]
  have := integral_empMeasure X (BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (n : ℝ)⁻¹ * ∑ j, H (x, X j), continuous_const.mul
      (continuous_finsetSum _ fun j _ => hH.comp (Continuous.prodMk_left (X j)))⟩)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at this
  rw [this, ← mul_sum]
  field_simp

theorem abs_pairFun2_le {H : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ} {M : ℝ}
    (hH : ∀ p, |H p| ≤ M) (μ : EmpSpace d) : |pairFun2 H μ| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := μ.toMeasure.prod μ.toMeasure)
    (f := H) (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hH _))
  simpa [pairFun2] using this

/-- `|∬ K - ∬ K_far| ≤ 2 C_K r^{u-s} E_u(μ)` for `μ` of finite `u`-energy. -/
theorem abs_pair2_sub_far_le {s u CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hK : ContinuousOn (Function.uncurry K) {p | p.1 ≠ p.2})
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s)))
    (hs : 0 < s) (hsu : s < u) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {μ : EmpSpace d} (hμ : uEnergy u μ ≠ ⊤) :
    |(∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure) - pairFun2 (kfar2 K r) μ| ≤
      2 * CK * r ^ (u - s) * (uEnergy u μ).toReal := by
  have hCK := ck2_nonneg hKb hs
  have hKi := integrable_K2_prod hKm hKb hs hsu.le hμ
  have hFi : Integrable (kfar2 K r) (μ.toMeasure.prod μ.toMeasure) :=
    (bcf2 (continuous_kfar2 hK hr)).integrable _
  have hmeasE : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      (ENNReal.ofReal (torusDist p.1 p.2)) ^ (-u)) :=
    (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp continuous_torusDist)).measurable
  rw [← integral_prod (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => K p.1 p.2) hKi,
    pairFun2, ← integral_sub hKi hFi]
  refine (abs_integral_le_integral_abs).trans ?_
  have hgi : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      |K p.1 p.2 - kfar2 K r p|) (μ.toMeasure.prod μ.toMeasure) := (hKi.sub hFi).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => abs_nonneg _)
    hgi.aestronglyMeasurable]
  have hle : ∫⁻ p, ENNReal.ofReal |K p.1 p.2 - kfar2 K r p|
      ∂(μ.toMeasure.prod μ.toMeasure) ≤
      ENNReal.ofReal (2 * CK * r ^ (u - s)) * uEnergy u μ := by
    rw [uEnergy, ← lintegral_prod _ hmeasE.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    exact (ENNReal.ofReal_le_ofReal (abs_sub_kfar2_le K hr p)).trans
      (ofReal_K2_near_le hKb hs hsu hr hr1 p.1 p.2)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ) hle).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The pair functional of a kernel of size `C_K(1 + ρ^{-s})` is `Q`-integrable when
`∫ E_u dQ < ∞`, `s < u`; it is the a.e. limit of the continuous far parts. -/
theorem integrable_pairInt2 {s u CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hK : ContinuousOn (Function.uncurry K) {p | p.1 ≠ p.2})
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s) (hsu : s < u)
    (Q : Measure (EmpSpace d)) [IsFiniteMeasure Q] (hQ : ∫⁻ μ, uEnergy u μ ∂Q ≠ ⊤) :
    Integrable (fun μ : EmpSpace d => ∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure) Q := by
  have hCK := ck2_nonneg hKb hs
  have hu : 0 < u := by linarith
  have hfin : ∀ᵐ μ ∂Q, uEnergy u μ ≠ ⊤ :=
    (ae_lt_top (measurable_uEnergy hu) hQ).mono fun μ h => h.ne
  set Ψ : EmpSpace d → ℝ := fun μ => ∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure with hΨ
  have hEint : Integrable (fun μ => (uEnergy u μ).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top (measurable_uEnergy hu).aemeasurable hQ
  have hdiff : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᵐ μ ∂Q,
      |Ψ μ - pairFun2 (kfar2 K r) μ| ≤ 2 * CK * r ^ (u - s) * (uEnergy u μ).toReal :=
    fun r hr hr1 => hfin.mono fun μ hμ => abs_pair2_sub_far_le hKm hK hKb hs hsu hr hr1 hμ
  have hΨmeas : AEStronglyMeasurable Ψ Q := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n => pairFun2 (kfar2 K (rSeq n)))
      (fun n => (continuous_pairFun2 (continuous_kfar2 hK (rSeq_pos n))).aestronglyMeasurable) ?_
    have hall : ∀ᵐ μ ∂Q, ∀ n,
        |Ψ μ - pairFun2 (kfar2 K (rSeq n)) μ| ≤
          2 * CK * rSeq n ^ (u - s) * (uEnergy u μ).toReal :=
      ae_all_iff.2 fun n => hdiff _ (rSeq_pos n) (rSeq_le_one n)
    filter_upwards [hall] with μ hμ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => 2 * CK * rSeq n ^ (u - s) * (uEnergy u μ).toReal)
      (fun n => norm_nonneg _) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]; exact hμ n
    · have := ((tendsto_rSeq_rpow (by linarith : 0 < u - s)).const_mul (2 * CK)).mul_const
        (uEnergy u μ).toReal
      simpa using this
  refine ((integrable_const (CK * (1 + (1 / 2) ^ (-s)))).add
    (hEint.const_mul (2 * CK * 1 ^ (u - s)))).mono' hΨmeas ?_
  filter_upwards [hdiff 1 one_pos le_rfl] with μ hμ
  have h1 := abs_pairFun2_le (abs_kfar2_le hKb hs one_pos) μ
  rw [Real.norm_eq_abs]
  have : |Ψ μ| ≤ |Ψ μ - pairFun2 (kfar2 K 1) μ| + |pairFun2 (kfar2 K 1) μ| := by
    have := abs_add_le (Ψ μ - pairFun2 (kfar2 K 1) μ) (pairFun2 (kfar2 K 1) μ)
    rwa [sub_add_cancel] at this
  simp only [Pi.add_apply]
  linarith

/-! ### Empirical sums -/

theorem nearSum2_le {n : ℕ} {s u CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s) (hsu : s < u)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (X : Fin n → UnitAddTorus (Fin d))
    (hX : ∀ i j, i ≠ j → X i ≠ X j) :
    ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i) (X j)| else 0) ≤
      2 * CK * r ^ (u - s) *
        ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) := by
  have hCK := ck2_nonneg hKb hs
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · by_cases hρ : torusDist (X i) (X j) < r
    · rw [if_pos ⟨hij, hρ⟩, if_pos hij]
      exact near_le (hKb _ _) hCK hs hsu hr1 (torusDist_pos (hX i j hij)) hρ
    · rw [if_neg (fun h => hρ h.2), if_pos hij]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (torusDist_nonneg _ _) _)

theorem abs_offSum2_sub_le {n : ℕ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ} {r : ℝ}
    (hr : 0 < r) (X : Fin n → UnitAddTorus (Fin d)) :
    |∑ i, ∑ j, (if i ≠ j then K (X i) (X j) - kfar2 K r (X i, X j) else 0)| ≤
      ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i) (X j)| else 0) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · simp [hij]
  · rw [if_pos hij]
    refine (abs_sub_kfar2_le K hr (X i, X j)).trans ?_
    by_cases hρ : torusDist (X i) (X j) < r
    · rw [if_pos hρ, if_pos ⟨hij, hρ⟩]
    · rw [if_neg hρ, if_neg (fun h => hρ h.2)]

theorem abs_offSum2_le {n : ℕ} {s CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s)
    (X : Fin n → UnitAddTorus (Fin d)) :
    |∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0)| ≤
      CK * (n : ℝ) ^ 2 + CK * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0) := by
  have hCK : 0 ≤ CK := ck2_nonneg hKb hs
  have e : CK * (n : ℝ) ^ 2 + CK * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)
      = ∑ i : Fin n, ∑ j : Fin n,
          (CK + CK * (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)) := by
    simp only [sum_add_distrib, mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · simp [hij, hCK]
  · rw [if_pos hij, if_pos hij]
    have := hKb (X i) (X j)
    linarith

/-- Prelimit integrability of the weighted pair sum of a measurable kernel. -/
theorem integrable_pairSum2 (hd : 2 ≤ d) {s a L κ α : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ} (href : SmoothRef d s L κ α b b₁ b₂ b₃ c₀)
    {f : Configuration d n → ℝ} (hf : f ∈ SmoothCore d n) {CK : ℝ}
    {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ} (hKm : Measurable (Function.uncurry K))
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) {G : EmpSpace d → ℝ}
    (hGm : Measurable G) {MG : ℝ} (hG : ∀ μ, |G μ| ≤ MG) (c : ℝ) :
    Integrable (fun X => f X ^ 2 * G (emp X) *
        (c * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0))) (smoothLaw d s a n β b) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hfS' : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d n y)) := hf
  have hfm : Measurable f := measurable_of_lift hfS'.continuous
  have hI2 := integrable_sq_smoothCore hd hs hsd ha hβ href hf
  have hIs := integrable_sq_offDiag (p := s) hd hs hsd ha hβ href hf hsd
  have hSm : Measurable (fun X : Configuration d n =>
      ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0)) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => by
      by_cases hij : i ≠ j
      · simp only [if_pos hij]
        exact (show Measurable (fun X : Configuration d n => Function.uncurry K (X i, X j)) from
          hKm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
      · simp only [if_neg hij]; exact measurable_const
  refine (((hI2.const_mul (CK * (n : ℝ) ^ 2)).add (hIs.const_mul CK)).const_mul
    (|MG| * |c|)).mono'
    (((hfm.pow_const 2).mul (hGm.comp measurable_emp)).mul
      (measurable_const.mul hSm)).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 := abs_offSum2_le hKb hs0 X
  have h2 : |G (emp X)| ≤ |MG| := (hG _).trans (le_abs_self _)
  calc f X ^ 2 * |G (emp X)| * (|c| * |∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0)|)
      ≤ f X ^ 2 * |MG| * (|c| * (CK * (n : ℝ) ^ 2 +
        CK * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0))) := by
        gcongr
    _ = _ := by simp only [Pi.add_apply]; ring

/-! ### The node, for measurable kernels -/

theorem diagonalCutoff2_meas (hd : 2 ≤ d) {s a B L κ α : ℝ}
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (hL : 0 ≤ L)
    {N : ℕ → ℕ} {β : ℕ → ℝ} {b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ} {c₀ : ℕ → ℝ}
    {f : ∀ k, Configuration d (N k) → ℝ} {φ : ℕ → ℕ} {Q : ProbabilityMeasure (EmpSpace d)}
    {βlim : ℝ} (hML : MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f φ Q βlim) (hβ : 0 < βlim)
    {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ} {CK : ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hK : ContinuousOn (Function.uncurry K) {p | p.1 ≠ p.2})
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (F : EmpSpace d →ᵇ ℝ) :
    Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * F (emp X) *
        (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0))
        ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
      atTop (𝓝 (∫ μ, F μ * ∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure
        ∂(Q : Measure (EmpSpace d)))) := by
  obtain ⟨CU, hCU⟩ := limitUEnergy d hd s a B L κ α hs hsd ha hL βlim hβ
  obtain ⟨hA, hlint, hfin, -⟩ := hCU N β b b₁ b₂ b₃ c₀ f φ Q hML
  obtain ⟨hbad, -, hconv, -⟩ := hML
  obtain ⟨-, hN2, hβk, href, hcore, -, -, -, -⟩ := hbad
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u : ℝ := ((d : ℝ) + s) / 2 with hu_def
  have hsu : s < u := by rw [hu_def]; linarith
  have hu : 0 < u := by linarith
  have hud : u < d := by rw [hu_def]; linarith
  set CU' := max CU 0 with hCU'
  have hCU'0 : 0 ≤ CU' := le_max_right _ _
  have hCK := ck2_nonneg hKb hs0
  set Ψ : EmpSpace d → ℝ := fun μ => ∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure with hΨ
  have hQfin : ∫⁻ μ, uEnergy u μ ∂(Q : Measure (EmpSpace d)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
  have hEint : Integrable (fun μ => (uEnergy u μ).toReal) (Q : Measure (EmpSpace d)) :=
    integrable_toReal_of_lintegral_ne_top (measurable_uEnergy hu).aemeasurable hQfin
  have hEle : ∫ μ, (uEnergy u μ).toReal ∂(Q : Measure (EmpSpace d)) ≤ CU' := by
    rw [integral_toReal (measurable_uEnergy hu).aemeasurable (hfin.mono fun μ h => h.lt_top)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans (le_of_eq ENNReal.toReal_ofReal')
  have hdiff : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᵐ μ ∂(Q : Measure (EmpSpace d)),
      |Ψ μ - pairFun2 (kfar2 K r) μ| ≤ 2 * CK * r ^ (u - s) * (uEnergy u μ).toReal :=
    fun r hr hr1 => hfin.mono fun μ hμ => abs_pair2_sub_far_le hKm hK hKb hs0 hsu hr hr1 hμ
  have hΨint : Integrable Ψ (Q : Measure (EmpSpace d)) :=
    integrable_pairInt2 hKm hK hKb hs0 hsu _ hQfin
  have hFΨ : Integrable (fun μ => F μ * Ψ μ) (Q : Measure (EmpSpace d)) :=
    hΨint.bdd_mul (c := ‖F‖) F.continuous.aestronglyMeasurable
      (ae_of_all _ fun μ => F.norm_coe_le_norm μ)
  set M : ℝ := ‖F‖ * (2 * CK) * CU' with hM
  have hM0 : 0 ≤ M := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (((tendsto_rSeq_rpow (by linarith : 0 < u - s)).const_mul (M + 1)).eventually
    (gt_mem_nhds (by rw [mul_zero]; positivity : (M + 1) * 0 < ε / 3))).exists
  set r := rSeq n with hr_def
  have hr := rSeq_pos n
  have hr1 := rSeq_le_one n
  have hMr : M * r ^ (u - s) < ε / 3 := by
    have : 0 ≤ r ^ (u - s) := Real.rpow_nonneg hr.le _
    nlinarith
  set G : EmpSpace d →ᵇ ℝ := F * pairFun2BCF (continuous_kfar2 hK hr) with hG
  have hGapp : ∀ μ, G μ = F μ * pairFun2 (kfar2 K r) μ := fun μ => rfl
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.1 (hconv G) (ε / 3) (by positivity)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 hA
  refine ⟨max k₁ k₂, fun k hk => ?_⟩
  have hk1 := hk₁ k (le_of_max_le_left hk)
  have hk2 := hk₂ k (le_of_max_le_right hk)
  set P := smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)) with hP
  have hn0 : N (φ k) ≠ 0 := by have := hN2 (φ k); omega
  have hI2 := integrable_sq_smoothCore hd hs hsd ha (hβk (φ k)).1 (href (φ k)) (hcore (φ k))
  have hIu := integrable_sq_offDiag (p := u) hd hs hsd ha (hβk (φ k)).1 (href (φ k))
    (hcore (φ k)) hud
  have hAint : Integrable (fun X => f (φ k) X ^ 2 * F (emp X) *
      (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0))) P :=
    integrable_pairSum2 hd hs hsd ha (hβk (φ k)).1 (href (φ k)) (hcore (φ k)) hKm hKb
      F.continuous.measurable
      (fun μ => (Real.norm_eq_abs _).symm.le.trans (F.norm_coe_le_norm μ)) _
  have hBint : Integrable (fun X => f (φ k) X ^ 2 * G (emp X)) P :=
    hI2.mul_bdd (c := ‖G‖) (G.continuous.measurable.comp measurable_emp).aestronglyMeasurable
      (ae_of_all _ fun X => G.norm_coe_le_norm _)
  -- prelimit difference
  have hAB : |∫ X, f (φ k) X ^ 2 * F (emp X) *
      (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0)) ∂P -
      ∫ X, f (φ k) X ^ 2 * G (emp X) ∂P| ≤ M * r ^ (u - s) := by
    rw [← integral_sub hAint hBint]
    refine (abs_integral_le_integral_abs).trans ?_
    have hle : ∫ X, |f (φ k) X ^ 2 * F (emp X) *
        (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0)) -
        f (φ k) X ^ 2 * G (emp X)| ∂P ≤
        ∫ X, ‖F‖ * (2 * CK * r ^ (u - s)) * (((N (φ k) : ℝ) ^ 2)⁻¹ *
          (f (φ k) X ^ 2 * ∑ i, ∑ j,
            (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0))) ∂P := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun X => abs_nonneg _)
        ((hIu.const_mul _).const_mul _) ?_
      filter_upwards [ae_noCollision hd] with X hX
      rw [hGapp, pairFun2_emp hn0 (continuous_kfar2 hK hr)]
      have hdiag : ∑ i, ∑ j, kfar2 K r (X i, X j) =
          ∑ i, ∑ j, (if i ≠ j then kfar2 K r (X i, X j) else 0) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          have h' : cutoff r (0 : UnitAddTorus (Fin d)) = 1 :=
            cutoff_eq_one hr (by rw [torusDist_self]; positivity)
          rw [if_neg (not_not.2 rfl)]
          simp [kfar2, h']
        · rw [if_pos hij]
      have e : f (φ k) X ^ 2 * F (emp X) *
          (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0)) -
          f (φ k) X ^ 2 * (F (emp X) * (((N (φ k) : ℝ) ^ 2)⁻¹ *
            ∑ i, ∑ j, kfar2 K r (X i, X j))) =
          f (φ k) X ^ 2 * F (emp X) * ((N (φ k) : ℝ) ^ 2)⁻¹ *
            ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) - kfar2 K r (X i, X j) else 0) := by
        rw [hdiag]
        have : ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) - kfar2 K r (X i, X j) else 0) =
            ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0) -
              ∑ i, ∑ j, (if i ≠ j then kfar2 K r (X i, X j) else 0) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [this]; ring
      rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N (φ k) : ℝ) ^ 2)⁻¹)]
      have h1 := (abs_offSum2_sub_le hr X).trans (nearSum2_le hKb hs0 hsu hr hr1 X hX)
      have h2 : |F (emp X)| ≤ ‖F‖ := F.norm_coe_le_norm _
      calc f (φ k) X ^ 2 * |F (emp X)| * ((N (φ k) : ℝ) ^ 2)⁻¹ *
            |∑ i, ∑ j, (if i ≠ j then K (X i) (X j) - kfar2 K r (X i, X j) else 0)|
          ≤ f (φ k) X ^ 2 * ‖F‖ * ((N (φ k) : ℝ) ^ 2)⁻¹ * (2 * CK * r ^ (u - s) *
            ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)) := by gcongr
        _ = _ := by ring
    refine hle.trans ?_
    rw [integral_const_mul, integral_const_mul]
    have hk2' : ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
        ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) ∂P ≤ CU' :=
      hk2.trans (le_max_left _ _)
    rw [hM]
    have h0 : 0 ≤ ‖F‖ * (2 * CK * r ^ (u - s)) := by positivity
    calc ‖F‖ * (2 * CK * r ^ (u - s)) * (((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
          ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) ∂P)
        ≤ ‖F‖ * (2 * CK * r ^ (u - s)) * CU' := mul_le_mul_of_nonneg_left hk2' h0
      _ = _ := by ring
  -- limit difference
  have hLL : |∫ μ, G μ ∂(Q : Measure (EmpSpace d)) -
      ∫ μ, F μ * Ψ μ ∂(Q : Measure (EmpSpace d))| ≤ M * r ^ (u - s) := by
    rw [← integral_sub (G.integrable _) hFΨ]
    refine (abs_integral_le_integral_abs).trans ?_
    have hle : ∫ μ, |G μ - F μ * Ψ μ| ∂(Q : Measure (EmpSpace d)) ≤
        ∫ μ, ‖F‖ * (2 * CK * r ^ (u - s)) * (uEnergy u μ).toReal
          ∂(Q : Measure (EmpSpace d)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun μ => abs_nonneg _)
        (hEint.const_mul _) ?_
      filter_upwards [hdiff r hr hr1] with μ hμ
      rw [hGapp, ← mul_sub, abs_mul, abs_sub_comm]
      have h2 : |F μ| ≤ ‖F‖ := F.norm_coe_le_norm _
      calc |F μ| * |Ψ μ - pairFun2 (kfar2 K r) μ|
          ≤ ‖F‖ * (2 * CK * r ^ (u - s) * (uEnergy u μ).toReal) :=
            mul_le_mul h2 hμ (abs_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    refine hle.trans ?_
    rw [integral_const_mul, hM]
    have h0 : 0 ≤ ‖F‖ * (2 * CK * r ^ (u - s)) := by positivity
    calc ‖F‖ * (2 * CK * r ^ (u - s)) * ∫ μ, (uEnergy u μ).toReal ∂(Q : Measure (EmpSpace d))
        ≤ ‖F‖ * (2 * CK * r ^ (u - s)) * CU' := mul_le_mul_of_nonneg_left hEle h0
      _ = _ := by ring
  rw [Real.dist_eq] at hk1 ⊢
  have hk1' : |∫ X, f (φ k) X ^ 2 * G (emp X) ∂P - ∫ μ, G μ ∂(Q : Measure (EmpSpace d))| <
      ε / 3 := hk1
  have := abs_sub_le (∫ X, f (φ k) X ^ 2 * F (emp X) *
      (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0)) ∂P)
    (∫ X, f (φ k) X ^ 2 * G (emp X) ∂P) (∫ μ, F μ * Ψ μ ∂(Q : Measure (EmpSpace d)))
  have := abs_sub_le (∫ X, f (φ k) X ^ 2 * G (emp X) ∂P)
    (∫ μ, G μ ∂(Q : Measure (EmpSpace d))) (∫ μ, F μ * Ψ μ ∂(Q : Measure (EmpSpace d)))
  linarith

/-! ### Removing the diagonal values -/

/-- `K` with its diagonal values replaced by `0`. -/
noncomputable def offDiagPart (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ)
    (x y : UnitAddTorus (Fin d)) : ℝ :=
  if x = y then 0 else K x y

theorem continuousOn_offDiagPart {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hK : ContinuousOn (Function.uncurry K) {p | p.1 ≠ p.2}) :
    ContinuousOn (Function.uncurry (offDiagPart K)) {p | p.1 ≠ p.2} :=
  hK.congr fun p hp => by
    simp only [Function.uncurry, offDiagPart]
    exact if_neg hp

theorem measurable_offDiagPart {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hK : ContinuousOn (Function.uncurry K) {p | p.1 ≠ p.2}) :
    Measurable (Function.uncurry (offDiagPart K)) := by
  refine measurable_of_restrict_of_restrict_compl isOpen_offDiag2.measurableSet
    (continuousOn_offDiagPart hK).domRestrict.measurable ?_
  have e : ∀ p : ({p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) | p.1 ≠ p.2}ᶜ :
      Set (UnitAddTorus (Fin d) × UnitAddTorus (Fin d))),
      Function.uncurry (offDiagPart K) (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) = 0 :=
    fun p => by
      have hp : (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)).1 =
          (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)).2 := by
        by_contra h; exact p.2 h
      simp only [Function.uncurry, offDiagPart]
      exact if_pos hp
  convert (measurable_const : Measurable fun _ : ({p : UnitAddTorus (Fin d) ×
    UnitAddTorus (Fin d) | p.1 ≠ p.2}ᶜ : Set (UnitAddTorus (Fin d) × UnitAddTorus (Fin d))) =>
      (0 : ℝ)) using 1
  funext p
  exact e p

theorem abs_offDiagPart_le {s CK : ℝ} {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ x y, |K x y| ≤ CK * (1 + torusDist x y ^ (-s))) (hs : 0 < s)
    (x y : UnitAddTorus (Fin d)) :
    |offDiagPart K x y| ≤ CK * (1 + torusDist x y ^ (-s)) := by
  unfold offDiagPart
  split_ifs
  · rw [abs_zero]
    exact mul_nonneg (ck2_nonneg hKb hs)
      (add_nonneg zero_le_one (Real.rpow_nonneg (torusDist_nonneg _ _) _))
  · exact hKb x y

/-- For a measure without atoms the diagonal values do not change the pair integral. -/
theorem pairInt_offDiagPart {K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ}
    {μ : EmpSpace d} (hμ : ∀ x, μ.toMeasure {x} = 0) :
    ∫ x, ∫ y, offDiagPart K x y ∂μ.toMeasure ∂μ.toMeasure =
      ∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae ?_
  have h := (measure_eq_zero_iff_ae_notMem).1 (hμ x)
  filter_upwards [h] with y hy
  simp only [offDiagPart]
  exact if_neg fun h' => hy (by rw [h']; rfl)

/-- Formal statement. -/
theorem diagonalCutoff2 : DiagonalCutoff2Stmt := by
  intro d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f φ Q βlim hML hβ K CK hK hKb F
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have h := diagonalCutoff2_meas hd hs hsd ha hL hML hβ (measurable_offDiagPart hK)
    (continuousOn_offDiagPart hK) (abs_offDiagPart_le hKb hs0) F
  obtain ⟨CU, hCU⟩ := limitUEnergy d hd s a B L κ α hs hsd ha hL βlim hβ
  obtain ⟨-, -, -, hatom⟩ := hCU N β b b₁ b₂ b₃ c₀ f φ Q hML
  have hlim : ∫ μ, F μ * ∫ x, ∫ y, offDiagPart K x y ∂μ.toMeasure ∂μ.toMeasure
      ∂(Q : Measure (EmpSpace d)) = ∫ μ, F μ * ∫ x, ∫ y, K x y ∂μ.toMeasure ∂μ.toMeasure
      ∂(Q : Measure (EmpSpace d)) :=
    integral_congr_ae (hatom.mono fun μ hμ => by simp only [pairInt_offDiagPart hμ])
  rw [hlim] at h
  refine h.congr fun k => integral_congr_ae ?_
  filter_upwards [ae_noCollision hd] with X hX
  have hsum : ∑ i, ∑ j, (if i ≠ j then offDiagPart K (X i) (X j) else 0) =
      ∑ i, ∑ j, (if i ≠ j then K (X i) (X j) else 0) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases hij : i ≠ j
      · rw [if_pos hij, if_pos hij, offDiagPart, if_neg (hX i j hij)]
      · rw [if_neg hij, if_neg hij]
  simp only [hsum]

end RieszPoincare.Providers.SmoothCase.MBWeak
