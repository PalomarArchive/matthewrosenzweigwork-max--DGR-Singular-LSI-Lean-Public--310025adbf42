module

public import RieszPoincare.Providers.SmoothCase.Macro.Law
public import RieszPoincare.Providers.SmoothCase.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# `thm:scoreextension#macro-levels` from `eq:macrobnd` (CONDITIONAL)

Source L1553–L1560: "take `K` above ... the density bound `C_*` in `eq:macrobnd` ... For fixed
`r₀ > 0`, each grid cube `Q` of side `r > r₀` is a continuity set of every limiting empirical
measure from Section `sec:macro`, up to a `Π`-null set, and `μ(Q) ≤ C_* r^d < K r^u`.  The
continuous mapping theorem and the finiteness of this family of cubes show that the probability
of a violation above `r₀` tends to zero."

* `MacroBndStmt` — the source claim `eq:macrobnd` (L654–L664) for the hypothetical sequences of
  `eq:bad`: there is `C_*` depending only on the data such that along every subsequence on which
  the law of `μ_N` under `f_N² P` converges (in the integral form of weak convergence) to some
  `Q ∈ 𝒫(𝒫(𝕋^d))`, `Q`-almost every `μ` has density `≤ C_*`, i.e. `μ(A) ≤ C_* |A|`.
  **It is NOT proved here; it is a premise of the conditional helper below.**
* `macroLevels_of_macroBnd : MacroBndStmt → MacroLevelsStmt` — CONDITIONAL HELPER (distinct name,
  not the source node `eq:macrobnd`): the compactness extraction
  (`eq:macrobnd#empirical-limit-extraction`), the finiteness of the cube family and the
  portmanteau theorem for the closed cubes `closedCell` (proof-route deviation: closed
  enclosures and the closed-set portmanteau in place of continuity sets) give the conclusion.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.Macro

open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.SmoothCase

/-- **`eq:macrobnd`** (source L654–L664, proof L666–L855), for the hypothetical sequences of
`eq:bad` (`BadSeq`): a constant `C_*` depending only on the data bounds the density of
`Q`-almost every limiting empirical measure, for every subsequential limit `Q` of the law of
`μ_N` under `f_N² P`.  NOT PROVED: premise of `macroLevels_of_macroBnd`. -/
def MacroBndStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∃ Cstar : ℝ,
      ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
        (f : ∀ k, Configuration d (N k) → ℝ),
        BadSeq d s a B L κ α N β b b₁ b₂ b₃ c₀ f →
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ Q : ProbabilityMeasure (EmpSpace d),
          (∀ F : EmpSpace d →ᵇ ℝ,
            Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * F (emp X)
                ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
              atTop (𝓝 (∫ μ, F μ ∂(Q : Measure (EmpSpace d))))) →
          ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), ∀ A : Set (UnitAddTorus (Fin d)), MeasurableSet A →
            μ.toMeasure A ≤ ENNReal.ofReal Cstar * volume A

variable {d : ℕ}

/-- The density bound excludes the bad cube events once `K > max C_* 0`: if `μ ≤ C_* · vol`
then `μ(Q̄) ≤ C_* r^d < K r^u` for a closed cube of side `r = 2^{-j} ≤ 1`, `u ≤ d`. -/
theorem not_le_of_density_bound {C K u : ℝ} (hK : max C 0 < K) (hu : u ≤ d) (j : ℕ)
    (κ : Fin d → ℤ) (μ : EmpSpace d)
    (hμ : ∀ A : Set (UnitAddTorus (Fin d)), MeasurableSet A →
      μ.toMeasure A ≤ ENNReal.ofReal C * volume A) :
    ¬ ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u) ≤ μ.toMeasure (closedCell d j κ) := by
  intro hle
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hru : r ^ d ≤ r ^ u := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hu
  have hμc := hμ _ (isClosed_closedCell j κ).measurableSet
  have h1 : μ.toMeasure (closedCell d j κ) ≤ ENNReal.ofReal (max C 0 * r ^ u) := by
    calc μ.toMeasure (closedCell d j κ) ≤ ENNReal.ofReal C * volume (closedCell d j κ) := hμc
      _ ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal (r ^ d) := by
          gcongr
          · exact le_max_left _ _
          · exact volume_closedCell_le j κ
      _ = ENNReal.ofReal (max C 0 * r ^ d) := (ENNReal.ofReal_mul (le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (max C 0 * r ^ u) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hru (le_max_right _ _))
  have h2 : ENNReal.ofReal (max C 0 * r ^ u) < ENNReal.ofReal (K * r ^ u) := by
    have hru0 : 0 < r ^ u := Real.rpow_pos_of_pos hr0 u
    rw [ENNReal.ofReal_lt_ofReal_iff (by nlinarith [le_max_right C 0])]
    exact mul_lt_mul_of_pos_right hK hru0
  exact absurd (hle.trans h1) (not_le.2 h2)

/-- A retained macroscopic violation at a cell lies in the finite union of bad cube events. -/
theorem emp_mem_bad {n : ℕ} (hn : n ≠ 0) {s K : ℝ} {M : ℕ} {u r₀ : ℝ} {J : ℕ}
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤ r₀) {X : Configuration d n}
    (hX : X ∈ macroViol d s K M u n r₀) :
    emp X ∈ ⋃ j ∈ Finset.range J, ⋃ κ ∈ cellBox d j,
      {μ : EmpSpace d | ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u) ≤
        μ.toMeasure (closedCell d j κ)} := by
  obtain ⟨j, -, hjr, κ, hviol⟩ := hX
  have hjJ : j < J := by
    by_contra hjJ
    have : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ J)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (not_lt.1 hjJ))
    linarith
  have hpos : 0 < cellCount (torusIdx d) j X κ := (Nat.zero_le _).trans_lt hviol
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hiκ : torusIdx d j (X i) = κ := by
    by_contra h
    exact hi (if_neg h)
  simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_range, exists_prop]
  refine ⟨j, hjJ, κ, hiκ ▸ torusIdx_mem_cellBox j (X i), ?_⟩
  rw [emp_toMeasure hn X]
  exact (lt_empMeasure_closedCell hn K M u j X κ hviol).le

/-- **`thm:scoreextension#macro-levels` from `eq:macrobnd`** (CONDITIONAL HELPER; L1553–L1560):
the premise `MacroBndStmt` is the unproved source claim `eq:macrobnd`. -/
theorem macroLevels_of_macroBnd (hbnd : MacroBndStmt) : MacroLevelsStmt := by
  intro d hd s a B L κ α hs hsd ha hL
  obtain ⟨C, hC⟩ := hbnd d hd s a B L κ α hs hsd ha hL
  refine ⟨max C 0 + 1, 0, fun K hK M _ N β b b₁ b₂ b₃ c₀ f hbad => ?_⟩
  have hbad' := hbad
  obtain ⟨-, hN2, hβ, href, hcore, -, -, hnorm, -⟩ := hbad'
  have hu : (d + s) / 2 ≤ (d : ℝ) := by linarith
  have hKC : max C 0 < K := by linarith
  have hP : ∀ k, IsProbabilityMeasure (smoothLaw d s a (N k) (β k) (b k)) := fun k =>
    smoothLaw_isProbability hd hs hsd ha (hβ k).1 (href k).1
  have hint : ∀ k, Integrable (fun X => f k X ^ 2) (smoothLaw d s a (N k) (β k) (b k)) :=
    fun k => integrable_sq_of_smoothCore (hcore k) _
  have hQ : ∀ k, IsProbabilityMeasure (sqLaw (f k) (smoothLaw d s a (N k) (β k) (b k))) :=
    fun k => isProbabilityMeasure_sqLaw _ _ (hint k) (hnorm k)
  let Λ : ℕ → ProbabilityMeasure (EmpSpace d) := fun k =>
    @empLaw d (N k) (f k) (smoothLaw d s a (N k) (β k) (b k)) (hQ k)
  obtain ⟨Q, φ, hφ, hlim⟩ := exists_subseq_tendsto Λ
  refine ⟨φ, hφ, fun r₀ hr₀ => ?_⟩
  -- the limiting density bound (`eq:macrobnd`)
  have hconv : ∀ F : EmpSpace d →ᵇ ℝ,
      Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * F (emp X)
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
        atTop (𝓝 (∫ μ, F μ ∂(Q : Measure (EmpSpace d)))) := by
    intro F
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) F
    refine this.congr fun k => ?_
    exact @integral_empLaw d (N (φ k)) (f (φ k)) (Mollify.smoothCore_bounded (hcore (φ k))).1
      _ (hQ (φ k)) F
  have hae := hC N β b b₁ b₂ b₃ c₀ f hbad φ hφ Q hconv
  -- finitely many levels above `r₀`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ((2 : ℝ) ^ J)⁻¹ ≤ r₀ := by
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hr₀ (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨J, by rw [← inv_pow]; exact hJ.le⟩
  set u : ℝ := (d + s) / 2 with hu_def
  set Bad : Set (EmpSpace d) := ⋃ j ∈ Finset.range J, ⋃ κ ∈ cellBox d j,
      {μ : EmpSpace d | ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u) ≤
        μ.toMeasure (closedCell d j κ)} with hBad
  have hBadClosed : IsClosed Bad :=
    isClosed_biUnion_finset fun j _ => isClosed_biUnion_finset fun κ _ =>
      isClosed_setOf_le_measure (isClosed_closedCell j κ) _
  have hBadNull : (Q : Measure (EmpSpace d)) Bad = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 hae)
    simp only [Bad, mem_iUnion, mem_ofPred_eq, exists_prop] at hμ
    obtain ⟨j, -, κ, -, hle⟩ := hμ
    exact fun hden => not_le_of_density_bound hKC hu j κ μ hden hle
  -- portmanteau for the closed set `Bad`
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hBadClosed
  rw [hBadNull] at hls
  have hto : Tendsto (fun k => ((Λ (φ k) : ProbabilityMeasure (EmpSpace d)) :
      Measure (EmpSpace d)) Bad) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun c hc => absurd hc ENNReal.not_lt_zero, fun c hc => ?_⟩
    exact eventually_lt_of_limsup_lt (hls.trans_lt hc)
  have hto' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hto
  rw [ENNReal.toReal_zero] at hto'
  refine squeeze_zero (fun k => integral_nonneg fun X => sq_nonneg _) (fun k => ?_) hto'
  · -- the bound at index `k`
    have hn : N (φ k) ≠ 0 := by have := hN2 (φ k); omega
    have hmeas : MeasurableSet (emp ⁻¹' Bad : Set (Configuration d (N (φ k)))) :=
      measurable_emp hBadClosed.measurableSet
    have hsub : macroViol d s K M u (N (φ k)) r₀ ⊆ emp ⁻¹' Bad := fun X hX =>
      emp_mem_bad hn hJ hX
    calc ∫ X in macroViol d s K M u (N (φ k)) r₀, f (φ k) X ^ 2
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))
        ≤ ∫ X in emp ⁻¹' Bad, f (φ k) X ^ 2
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) :=
          setIntegral_mono_set (hint (φ k)).integrableOn
            (Eventually.of_forall fun X => sq_nonneg _) (Eventually.of_forall hsub)
      _ = (sqLaw (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))
            (emp ⁻¹' Bad)).toReal := setIntegral_sq_eq_sqLaw _ _ (hint (φ k)) hmeas
      _ = (((Λ (φ k) : ProbabilityMeasure (EmpSpace d)) : Measure (EmpSpace d)) Bad).toReal := by
          rw [@empLaw_apply d (N (φ k)) (f (φ k)) _ (hQ (φ k)) _ hBadClosed.measurableSet]

end RieszPoincare.Providers.SmoothCase.Macro
