import RieszPoincare.Providers.WSLarge.ReplGap
import RieszPoincare.Providers.EuclidBulkCore.JComparison

/-!
# L2: the J-comparison on all of `ℝ^d` (E-39)

Source L2505–L2509 (with `Ω = ℝ^d`, `σ = q dx`, L3683–L3710): "For `p = P(𝒜_N)`, drop the
old–new interaction and insertion restrictions from `pJ(f)`, retaining admissibility of the
deleted exterior `Y`. The old endpoint has law `ν_Y`, and the resulting weight at the new endpoint
is `e^{-U_Y(z)} dσ(z) = Z_Y dν_Y(z)`. Thus `pJ(f) ≤ ∑_i E_{P_{-i}}[1{Y admissible} Z_Y Var_{ν_Y} f]`."

`wsJComparison : WSJComparisonStmt`.  The comparison is first proved for an abstract probability
`σ` and any law `P = κ gasW σ^{⊗N}` (`jComparison_gen`), then applied with `σ = bpRef b`
(Gibbs form `wsPiLaw_eq_withDensity`) and transported to configurations by `ofCfg`.


`tagZs_mul_tagVars_eq`, `measurable_psiS`, `measurable_phiS`, `fiber_bound_gen` and
`jComparison_gen` are adapted from `RieszPoincare/Providers/EuclidBulkCore/JComparison.lean`
(sha256 `6e4c09671180ab339613a230f471c4d37a558e40d867725ddabd06fbc90aa29d`), declarations
`tagZ_update`, `tagVar_update`, `tagZ_mul_tagVar_eq`, `measurable_psiI`, `measurable_phiI`,
`fiber_bound`, `jComparison`.  Substitutions: `bulkSigma d N q ↦` an abstract probability `σ`;
`tagZ d N s b β q ↦ tagZs σ s b β`, `tagVar ↦ tagVars σ`, `phiI ↦ phiS σ`, `psiI ↦ psiS σ`;
`cubeLaw ↦` an abstract `Pπ` with `Pπ = κ • (σ^{⊗N}).withDensity gasW` (instead of
`cubeLaw_eq_smul`); `starLaw ↦ cond Pπ (admPi …)`; the `BulkSetting` / `𝒬` hypotheses are
dropped (only `0 ≤ b`, `0 ≤ β` and the Gibbs form are used).  The generic lemmas of that file
(`double_incr_eq`, `weight_mul_variance`, `lintegral_gas_disint`, `insRate_le`, `tagW_eq`,
`extAdm_update`, `extAdm_of_adm`, `tagPot_update`, `measurable_tagPot`, `measurableSet_extAdm`,
`ofReal_integral_le_lintegral`) are imported, not copied.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RieszPoincare.Providers.WSLarge

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.TagEuclid
open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.WholeSpaceBulk
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg admPi extAdm insRate tagPot euG
  measurable_tagPot measurableSet_extAdm tagPot_update extAdm_update extAdm_of_adm insRate_le
  tagW_eq ofReal_integral_le_lintegral lintegral_gas_disint double_incr_eq weight_mul_variance
  integrable_of_abs_le measurableSet_admPi measurable_gasW' real_mul_integral_cond
  measurable_ofCfg)
open RieszPoincare.Providers.WholeMain (wholeU)

variable {d N : ℕ}

/-! ### One-label objects for an abstract one-body law `σ` -/

/-- `Z_Y = ∫ e^{-U_Y} dσ`. -/
noncomputable def tagZs (σ : Measure (OneParticle d)) (s b β : ℝ) (i : Fin N)
    (X : Fin N → OneParticle d) : ℝ :=
  ∫ z, Real.exp (-tagPot s b β i X z) ∂σ

/-- `Var_{ν_Y} f(Y, ·)`, `ν_Y = Z_Y^{-1} e^{-U_Y} σ`. -/
noncomputable def tagVars (σ : Measure (OneParticle d)) (s b β : ℝ)
    (f : (Fin N → OneParticle d) → ℝ) (i : Fin N) (X : Fin N → OneParticle d) : ℝ :=
  Var[fun z => f (Function.update X i z); σ.withDensity fun z =>
    ENNReal.ofReal (Real.exp (-tagPot s b β i X z) / tagZs σ s b β i X)]

/-- The integrand `Φ_i` (old–new increments weighted by `e^{-U_Y}`, exterior admissible). -/
noncomputable def phiS (σ : Measure (OneParticle d)) (s b β K u : ℝ) (M : ℕ)
    (f : (Fin N → OneParticle d) → ℝ) (i : Fin N) (X : Fin N → OneParticle d) : ℝ≥0∞ :=
  {X | extAdm s K u M i X}.indicator (fun X => ∫⁻ z, ENNReal.ofReal
    (Real.exp (-tagPot s b β i X z) * (f (Function.update X i z) - f X) ^ 2) ∂σ) X

/-- The integrand `Ψ_i = 1{Y adm} Z_Y Var_{ν_Y} f`. -/
noncomputable def psiS (σ : Measure (OneParticle d)) (s b β K u : ℝ) (M : ℕ)
    (f : (Fin N → OneParticle d) → ℝ) (i : Fin N) (X : Fin N → OneParticle d) : ℝ≥0∞ :=
  ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
    (fun X => tagZs σ s b β i X * tagVars σ s b β f i X) X)

section Generic

variable (σ : Measure (OneParticle d))

lemma tagZs_update (s b β : ℝ) (i : Fin N) (X : Fin N → OneParticle d) (y : OneParticle d) :
    tagZs σ s b β i (Function.update X i y) = tagZs σ s b β i X := by
  unfold tagZs; simp_rw [tagPot_update]

lemma tagVars_update (s b β : ℝ) (f : (Fin N → OneParticle d) → ℝ) (i : Fin N)
    (X : Fin N → OneParticle d) (y : OneParticle d) :
    tagVars σ s b β f i (Function.update X i y) = tagVars σ s b β f i X := by
  unfold tagVars; simp_rw [tagPot_update, tagZs_update, Function.update_idem]

variable [IsProbabilityMeasure σ]

lemma tagZs_mul_tagVars_eq {s b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {f : (Fin N → OneParticle d) → ℝ} (hfm : Measurable f) {c : ℝ} (hc : ∀ X, |f X| ≤ c)
    (i : Fin N) (X : Fin N → OneParticle d) :
    tagZs σ s b β i X * tagVars σ s b β f i X =
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ^ 2 ∂σ -
        (∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ∂σ) ^ 2 /
          tagZs σ s b β i X := by
  have hU : ∀ z, 0 ≤ tagPot s b β i X z := fun z =>
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ =>
      mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _))
  exact weight_mul_variance σ
    ((measurable_tagPot s b β i).comp (f := fun z => (X, z)) (by fun_prop)).neg.exp
    (hfm.comp (measurable_update' (a := i) |>.comp (f := fun z => (X, z)) (by fun_prop)))
    (fun z => Real.exp_pos _) (fun z => Real.exp_le_one_iff.2 (by linarith [hU z]))
    (fun z => hc _)

lemma measurable_psiS {s b β K u : ℝ} {M : ℕ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {f : (Fin N → OneParticle d) → ℝ} (hfm : Measurable f) {c : ℝ} (hc : ∀ X, |f X| ≤ c)
    (i : Fin N) : Measurable (psiS σ s b β K u M f i) := by
  have hw : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Real.exp (-tagPot s b β i p.1 p.2) := (measurable_tagPot s b β i).neg.exp
  have hg : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      f (Function.update p.1 i p.2) := hfm.comp measurable_update'
  have h2 : Measurable fun X : Fin N → OneParticle d =>
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ^ 2 ∂σ :=
    (StronglyMeasurable.integral_prod_right' (f := fun p => Real.exp (-tagPot s b β i p.1 p.2) *
      f (Function.update p.1 i p.2) ^ 2) (hw.mul (hg.pow_const 2)).stronglyMeasurable).measurable
  have h1 : Measurable fun X : Fin N → OneParticle d =>
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ∂σ :=
    (StronglyMeasurable.integral_prod_right' (f := fun p => Real.exp (-tagPot s b β i p.1 p.2) *
      f (Function.update p.1 i p.2)) (hw.mul hg).stronglyMeasurable).measurable
  have h0 : Measurable fun X : Fin N → OneParticle d => tagZs σ s b β i X :=
    (StronglyMeasurable.integral_prod_right' (f := fun p => Real.exp (-tagPot s b β i p.1 p.2))
      hw.stronglyMeasurable).measurable
  have hform : (fun X => tagZs σ s b β i X * tagVars σ s b β f i X) = fun X =>
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ^ 2 ∂σ -
        (∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ∂σ) ^ 2 /
          tagZs σ s b β i X := by
    funext X; exact tagZs_mul_tagVars_eq σ hb hβ hfm hc i X
  unfold psiS
  rw [hform]
  exact ENNReal.measurable_ofReal.comp
    ((h2.sub ((h1.pow_const 2).div h0)).indicator (measurableSet_extAdm s K u M i))

lemma measurable_phiS {s b β K u : ℝ} {M : ℕ} {f : (Fin N → OneParticle d) → ℝ}
    (hfm : Measurable f) (i : Fin N) : Measurable (phiS σ s b β K u M f i) := by
  have hw : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Real.exp (-tagPot s b β i p.1 p.2) := (measurable_tagPot s b β i).neg.exp
  have hg : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      f (Function.update p.1 i p.2) := hfm.comp measurable_update'
  unfold phiS
  refine Measurable.indicator ?_ (measurableSet_extAdm s K u M i)
  exact Measurable.lintegral_prod_right' (f := fun p => ENNReal.ofReal
    (Real.exp (-tagPot s b β i p.1 p.2) * (f (Function.update p.1 i p.2) - f p.1) ^ 2))
    (ENNReal.measurable_ofReal.comp (hw.mul ((hg.sub (hfm.comp measurable_fst)).pow_const 2)))

/-- The fibre computation: for a fixed exterior `Y`,
`∫ e^{-U_Y(x)} Φ_i(Y, x) dσ(x) ≤ 2 ∫ e^{-U_Y(x)} Ψ_i(Y, x) dσ(x)`. -/
lemma fiber_bound_gen {n : ℕ} {s b β K u : ℝ} {M : ℕ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {f : (Fin (n + 1) → OneParticle d) → ℝ} (hfm : Measurable f) {c : ℝ}
    (hc : ∀ X, |f X| ≤ c) (i : Fin (n + 1)) (Y : Fin n → OneParticle d) :
    ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
        phiS σ s b β K u M f i (ins i x Y) ∂σ ≤
      2 * ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
        psiS σ s b β K u M f i (ins i x Y) ∂σ := by
  set X₀ := ins i (0 : OneParticle d) Y with hX₀
  have hins : ∀ x, ins i x Y = Function.update X₀ i x := fun x => (update_ins i 0 x Y).symm
  set w : OneParticle d → ℝ := fun z => Real.exp (-tagPot s b β i X₀ z) with hwdef
  set g : OneParticle d → ℝ := fun z => f (Function.update X₀ i z) with hgdef
  have hU : ∀ z, 0 ≤ tagPot s b β i X₀ z := fun z =>
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ =>
      mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _))
  have hwm : Measurable w :=
    ((measurable_tagPot s b β i).comp (f := fun z => (X₀, z)) (by fun_prop)).neg.exp
  have hgm : Measurable g :=
    hfm.comp (measurable_update' (a := i) |>.comp (f := fun z => (X₀, z)) (by fun_prop))
  have hw0 : ∀ z, 0 < w z := fun z => Real.exp_pos _
  have hw1 : ∀ z, w z ≤ 1 := fun z => Real.exp_le_one_iff.2 (by linarith [hU z])
  have hgc : ∀ z, |g z| ≤ c := fun z => hc _
  have htag : ∀ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y = ENNReal.ofReal (w x) :=
    fun x => tagW_eq s b β i Y 0 x
  have hphi : ∀ x, phiS σ s b β K u M f i (ins i x Y) =
      {X | extAdm s K u M i X}.indicator (fun _ =>
        ∫⁻ z, ENNReal.ofReal (w z * (g z - g x) ^ 2) ∂σ) X₀ := by
    intro x
    unfold phiS
    rw [hins x]
    by_cases hX : extAdm s K u M i X₀
    · rw [Set.indicator_of_mem ((extAdm_update s K u M i X₀ x).2 hX),
        Set.indicator_of_mem (show X₀ ∈ {X | extAdm s K u M i X} from hX)]
      refine lintegral_congr fun z => ?_
      simp only [hwdef, hgdef, tagPot_update, Function.update_idem]
    · rw [Set.indicator_of_notMem (show Function.update X₀ i x ∉ {X | extAdm s K u M i X} from
        fun h => hX ((extAdm_update s K u M i X₀ x).1 h)),
        Set.indicator_of_notMem (show X₀ ∉ {X | extAdm s K u M i X} from hX)]
  have hpsi : ∀ x, psiS σ s b β K u M f i (ins i x Y) = psiS σ s b β K u M f i X₀ := by
    intro x
    unfold psiS
    rw [hins x]
    by_cases hX : extAdm s K u M i X₀
    · rw [Set.indicator_of_mem ((extAdm_update s K u M i X₀ x).2 hX),
        Set.indicator_of_mem (show X₀ ∈ {X | extAdm s K u M i X} from hX), tagZs_update,
        tagVars_update]
    · rw [Set.indicator_of_notMem (show Function.update X₀ i x ∉ {X | extAdm s K u M i X} from
        fun h => hX ((extAdm_update s K u M i X₀ x).1 h)),
        Set.indicator_of_notMem (show X₀ ∉ {X | extAdm s K u M i X} from hX)]
  simp_rw [htag, hphi, hpsi]
  by_cases hX : extAdm s K u M i X₀
  · have hXm : X₀ ∈ {X | extAdm s K u M i X} := hX
    simp only [Set.indicator_of_mem hXm]
    rw [double_incr_eq σ hwm hgm hw0 hw1 hgc]
    have hZ : ∫ x, w x ∂σ = tagZs σ s b β i X₀ := rfl
    have hV : Var[g; σ.withDensity fun z => ENNReal.ofReal (w z / ∫ x, w x ∂σ)] =
        tagVars σ s b β f i X₀ := rfl
    rw [hV, hZ]
    unfold psiS
    rw [Set.indicator_of_mem hXm, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hZ0 : 0 ≤ tagZs σ s b β i X₀ := integral_nonneg fun z => (Real.exp_pos _).le
    have hV0 : 0 ≤ tagVars σ s b β f i X₀ := variance_nonneg _ _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_abs_le σ hwm (C := 1) fun x => by
        rw [abs_of_pos (hw0 x)]; exact hw1 x) (Filter.Eventually.of_forall fun x => (hw0 x).le),
      hZ, ← ENNReal.ofReal_mul hZ0, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
  · have hXm : X₀ ∉ {X | extAdm s K u M i X} := hX
    simp only [Set.indicator_of_notMem hXm, mul_zero, lintegral_zero]
    exact bot_le

/-- **J-comparison for an abstract one-body law** (L2505–L2509): if `Pπ = κ gasW σ^{⊗N}`, then
`Pπ(𝒜) J(f) ≤ ∑_i E_{Pπ}[1{Y adm} Z_Y Var_{ν_Y} f]`, `J` taken under `Pπ(· | 𝒜)` and `σ`. -/
theorem jComparison_gen {s b β K u : ℝ} {M : ℕ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hN : 1 ≤ N)
    (Pπ : Measure (Fin N → OneParticle d)) [IsFiniteMeasure Pπ] (κ : ℝ≥0∞)
    (hκ : Pπ = κ • (Measure.pi fun _ : Fin N => σ).withDensity (gasW (rieszG s b) (β / N)))
    (f : (Fin N → OneParticle d) → ℝ) (hfm : Measurable f) {c : ℝ} (hc : ∀ X, |f X| ≤ c) :
    ENNReal.ofReal (Pπ.real (admPi d N s K u M) *
        ∑ i : Fin N, (1 / 2 : ℝ) * ∫ X, ∫ z, insRate s b β K u M X z *
          (f (Function.update X i z) - f X) ^ 2 ∂σ ∂cond Pπ (admPi d N s K u M)) ≤
      ∑ i : Fin N, ∫⁻ X, psiS σ s b β K u M f i X ∂Pπ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set h : Fin (n + 1) → (Fin (n + 1) → OneParticle d) → ℝ := fun i X =>
    ∫ z, insRate s b β K u M X z * (f (Function.update X i z) - f X) ^ 2 ∂σ with hhdef
  have hrate0 : ∀ (X : Fin (n + 1) → OneParticle d) (z : OneParticle d),
      0 ≤ insRate s b β K u M X z := fun X z => by
    unfold insRate; split_ifs <;> positivity
  have hh0 : ∀ i X, 0 ≤ h i X := fun i X =>
    integral_nonneg fun z => mul_nonneg (hrate0 X z) (sq_nonneg _)
  have hA := measurableSet_admPi (d := d) (N := n + 1) s K u M
  have hstep : ∀ i : Fin (n + 1), Pπ.real (admPi d (n + 1) s K u M) *
      ((1 / 2 : ℝ) * ∫ X, h i X ∂cond Pπ (admPi d (n + 1) s K u M)) =
      (1 / 2 : ℝ) * ∫ X, (admPi d (n + 1) s K u M).indicator (h i) X ∂Pπ := by
    intro i
    rw [mul_left_comm, real_mul_integral_cond, integral_indicator hA]
  rw [Finset.mul_sum]
  refine (congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => hstep i)).trans_le ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (by norm_num) (integral_nonneg fun X => Set.indicator_nonneg (fun X _ => hh0 i X) X)]
  refine Finset.sum_le_sum fun i _ => ?_
  -- step a: real integral to `Φ_i`
  have ha : ENNReal.ofReal ((1 / 2 : ℝ) * ∫ X, (admPi d (n + 1) s K u M).indicator (h i) X ∂Pπ) ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ X, phiS σ s b β K u M f i X ∂Pπ := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_right ((ofReal_integral_le_lintegral Pπ fun X =>
      Set.indicator_nonneg (fun X _ => hh0 i X) X).trans (lintegral_mono fun X => ?_)) _
    by_cases hX : X ∈ admPi d (n + 1) s K u M
    · rw [Set.indicator_of_mem hX]
      unfold phiS
      rw [Set.indicator_of_mem (show X ∈ {X | extAdm s K u M i X} from
        extAdm_of_adm s K u M i hX)]
      refine (ofReal_integral_le_lintegral σ fun z =>
        mul_nonneg (hrate0 X z) (sq_nonneg _)).trans (lintegral_mono fun z => ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (insRate_le s b β K u M hb hβ i X z) (sq_nonneg _))
    · rw [Set.indicator_of_notMem hX, ENNReal.ofReal_zero]; exact bot_le
  refine ha.trans ?_
  -- step b: the Gibbs form
  have hW := measurable_gasW' (d := d) (N := n + 1) s b (β / ((n + 1 : ℕ) : ℝ))
  have hΦ := measurable_phiS σ (s := s) (b := b) (β := β) (K := K) (u := u) (M := M) hfm i
  have hΨ := measurable_psiS σ (s := s) (b := b) (β := β) (K := K) (u := u) (M := M)
    hb hβ hfm hc i
  rw [hκ, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hW hΦ, lintegral_withDensity_eq_lintegral_mul _ hW hΨ,
    smul_eq_mul, smul_eq_mul]
  -- step c: disintegrate label `i`
  have hdis : ∀ H : (Fin (n + 1) → OneParticle d) → ℝ≥0∞, Measurable H →
      ∫⁻ X, ((gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) :
        (Fin (n + 1) → OneParticle d) → ℝ≥0∞) * H) X ∂(Measure.pi fun _ => σ) =
      ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y * H (ins i x Y) ∂σ
        ∂(Measure.pi fun _ : Fin n => σ) := by
    intro H hH
    rw [← lintegral_gas_disint σ s b _ i H hH]
    exact lintegral_congr fun X => mul_comm _ _
  rw [hdis _ hΦ, hdis _ hΨ]
  have hc2 : ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          phiS σ s b β K u M f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ) ≤
      2 * ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          psiS σ s b β K u M f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun Y => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (fiber_bound_gen σ hb hβ hfm hc i Y) _
  calc ENNReal.ofReal (1 / 2) * (κ * ∫⁻ Y, _ ∂(Measure.pi fun _ : Fin n => σ))
      ≤ ENNReal.ofReal (1 / 2) * (κ * (2 * ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          psiS σ s b β K u M f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ))) :=
        mul_le_mul_right (mul_le_mul_right hc2 _) _
    _ = κ * ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          psiS σ s b β K u M f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ) := by
        have h2 : ENNReal.ofReal (1 / 2) * 2 = 1 := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        calc _ = (ENNReal.ofReal (1 / 2) * 2) * (κ * ∫⁻ Y, gasW (rieszG s b)
              (β / ((n + 1 : ℕ) : ℝ)) Y * ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
                psiS σ s b β K u M f i (ins i x Y) ∂σ
                ∂(Measure.pi fun _ : Fin n => σ)) := by ring
          _ = _ := by rw [h2, one_mul]

end Generic

/-! ### L2 -/

/-- **L2 `WSJComparisonStmt`** (L2505–L2509 on `ℝ^d`). -/
theorem wsJComparison : WSJComparisonStmt := by
  intro d s bds hP B L C₁ κ α K _hK M N hN β hβ _hβB b hb F hFm hFb
  obtain ⟨hd, hs2, -, hbds⟩ := hP
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  obtain ⟨-, ⟨-, -, hint, -⟩, -⟩ := hb
  obtain ⟨c, hc⟩ := hFb
  have hσ := bpRef_isProb hint
  obtain ⟨κ', -, hκ'⟩ := wsPiLaw_eq_withDensity (N := N) (by omega) hs hbds hβ hint
  have hPprob : IsProbabilityMeasure (bpLaw d N s bds β b) :=
    bpLaw_isProbability (by omega) hs (mul_nonneg (mul_nonneg hs.le hbds.le) hβ) hint
  have hPπ : IsProbabilityMeasure (wsPiLaw d N s bds β b) :=
    Measure.isProbabilityMeasure_map measurable_ofCfg.aemeasurable
  set f : (Fin N → OneParticle d) → ℝ := F ∘ cfgOf with hfdef
  have hfm : Measurable f := hFm.comp EuclidBulkCore.continuous_cfgOf.measurable
  have hfc : ∀ X, |f X| ≤ c := fun X => hc _
  have hgen := jComparison_gen (bpRef b) (s := s) (b := bds) (β := β) (K := K) (u := wholeU d s)
    (M := M) hbds.le hβ (by omega) (wsPiLaw d N s bds β b) κ' hκ' f hfm hfc
  refine le_trans (le_of_eq ?_) (hgen.trans (le_of_eq ?_))
  · rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [wsPiLaw, lintegral_map (measurable_psiS (bpRef b) hbds.le hβ hfm hfc i) measurable_ofCfg]
    rfl

end RieszPoincare.Providers.WSLarge
