import RieszPoincare.Providers.FixedNTens.Main

/-!
# Assembly: `FixedNTensorizationStmt` (lane E-38)

* `sq_le_four_mul_good` — `|h(X) − h(X')|² ≤ 4 (a(X) + a(X'))` from the measure lower bound;
* `fixedNTens_core` — `Var_P f ≤ 8 n e^{K} ∑_i E_P[Var(f | X_{-i})]` under explicit
  ball/threshold hypotheses (a conditional helper with a distinct name);
* `fixedNTensorization` — the frozen `FixedNTensorizationStmt`, exact type.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.FixedNTens

open RieszPoincare.Providers.TagEuclid RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.WholeSpaceBulk

variable {d : ℕ}

/-- Pairwise comparison through a common good configuration: `σ^n(G(X) ∩ G(X')) ≥ 1/2`
gives `|h(X) − h(X')|² ≤ 4 (a(X) + a(X'))`, `a(X) = ∫ 1_{G(X)}(Z) |h(X) − h(Z)|² dσ^n(Z)`. -/
theorem sq_le_four_mul_good (σ : Measure (OneParticle d)) [IsProbabilityMeasure σ] {m : ℕ}
    {r ε : ℝ} (hε0 : 0 ≤ ε) (hball : ∀ p, σ (Metric.ball p r) ≤ ENNReal.ofReal ε)
    (hε : 3 * ((m : ℝ) + 1) ^ 2 * ε ≤ 1 / 2) (h : (Fin (m + 1) → OneParticle d) → ℝ)
    (hh : Measurable h) (Y Y' : Fin (m + 1) → OneParticle d) :
    ENNReal.ofReal ((h Y - h Y') ^ 2) ≤
      4 * (∫⁻ Z, (goodSet r Y).indicator 1 Z * ENNReal.ofReal ((h Y - h Z) ^ 2)
          ∂(Measure.pi fun _ => σ) +
        ∫⁻ Z, (goodSet r Y').indicator 1 Z * ENNReal.ofReal ((h Y' - h Z) ^ 2)
          ∂(Measure.pi fun _ => σ)) := by
  set π := Measure.pi fun _ : Fin (m + 1) => σ
  set S := goodSet r Y ∩ goodSet r Y' with hSdef
  have hS : MeasurableSet S := (measurableSet_goodSet r Y).inter (measurableSet_goodSet r Y')
  have hSm : 2⁻¹ ≤ π S := measure_goodSet_inter_ge σ hε0 hball hε Y Y'
  set D := ENNReal.ofReal ((h Y - h Y') ^ 2)
  set aY := ∫⁻ Z, (goodSet r Y).indicator 1 Z * ENNReal.ofReal ((h Y - h Z) ^ 2) ∂π
  set aY' := ∫⁻ Z, (goodSet r Y').indicator 1 Z * ENNReal.ofReal ((h Y' - h Z) ^ 2) ∂π
  have hm1 : Measurable fun Z => 2 * ((goodSet r Y).indicator (1 : (Fin (m + 1) → OneParticle d) → ℝ≥0∞) Z *
      ENNReal.ofReal ((h Y - h Z) ^ 2)) :=
    measurable_const.mul ((measurable_one.indicator (measurableSet_goodSet r Y)).mul
      ((measurable_const.sub hh).pow_const 2).ennreal_ofReal)
  have h1 : D * π S ≤ 2 * (aY + aY') := by
    calc D * π S = ∫⁻ Z, S.indicator (fun _ => D) Z ∂π := (lintegral_indicator_const hS D).symm
      _ ≤ ∫⁻ Z, (2 * ((goodSet r Y).indicator 1 Z * ENNReal.ofReal ((h Y - h Z) ^ 2)) +
            2 * ((goodSet r Y').indicator 1 Z * ENNReal.ofReal ((h Y' - h Z) ^ 2))) ∂π := by
          refine lintegral_mono fun Z => ?_
          by_cases hZ : Z ∈ S
          · rw [Set.indicator_of_mem hZ, Set.indicator_of_mem hZ.1, Set.indicator_of_mem hZ.2]
            simp only [Pi.one_apply, one_mul]
            have hreal : (h Y - h Y') ^ 2 ≤ 2 * (h Y - h Z) ^ 2 + 2 * (h Y' - h Z) ^ 2 := by
              nlinarith [sq_nonneg (h Y + h Y' - 2 * h Z)]
            calc D ≤ ENNReal.ofReal (2 * (h Y - h Z) ^ 2 + 2 * (h Y' - h Z) ^ 2) :=
                  ENNReal.ofReal_le_ofReal hreal
              _ = _ := by
                  rw [ENNReal.ofReal_add (by positivity) (by positivity),
                    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                    ENNReal.ofReal_ofNat]
          · rw [Set.indicator_of_notMem hZ]; exact zero_le
      _ = 2 * aY + 2 * aY' := by
          rw [lintegral_add_left hm1, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
      _ = 2 * (aY + aY') := by ring
  have h2 : (1 : ℝ≥0∞) ≤ 2 * π S := by
    calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      _ ≤ 2 * π S := by gcongr
  calc D = D * 1 := (mul_one D).symm
    _ ≤ D * (2 * π S) := by gcongr
    _ = 2 * (D * π S) := by ring
    _ ≤ 2 * (2 * (aY + aY')) := by gcongr
    _ = 4 * (aY + aY') := by ring

/-- The `bpRef` mass of an `r`-ball is at most `q̂ r^d |B₁|` (density bound). -/
theorem bpRef_ball_le (hd : 1 ≤ d) {L : ℝ} (hL : 0 ≤ L) {b : OneParticle d → ℝ}
    (hLip : LipschitzWith L.toNNReal b) (hint : ∫ x, Real.exp (b x) = 1) {r : ℝ} (hr : 0 ≤ r)
    (p : OneParticle d) :
    bpRef b (Metric.ball p r) ≤ ENNReal.ofReal (densityBound d L *
      (r ^ d * (volume (Metric.ball (0 : OneParticle d) 1)).toReal)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hq0 : 0 ≤ densityBound d L := by
    unfold densityBound; exact div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  rw [bpRef_eq_withDensity hint, withDensity_apply _ measurableSet_ball]
  calc ∫⁻ x in Metric.ball p r, ENNReal.ofReal (Real.exp (b x))
      ≤ ∫⁻ _x in Metric.ball p r, ENNReal.ofReal (densityBound d L) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_le_densityBound hd hL hLip hint x)
    _ = ENNReal.ofReal (densityBound d L) * volume (Metric.ball p r) := setLIntegral_const _ _
    _ = _ := by
        rw [Measure.addHaar_ball volume p hr, finrank_euclideanSpace_fin,
          ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : OneParticle d))
            (r := 1)).ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq0,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- **Core inequality** (conditional helper, distinct name): under a ball bound with
`3 n² ε ≤ 1/2` and `θ((m+1)²+m) b r^{-s} ≤ K`,
`Var_P f ≤ 8 (m+1) e^{K} ∑_i E_P[Var(f | X_{-i})]` in `ℝ≥0∞`. -/
theorem fixedNTens_core (hd : 0 < d) {m : ℕ} {s bds β r ε K : ℝ} (hs : 0 < s) (hb : 0 < bds)
    (hβ : 0 ≤ β) (hr : 0 < r) (hε0 : 0 ≤ ε) {b : OneParticle d → ℝ}
    (hint : ∫ x, Real.exp (b x) = 1)
    (hball : ∀ p, bpRef b (Metric.ball p r) ≤ ENNReal.ofReal ε)
    (hε : 3 * ((m : ℝ) + 1) ^ 2 * ε ≤ 1 / 2)
    (hK : β / ((m + 1 : ℕ) : ℝ) * ((((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s))) ≤ K)
    {f : ParticleConfig d (m + 1) → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    ENNReal.ofReal (LawVariance (bpLaw d (m + 1) s bds β b) f) ≤
      ENNReal.ofReal (8 * ((m : ℝ) + 1) * Real.exp K) * wsCondVarSum d (m + 1) s bds β b f := by
  classical
  haveI : IsProbabilityMeasure (bpRef b) := bpRef_isProbability hd hint
  haveI hPp : IsProbabilityMeasure (bpLaw d (m + 1) s bds β b) :=
    (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := m + 1) hd hs
      (by positivity : 0 ≤ s * bds * β) b hint).1
  set σ := bpRef b with hσ
  set P := bpLaw d (m + 1) s bds β b with hP
  set π := Measure.pi fun _ : Fin (m + 1) => σ with hπ
  set θ := β / ((m + 1 : ℕ) : ℝ) with hθdef
  have hθ : 0 ≤ θ := div_nonneg hβ (Nat.cast_nonneg _)
  set cE := configEquiv d (m + 1)
  set c₀ := ENNReal.ofReal (GibbsPartition (N := m + 1) σ s (s * bds * β) 0)⁻¹ with hc₀
  have htr : ∀ F : ParticleConfig d (m + 1) → ℝ≥0∞,
      ∫⁻ X, F X ∂P = c₀ * ∫⁻ Y, gasW (rieszG s bds) θ Y * F (cE Y) ∂π :=
    fun F => lintegral_bpLaw hd hs hb hβ hint F
  set h : (Fin (m + 1) → OneParticle d) → ℝ := fun Y => f (cE Y) with hhdef
  have hfm : Measurable f := hf.measurable
  have hhm : Measurable h := hfm.comp cE.measurable
  set eK := ENNReal.ofReal (Real.exp K)
  -- the good-set functional and its steps
  set a : (Fin (m + 1) → OneParticle d) → ℝ≥0∞ := fun Y =>
    ∫⁻ Z, (goodSet r Y).indicator 1 Z * ENNReal.ofReal ((h Y - h Z) ^ 2) ∂π with ha
  set ak : Fin (m + 1) → (Fin (m + 1) → OneParticle d) → ℝ≥0∞ := fun k Y =>
    ∫⁻ Z, (goodSet r Y).indicator 1 Z *
      ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) Y Z) - h (pathPt k Y Z)) ^ 2) ∂π with hak
  have hakm : ∀ k, Measurable (ak k) := by
    intro k
    have hj : Measurable fun p : (Fin (m + 1) → OneParticle d) × (Fin (m + 1) → OneParticle d) =>
        (goodSet r p.1).indicator (1 : (Fin (m + 1) → OneParticle d) → ℝ≥0∞) p.2 *
          ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) p.1 p.2) - h (pathPt k p.1 p.2)) ^ 2) := by
      have he : (fun p : (Fin (m + 1) → OneParticle d) × (Fin (m + 1) → OneParticle d) =>
          (goodSet r p.1).indicator (1 : (Fin (m + 1) → OneParticle d) → ℝ≥0∞) p.2) = (goodPairs r).indicator 1 :=
        funext fun p => indicator_goodSet r p.1 p.2
      refine Measurable.mul ?_ ?_
      · rw [he]; exact measurable_one.indicator (measurableSet_goodPairs r)
      · exact (((hhm.comp (measurable_pathPt _)).sub (hhm.comp (measurable_pathPt _))).pow_const
          2).ennreal_ofReal
    exact hj.lintegral_prod_right'
  have hWm := measurable_gasW (rieszG (d := d) s bds) (measurable_rieszG s bds) θ (m + 1)
  -- (A) variance as a double integral
  obtain hvar := ofReal_variance_eq_half_lintegral P hfm hM
  -- (B) pairwise bound
  have hpt : ∀ X X' : ParticleConfig d (m + 1), ENNReal.ofReal ((f X - f X') ^ 2) ≤
      4 * (a (cE.symm X) + a (cE.symm X')) := by
    intro X X'
    have := sq_le_four_mul_good σ hε0 hball hε h hhm (cE.symm X) (cE.symm X')
    calc ENNReal.ofReal ((f X - f X') ^ 2)
        = ENNReal.ofReal ((h (cE.symm X) - h (cE.symm X')) ^ 2) := by
          simp only [hhdef, MeasurableEquiv.apply_symm_apply]
      _ ≤ _ := this
  -- (C) integrate the pairwise bound
  set I := ∫⁻ X, a (cE.symm X) ∂P with hIdef
  have hC : 2⁻¹ * ∫⁻ X, ∫⁻ X', ENNReal.ofReal ((f X - f X') ^ 2) ∂P ∂P ≤ 4 * I := by
    calc 2⁻¹ * ∫⁻ X, ∫⁻ X', ENNReal.ofReal ((f X - f X') ^ 2) ∂P ∂P
        ≤ 2⁻¹ * ∫⁻ X, ∫⁻ X', 4 * (a (cE.symm X) + a (cE.symm X')) ∂P ∂P := by
          gcongr with X X'; exact hpt X X'
      _ = 2⁻¹ * ∫⁻ X, 4 * (a (cE.symm X) + I) ∂P := by
          congr 1
          refine lintegral_congr fun X => ?_
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one]
      _ = 2⁻¹ * (4 * (I + I)) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
            lintegral_const, measure_univ, mul_one]
      _ = 4 * I := by
          rw [← two_mul, show (2 : ℝ≥0∞)⁻¹ * (4 * (2 * I)) = (2⁻¹ * 2) * (4 * I) by ring,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  -- (D) transfer
  have hD : I = c₀ * ∫⁻ Y, gasW (rieszG s bds) θ Y * a Y ∂π := by
    rw [hIdef, htr]; simp only [MeasurableEquiv.symm_apply_apply]
  -- (E) telescoping
  have hE : ∀ Y, a Y ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ∑ k, ak k Y := by
    intro Y
    have hmeas : ∀ k : Fin (m + 1), Measurable fun Z => (goodSet r Y).indicator (1 : (Fin (m + 1) → OneParticle d) → ℝ≥0∞) Z *
        ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) Y Z) - h (pathPt k Y Z)) ^ 2) := by
      intro k
      exact (measurable_one.indicator (measurableSet_goodSet r Y)).mul
        (((hhm.comp ((measurable_pathPt _).comp (measurable_const.prodMk measurable_id))).sub
          (hhm.comp ((measurable_pathPt _).comp (measurable_const.prodMk measurable_id)))).pow_const
          2).ennreal_ofReal
    calc a Y ≤ ∫⁻ Z, ((m + 1 : ℕ) : ℝ≥0∞) * ∑ k : Fin (m + 1), (goodSet r Y).indicator 1 Z *
          ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) Y Z) - h (pathPt k Y Z)) ^ 2) ∂π := by
          refine lintegral_mono fun Z => ?_
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((m + 1 : ℕ) : ℝ≥0∞)), mul_assoc]
          gcongr
          have hsq := sq_sub_le_path h Y Z
          calc ENNReal.ofReal ((h Y - h Z) ^ 2)
              ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * ∑ k : Fin (m + 1),
                  (h (pathPt ((k : ℕ) + 1) Y Z) - h (pathPt k Y Z)) ^ 2) :=
                ENNReal.ofReal_le_ofReal hsq
            _ = _ := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * ∑ k, ak k Y := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
            lintegral_finsetSum _ fun k _ => hmeas k]
  -- (F) sum over labels
  have hF : ∫⁻ Y, gasW (rieszG s bds) θ Y * a Y ∂π ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ∑ k, ∫⁻ Y, gasW (rieszG s bds) θ Y * ak k Y ∂π := by
    calc ∫⁻ Y, gasW (rieszG s bds) θ Y * a Y ∂π
        ≤ ∫⁻ Y, ((m + 1 : ℕ) : ℝ≥0∞) * ∑ k, gasW (rieszG s bds) θ Y * ak k Y ∂π := by
          refine lintegral_mono fun Y => ?_
          rw [← Finset.mul_sum, mul_left_comm]
          gcongr
          exact hE Y
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
            lintegral_finsetSum (f := fun k Y => gasW (rieszG s bds) θ Y * ak k Y) _
              fun k _ => hWm.mul (hakm k)]
  -- (G)+(H) per label
  have hGH : ∀ k : Fin (m + 1), c₀ * ∫⁻ Y, gasW (rieszG s bds) θ Y * ak k Y ∂π ≤
      eK * (2 * ∫⁻ X, ENNReal.ofReal (wsTagVar s bds β b f k X) ∂P) := by
    intro k
    have hG := step_left (σ := σ) (h := h) k hhm hs.le hb.le hθ hr
    have hH := step_right (s := s) (bds := bds) (β := β) k b f hfm hM hb.le hβ
    have hKle : ENNReal.ofReal (Real.exp (θ * ((((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s))))) ≤
        eK := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hK)
    rw [htr]
    calc c₀ * ∫⁻ Y, gasW (rieszG s bds) θ Y * ak k Y ∂π
        ≤ c₀ * (eK * (2 * ∫⁻ Y, gasW (rieszG s bds) θ Y *
            ENNReal.ofReal (wsTagVar s bds β b f k (cE Y)) ∂π)) := by
          gcongr
          exact hG.trans (mul_le_mul' hKle hH)
      _ = eK * (2 * (c₀ * ∫⁻ Y, gasW (rieszG s bds) θ Y *
            ENNReal.ofReal (wsTagVar s bds β b f k (cE Y)) ∂π)) := by ring
  -- conclusion
  have hcast : ENNReal.ofReal (8 * ((m : ℝ) + 1) * Real.exp K) =
      8 * ((m + 1 : ℕ) : ℝ≥0∞) * eK := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
  unfold LawVariance wsCondVarSum
  rw [hvar, hcast]
  calc 2⁻¹ * ∫⁻ X, ∫⁻ X', ENNReal.ofReal ((f X - f X') ^ 2) ∂P ∂P
      ≤ 4 * I := hC
    _ = 4 * (c₀ * ∫⁻ Y, gasW (rieszG s bds) θ Y * a Y ∂π) := by rw [hD]
    _ ≤ 4 * (c₀ * (((m + 1 : ℕ) : ℝ≥0∞) *
          ∑ k, ∫⁻ Y, gasW (rieszG s bds) θ Y * ak k Y ∂π)) := by gcongr
    _ = 4 * ((m + 1 : ℕ) : ℝ≥0∞) *
          ∑ k, c₀ * ∫⁻ Y, gasW (rieszG s bds) θ Y * ak k Y ∂π := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ 4 * ((m + 1 : ℕ) : ℝ≥0∞) *
          ∑ k, eK * (2 * ∫⁻ X, ENNReal.ofReal (wsTagVar s bds β b f k X) ∂P) := by
        exact mul_le_mul_right (Finset.sum_le_sum fun k _ => hGH k) _
    _ = 8 * ((m + 1 : ℕ) : ℝ≥0∞) * eK *
          ∑ i, ∫⁻ X, ENNReal.ofReal (wsTagVar s bds β b f i X) ∂P := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- **`thm:boundedprofile#heat-bath-minorization` + variance identities** (L3712–L3747):
-/
theorem fixedNTensorization : FixedNTensorizationStmt := by
  intro d s bds hP B L C₁ κ α n hn
  obtain ⟨hd, hs1, hs2, hb⟩ := hP
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  set V₁ := (volume (Metric.ball (0 : OneParticle d) 1)).toReal with hV₁
  set A := densityBound d L * V₁ with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ densityBound d L := by
      unfold densityBound; exact div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    exact mul_nonneg this ENNReal.toReal_nonneg
  set x := ((m : ℝ) + 1) ^ 2 * A with hx
  have hx0 : 0 ≤ x := by positivity
  set r := 1 / (1 + 6 * x) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]; linarith
  set K := B * ((m : ℝ) + 2) * (bds * r ^ (-s)) with hKdef
  refine ⟨1 / (8 * ((m : ℝ) + 1) * Real.exp K), by positivity, ?_⟩
  intro β hβ0 hβB b hbC f hf hfs
  obtain ⟨-, ⟨hL, hLip, hint, -⟩, -⟩ := hbC
  obtain ⟨M, hM⟩ := hfs.exists_bound_of_continuous hf.continuous
  have hM' : ∀ X, |f X| ≤ M := fun X => by simpa [Real.norm_eq_abs] using hM X
  set ε := densityBound d L * (r ^ d * V₁) with hεdef
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ densityBound d L := by
      unfold densityBound; exact div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    exact mul_nonneg this (mul_nonneg (pow_nonneg hr0.le _) ENNReal.toReal_nonneg)
  have hball := bpRef_ball_le (by omega) hL hLip hint hr0.le
  have hε : 3 * ((m : ℝ) + 1) ^ 2 * ε ≤ 1 / 2 := by
    have hrd : r ^ d ≤ r := pow_le_of_le_one hr0.le hr1 (by omega)
    have h1 : ε ≤ A * r := by
      rw [hεdef, hA]
      have : 0 ≤ densityBound d L * V₁ := hA0
      nlinarith [mul_le_mul_of_nonneg_left hrd this]
    have h2 : 3 * x * r ≤ 1 / 2 := by
      rw [hr, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    calc 3 * ((m : ℝ) + 1) ^ 2 * ε ≤ 3 * ((m : ℝ) + 1) ^ 2 * (A * r) := by gcongr
      _ = 3 * x * r := by rw [hx]; ring
      _ ≤ 1 / 2 := h2
  have hK : β / ((m + 1 : ℕ) : ℝ) * ((((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s))) ≤ K := by
    have hc : 0 ≤ bds * r ^ (-s) := mul_nonneg hb.le (Real.rpow_nonneg hr0.le _)
    have hn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hn]
    have e1 : (((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s)) ≤
        ((m : ℝ) + 1) * ((m : ℝ) + 2) * (bds * r ^ (-s)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hc
    have e2 : β / ((m : ℝ) + 1) * (((m : ℝ) + 1) * ((m : ℝ) + 2) * (bds * r ^ (-s))) =
        β * ((m : ℝ) + 2) * (bds * r ^ (-s)) := by
      field_simp
    calc β / ((m : ℝ) + 1) * ((((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s)))
        ≤ β / ((m : ℝ) + 1) * (((m : ℝ) + 1) * ((m : ℝ) + 2) * (bds * r ^ (-s))) :=
          mul_le_mul_of_nonneg_left e1 (div_nonneg hβ0 (by positivity))
      _ = β * ((m : ℝ) + 2) * (bds * r ^ (-s)) := e2
      _ ≤ B * ((m : ℝ) + 2) * (bds * r ^ (-s)) := by gcongr
  have hcore := fixedNTens_core hd0 hs hb hβ0 hr0 hε0 hint hball hε hK hf.continuous hM'
  have hc0 : (0 : ℝ) ≤ 1 / (8 * ((m : ℝ) + 1) * Real.exp K) := by positivity
  rw [ENNReal.ofReal_mul hc0]
  calc ENNReal.ofReal (1 / (8 * ((m : ℝ) + 1) * Real.exp K)) *
        ENNReal.ofReal (LawVariance (bpLaw d (m + 1) s bds β b) f)
      ≤ ENNReal.ofReal (1 / (8 * ((m : ℝ) + 1) * Real.exp K)) *
        (ENNReal.ofReal (8 * ((m : ℝ) + 1) * Real.exp K) * wsCondVarSum d (m + 1) s bds β b f) :=
        by gcongr
    _ = ENNReal.ofReal (1 / (8 * ((m : ℝ) + 1) * Real.exp K) * (8 * ((m : ℝ) + 1) * Real.exp K)) *
        wsCondVarSum d (m + 1) s bds β b f := by
        rw [ENNReal.ofReal_mul hc0]; ring
    _ = wsCondVarSum d (m + 1) s bds β b f := by
        rw [one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]

end RieszPoincare.Providers.FixedNTens
