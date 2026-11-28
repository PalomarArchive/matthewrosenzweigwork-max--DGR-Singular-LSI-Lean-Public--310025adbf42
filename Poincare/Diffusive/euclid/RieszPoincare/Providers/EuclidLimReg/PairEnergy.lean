import RieszPoincare.Providers.EuclidMacroCore.EuMoment
import RieszPoincare.Providers.EuclidMacroCore.Assembly
import RieszPoincare.Providers.EuclidMacroCore.Tightness
import RieszPoincare.Providers.EuclidIBP.Corollaries

/-!
# `pr:macroeu#finite-pair-energy` (source L2658–L2669)

For `β > 0` and every subsequential law limit `Θ`, `Θ`-a.e. `μ` has finite mean `t₀`-energy for
every `s < t₀ < d`.  Route as in the source: the bounded continuous kernel
`K_ε(x,y) = max(|x−y|, ε)^{-t₀}` (`= min(M, |x−y|^{-t₀})`, `M = ε^{-t₀}`) has
`∬K_ε dμ_N dμ_N ≤ N^{-2}∑_{i≠j}|xᵢ−xⱼ|^{-t₀} + M/N` off collisions; `eq:eumoment` (`euMoment`)
bounds the expectation; weak convergence and monotone convergence `ε ↓ 0` conclude.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction RealInnerProductSpace

namespace RieszPoincare.EuclidLimReg

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro

variable {d : ℕ}

/-- The truncated kernel `K_ε(x,y) = max(|x−y|, ε)^{-t}`. -/
noncomputable def truncK (t ε : ℝ) (z : OneParticle d × OneParticle d) : ℝ :=
  (max ‖z.1 - z.2‖ ε) ^ (-t)

lemma truncK_nonneg {t ε : ℝ} (hε : 0 < ε) (z : OneParticle d × OneParticle d) :
    0 ≤ truncK t ε z :=
  Real.rpow_nonneg (le_trans hε.le (le_max_right _ _)) _

lemma truncK_le {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (z : OneParticle d × OneParticle d) :
    truncK t ε z ≤ ε ^ (-t) :=
  Real.rpow_le_rpow_of_nonpos hε (le_max_right _ _) (by linarith)

lemma continuous_truncK {t ε : ℝ} (hε : 0 < ε) : Continuous (truncK (d := d) t ε) := by
  unfold truncK
  exact ((continuous_norm.comp (continuous_fst.sub continuous_snd)).max continuous_const).rpow_const
    (fun z => Or.inl (ne_of_gt (lt_of_lt_of_le hε (le_max_right _ _))))

/-- `K_ε` as a bounded continuous function. -/
noncomputable def truncKb (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    (OneParticle d × OneParticle d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (truncK t ε) (continuous_truncK hε) (ε ^ (-t))
    (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncK_nonneg hε z)]; exact truncK_le ht hε z)

lemma truncKb_apply {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (z : OneParticle d × OneParticle d) :
    truncKb t ε ht hε z = truncK t ε z := rfl

lemma integrable_truncK {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (m : Measure (OneParticle d × OneParticle d))
    [IsFiniteMeasure m] : Integrable (truncK (d := d) t ε) m :=
  (truncKb t ε ht hε).integrable m

lemma integrable_truncK_comp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {g : X → OneParticle d × OneParticle d}
    (hg : Continuous g) (m : Measure X) [IsFiniteMeasure m] :
    Integrable (fun x => truncK (d := d) t ε (g x)) m :=
  ((truncKb t ε ht hε).compContinuous ⟨g, hg⟩).integrable m

/-- `F_ε(μ) = ∬ K_ε dμ dμ`. -/
noncomputable def pairF (t ε : ℝ) (μ : ProbabilityMeasure (OneParticle d)) : ℝ :=
  ∫ z, truncK t ε z ∂((μ : Measure (OneParticle d)).prod μ)

lemma continuous_pairF {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) : Continuous (pairF (d := d) t ε) := by
  have h1 : Continuous fun μ : ProbabilityMeasure (OneParticle d) => μ.prod μ :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (truncKb (d := d) t ε ht hε)).comp h1

lemma pairF_nonneg {t ε : ℝ} (hε : 0 < ε) (μ : ProbabilityMeasure (OneParticle d)) :
    0 ≤ pairF t ε μ :=
  integral_nonneg (truncK_nonneg hε)

lemma pairF_le {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (μ : ProbabilityMeasure (OneParticle d)) :
    pairF t ε μ ≤ ε ^ (-t) := by
  unfold pairF
  calc ∫ z, truncK t ε z ∂((μ : Measure (OneParticle d)).prod μ)
      ≤ ∫ _z, ε ^ (-t) ∂((μ : Measure (OneParticle d)).prod (μ : Measure (OneParticle d))) :=
        integral_mono (integrable_truncK ht hε _) (integrable_const _) (truncK_le ht hε)
    _ = ε ^ (-t) := by simp

/-- `F_ε` as a bounded continuous function on `P(ℝ^d)`. -/
noncomputable def pairFb (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ProbabilityMeasure (OneParticle d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (pairF t ε) (continuous_pairF ht hε) (ε ^ (-t))
    (fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pairF_nonneg hε μ)]; exact pairF_le ht hε μ)

lemma pairF_empirical {N : ℕ} (hN : 0 < N) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (X : ParticleConfig d N) :
    pairF t ε (empiricalProb X) = (N : ℝ)⁻¹ * ∑ j : Fin N, (N : ℝ)⁻¹ *
      ∑ i : Fin N, truncK t ε (ParticlePosition X i, ParticlePosition X j) := by
  unfold pairF
  rw [integral_prod _ (integrable_truncK ht hε _)]
  have inner : ∀ x, ∫ y, truncK t ε (x, y) ∂(empiricalProb X : Measure (OneParticle d)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, truncK t ε (x, ParticlePosition X j) := fun x =>
    integral_empiricalProb hN X ((truncKb (d := d) t ε ht hε).compContinuous
      ⟨fun y => (x, y), by fun_prop⟩)
  simp_rw [inner]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
    integrable_truncK_comp ht hε (g := fun x => (x, ParticlePosition X j)) (by fun_prop) _)]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact integral_empiricalProb hN X ((truncKb (d := d) t ε ht hε).compContinuous
      ⟨fun x => (x, ParticlePosition X j), by fun_prop⟩)

lemma pairF_empirical_le {N : ℕ} (hN : 0 < N) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (X : ParticleConfig d N) (hX : X ∉ CollisionSet d N) :
    pairF t ε (empiricalProb X) ≤ ((N : ℝ) ^ 2)⁻¹ * distinctPairSum t X + ε ^ (-t) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [pairF_empirical hN ht hε X]
  have hpt : ∀ i j : Fin N, truncK t ε (ParticlePosition X i, ParticlePosition X j) ≤
      (if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) +
        (if i = j then ε ^ (-t) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [truncK_le ht hε]
    · rw [if_pos hij, if_neg hij, add_zero]
      have hne : ParticlePosition X i ≠ ParticlePosition X j := by
        intro heq
        apply hX
        rcases lt_or_gt_of_ne hij with h | h
        · exact ⟨i, j, h, heq⟩
        · exact ⟨j, i, h, heq.symm⟩
      have hr : 0 < ‖ParticlePosition X i - ParticlePosition X j‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      exact Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _) (by linarith)
  have hsum : ∑ j : Fin N, ∑ i : Fin N, truncK t ε (ParticlePosition X i, ParticlePosition X j) ≤
      distinctPairSum t X + N * ε ^ (-t) := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin N, ∑ j : Fin N, truncK t ε (ParticlePosition X i, ParticlePosition X j)
        ≤ ∑ i : Fin N, ∑ j : Fin N,
          ((if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) +
            (if i = j then ε ^ (-t) else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = distinctPairSum t X + N * ε ^ (-t) := by
          simp only [Finset.sum_add_distrib, distinctPairSum]
          congr 1
          simp [Finset.sum_ite_eq]
  have e : (N : ℝ)⁻¹ * ∑ j : Fin N, (N : ℝ)⁻¹ *
      ∑ i : Fin N, truncK t ε (ParticlePosition X i, ParticlePosition X j) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin N, ∑ i : Fin N,
        truncK t ε (ParticlePosition X i, ParticlePosition X j) := by
    rw [← Finset.mul_sum, ← mul_assoc, pow_two, mul_inv]
  rw [e]
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin N, ∑ i : Fin N,
        truncK t ε (ParticlePosition X i, ParticlePosition X j)
      ≤ ((N : ℝ) ^ 2)⁻¹ * (distinctPairSum t X + N * ε ^ (-t)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((N : ℝ) ^ 2)⁻¹ * distinctPairSum t X + ε ^ (-t) / N := by
        field_simp

lemma distinctPairSum_nonneg {N : ℕ} (t : ℝ) (X : ParticleConfig d N) : 0 ≤ distinctPairSum t X := by
  unfold distinctPairSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- **Expected truncated energy under `ν_N = f²P_N`** (one `N`; source L2663–L2666). -/
lemma expect_pairF_le {N : ℕ} (hN : 0 < N) {s b β t ε A : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hβ : 0 < β) (ht : 0 ≤ t) (hε : 0 < ε) (hA0 : 0 ≤ A) {V : OneParticle d → ℝ}
    (hV : Continuous V) {f : ParticleConfig d N → ℝ} (hf : Continuous f)
    (h1 : ∫ X, f X ^ 2 ∂(macroLaw d N s b β V) = 1)
    (hA : ENNReal.ofReal (β / (N : ℝ) ^ 2) *
      ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂(macroLaw d N s b β V) ≤
        ENNReal.ofReal A) :
    ∫ X, pairF t ε (empiricalProb X) ∂(testLaw d N s b β V f) ≤ A / β + ε ^ (-t) / N := by
  set P := macroLaw d N s b β V with hPdef
  have hP : P = GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0 := rfl
  have hcoll : P (CollisionSet d N) = 0 := by
    rw [hP]; exact EuclidIBP.gibbsLaw_collisionSet_eq_zero hN hs (by positivity) V hV
  have hae : ∀ᵐ X ∂P, X ∉ CollisionSet d N := measure_eq_zero_iff_ae_notMem.1 hcoll
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have := isProbabilityMeasure_testLaw h1
  have hFint : Integrable (fun X => pairF t ε (empiricalProb X)) (testLaw d N s b β V f) :=
    ((pairFb t ε ht hε).compContinuous ⟨fun X : ParticleConfig d N => empiricalProb X,
      continuous_empiricalProb⟩).integrable _
  have hf2 : Integrable (fun X => f X ^ 2) P :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hRHS : 0 ≤ A / β + ε ^ (-t) / N := by
    have := Real.rpow_nonneg hε.le (-t); positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS,
    ofReal_integral_eq_lintegral_ofReal hFint (Eventually.of_forall fun X => pairF_nonneg hε _),
    testLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun X : ParticleConfig d N => ENNReal.ofReal (pairF t ε (empiricalProb X)))
        from ENNReal.measurable_ofReal.comp ((continuous_pairF ht hε).comp
        continuous_empiricalProb).measurable)]
  simp only [Pi.mul_apply]
  have hpt : ∀ᵐ X ∂P, ENNReal.ofReal (f X ^ 2) * ENNReal.ofReal (pairF t ε (empiricalProb X)) ≤
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) +
        ENNReal.ofReal (ε ^ (-t) / N) * ENNReal.ofReal (f X ^ 2) := by
    filter_upwards [hae] with X hX
    have hle := pairF_empirical_le hN ht hε X hX
    have hd := distinctPairSum_nonneg t X
    have hc : 0 ≤ ε ^ (-t) / N := by have := Real.rpow_nonneg hε.le (-t); positivity
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg (f X))
    nlinarith
  calc ∫⁻ X, ENNReal.ofReal (f X ^ 2) * ENNReal.ofReal (pairF t ε (empiricalProb X)) ∂P
      ≤ ∫⁻ X, (ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) +
        ENNReal.ofReal (ε ^ (-t) / N) * ENNReal.ofReal (f X ^ 2)) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) *
          ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂P +
        ENNReal.ofReal (ε ^ (-t) / N) * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂P := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (A / β) + ENNReal.ofReal (ε ^ (-t) / N) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun X => sq_nonneg _),
          h1, ENNReal.ofReal_one, mul_one]
        gcongr
        have e : ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) =
            ENNReal.ofReal (1 / β) * ENNReal.ofReal (β / (N : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
        rw [e, mul_assoc]
        calc ENNReal.ofReal (1 / β) * (ENNReal.ofReal (β / (N : ℝ) ^ 2) *
              ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂P)
            ≤ ENNReal.ofReal (1 / β) * ENNReal.ofReal A := by gcongr
          _ = ENNReal.ofReal (A / β) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal (A / β + ε ^ (-t) / N) := by
        rw [ENNReal.ofReal_add (by positivity) (by have := Real.rpow_nonneg hε.le (-t); positivity)]

lemma truncK_anti {t ε ε' : ℝ} (ht : 0 ≤ t) (hε' : 0 < ε') (hεε : ε' ≤ ε)
    (z : OneParticle d × OneParticle d) : truncK t ε z ≤ truncK t ε' z :=
  Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hε' (le_max_right _ _))
    (max_le_max le_rfl hεε) (by linarith)

lemma pairF_anti {t ε ε' : ℝ} (ht : 0 ≤ t) (hε' : 0 < ε') (hεε : ε' ≤ ε)
    (μ : ProbabilityMeasure (OneParticle d)) : pairF t ε μ ≤ pairF t ε' μ :=
  integral_mono (integrable_truncK ht (lt_of_lt_of_le hε' hεε) _) (integrable_truncK ht hε' _)
    (truncK_anti ht hε' hεε)

lemma one_div_succ_pos (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

lemma one_div_succ_anti {m m' : ℕ} (h : m ≤ m') : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

/-- Monotone approximation of the mean energy by the truncated energies. -/
lemma pairEnergy_le_iSup {t : ℝ} (ht : 0 < t) (μ : ProbabilityMeasure (OneParticle d)) :
    pairEnergy t (μ : Measure (OneParticle d)) ≤
      ⨆ m : ℕ, ENNReal.ofReal (pairF t (1 / ((m : ℝ) + 1)) μ) := by
  have hmeas : Measurable fun z : OneParticle d × OneParticle d => edist z.1 z.2 ^ (-t) :=
    (continuous_edist.measurable).pow_const _
  have hK : ∀ m : ℕ, ENNReal.ofReal (pairF t (1 / ((m : ℝ) + 1)) μ) =
      ∫⁻ z, ENNReal.ofReal (truncK t (1 / ((m : ℝ) + 1)) z) ∂((μ : Measure (OneParticle d)).prod
        (μ : Measure (OneParticle d))) := fun m =>
    ofReal_integral_eq_lintegral_ofReal (integrable_truncK ht.le (one_div_succ_pos m) _)
      (Eventually.of_forall (truncK_nonneg (one_div_succ_pos m)))
  simp_rw [hK]
  rw [← lintegral_iSup (f := fun (m : ℕ) (z : OneParticle d × OneParticle d) =>
      ENNReal.ofReal (truncK t (1 / ((m : ℝ) + 1)) z))
    (fun m => show Measurable (fun z : OneParticle d × OneParticle d =>
      ENNReal.ofReal (truncK t (1 / ((m : ℝ) + 1)) z)) from ENNReal.measurable_ofReal.comp
      (continuous_truncK (one_div_succ_pos m)).measurable)
    (fun m m' h z => ENNReal.ofReal_le_ofReal
      (truncK_anti ht.le (one_div_succ_pos m') (one_div_succ_anti h) z))]
  unfold pairEnergy
  rw [← lintegral_prod _ hmeas.aemeasurable]
  apply lintegral_mono
  intro z
  simp only
  by_cases hz : z.1 = z.2
  · have h0 : edist z.1 z.2 ^ (-t) = ⊤ := by
      rw [hz, edist_self, ENNReal.zero_rpow_of_neg (by linarith)]
    rw [h0]
    have hval : ∀ m : ℕ, truncK t (1 / ((m : ℝ) + 1)) z = ((m : ℝ) + 1) ^ t := fun m => by
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      simp only [truncK, hz, sub_self, norm_zero]
      rw [max_eq_right (one_div_succ_pos m).le, one_div, Real.inv_rpow hpos.le,
        Real.rpow_neg hpos.le, inv_inv]
    simp_rw [hval]
    have hT : Tendsto (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) ^ t)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_atTop ht).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact le_of_tendsto' hT (fun m => le_iSup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) ^ t)) m)
  · have hr : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    refine le_iSup_of_le m (le_of_eq ?_)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hr]
    simp only [truncK, max_eq_left hm.le]

/-- **`pr:macroeu#finite-pair-energy`** (source L2658–L2669), for every `s < t₀ < d`. -/
theorem limit_finitePairEnergy : ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ)
    (β : ℝ) (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    MacroSetting d s b B lam Lam C₀ N βs β Vs V f → 0 < β →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ →
  ∀ t₀ : ℝ, s < t₀ → t₀ < d →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, pairEnergy t₀ (μ : Measure (OneParticle d)) < ⊤ := by
  intro d s b B lam Lam C₀ N βs β Vs V f hset hβ σ hσ Θ hΘ hlaw t₀ hst htd
  obtain ⟨hK, hN, hβB, hβlim, hW, hfs, hfc, hf1, hE⟩ := hset
  obtain ⟨hlam, hLam, hC0, hVs, hH, hrad, h0, -⟩ := hW
  obtain ⟨hd, hs1, hsd, hb⟩ := hK
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have ht0 : 0 ≤ t₀ := by linarith
  have ht0' : 0 < t₀ := by linarith
  have hB0 : 0 ≤ B := (hβB 0).1.trans (hβB 0).2
  obtain ⟨C, hC⟩ := euMoment d s b B lam Lam C₀ t₀ ⟨hd, hs1, hsd, hb⟩ hB0 hlam hLam hC0 hst htd
  set C' := max C 0 * (1 + (Lam + B)) with hC'
  have hC'0 : 0 ≤ C' := mul_nonneg (le_max_right _ _) (by linarith)
  set Cb := 2 / β * C' with hCb
  have hNσ : StrictMono (N ∘ σ) := hN.comp hσ
  have hev : ∀ᶠ k in atTop, 2 ≤ N (σ k) ∧ β / 2 < βs (σ k) ∧
      PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) ≤ 1 := by
    have e1 : ∀ᶠ k in atTop, 2 ≤ N (σ k) :=
      eventually_atTop.2 ⟨2, fun k hk => le_trans hk (hNσ.id_le k)⟩
    have e2 : ∀ᶠ k in atTop, β / 2 < βs (σ k) :=
      (hβlim.comp hσ.tendsto_atTop).eventually (lt_mem_nhds (by linarith))
    have e3 : ∀ᶠ k in atTop,
        PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) ≤ 1 :=
      (hE.comp hσ.tendsto_atTop).eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [e1, e2, e3] with k h1 h2 h3 using ⟨h1, h2, h3⟩
  have hbound : ∀ ε (hε : 0 < ε), ∀ᶠ k in atTop,
      ∫ X, pairFb t₀ ε ht0 hε (empiricalProb X) ∂(testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))
        (f (σ k))) ≤ Cb + ε ^ (-t₀) / (N (σ k) : ℝ) := by
    intro ε hε
    filter_upwards [hev] with k ⟨hk2, hkβ, hkE⟩
    have hβk : 0 < βs (σ k) := by linarith
    have hEn : 0 ≤ PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) :=
      integral_nonneg fun X => sq_nonneg _
    have hA := hC (N (σ k)) hk2 (βs (σ k)) (hβB _).1 (hβB _).2 (Vs (σ k)) (hVs _) (hH _)
      (hrad _) (h0 _) (f (σ k)) (hfs _) (hfc _)
    rw [hf1 (σ k), mul_one] at hA
    have hA' := hA.trans (ENNReal.ofReal_le_ofReal (show C * (PhysicalEnergy
        (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) + (Lam + βs (σ k))) ≤ C' by
      have hX : 0 ≤ PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) +
          (Lam + βs (σ k)) := by linarith
      have hY : PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) +
          (Lam + βs (σ k)) ≤ 1 + (Lam + B) := by linarith [(hβB (σ k)).2]
      calc C * _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
        _ ≤ C' := mul_le_mul_of_nonneg_left hY (le_max_right _ _)))
    have hmain := expect_pairF_le (by omega) hs hb hβk ht0 hε hC'0 (hVs (σ k)).continuous
      (hfs (σ k)).continuous (hf1 (σ k)) hA'
    have hdiv : C' / βs (σ k) ≤ Cb := by
      rw [hCb, div_le_iff₀ hβk]
      have : 2 / β * βs (σ k) ≥ 1 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
      nlinarith
    calc ∫ X, pairFb t₀ ε ht0 hε (empiricalProb X) ∂_ = ∫ X, pairF t₀ ε (empiricalProb X) ∂_ := rfl
      _ ≤ _ := hmain
      _ ≤ _ := by linarith
  have hlimit : ∀ ε (hε : 0 < ε), ∫ μ, pairF t₀ ε μ ∂Θ ≤ Cb := by
    intro ε hε
    have h1 := hlaw (pairFb t₀ ε ht0 hε)
    have hNt : Tendsto (fun k => (N (σ k) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hNσ.tendsto_atTop
    have h2 : Tendsto (fun k => Cb + ε ^ (-t₀) / (N (σ k) : ℝ)) atTop (𝓝 Cb) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hNt)
    exact le_of_tendsto_of_tendsto h1 h2 (hbound ε hε)
  set G : ℕ → ProbabilityMeasure (OneParticle d) → ℝ≥0∞ :=
    fun m μ => ENNReal.ofReal (pairF t₀ (1 / ((m : ℝ) + 1)) μ) with hG
  have hGmeas : ∀ m, Measurable (G m) := fun m =>
    ENNReal.measurable_ofReal.comp (continuous_pairF ht0 (one_div_succ_pos m)).measurable
  have hGmono : Monotone G := fun m m' h μ =>
    ENNReal.ofReal_le_ofReal (pairF_anti ht0 (one_div_succ_pos m') (one_div_succ_anti h) μ)
  have hGint : ∀ m, ∫⁻ μ, G m μ ∂Θ ≤ ENNReal.ofReal Cb := fun m => by
    simp only [hG]
    rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable
      (fun μ => pairF t₀ (1 / ((m : ℝ) + 1)) μ) Θ from
        (pairFb t₀ _ ht0 (one_div_succ_pos m)).integrable Θ)
      (Eventually.of_forall fun μ => pairF_nonneg (one_div_succ_pos m) μ)]
    exact ENNReal.ofReal_le_ofReal (hlimit _ (one_div_succ_pos m))
  have hsup : ∫⁻ μ, ⨆ m, G m μ ∂Θ ≤ ENNReal.ofReal Cb := by
    rw [lintegral_iSup hGmeas hGmono]; exact iSup_le hGint
  have hfin : ∀ᵐ μ ∂Θ, (⨆ m, G m μ) < ⊤ :=
    ae_lt_top (Measurable.iSup hGmeas) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup)
  filter_upwards [hfin] with μ hμ
  exact lt_of_le_of_lt (pairEnergy_le_iSup ht0' μ) hμ

end RieszPoincare.EuclidLimReg
