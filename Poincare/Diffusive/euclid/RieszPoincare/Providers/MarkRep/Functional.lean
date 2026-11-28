import RieszPoincare.Providers.PLimLog.Steps
import RieszPoincare.Providers.EuclidLimFirst.Limit
import RieszPoincare.Providers.EuclidLimFirst.ThetaPair

set_option autoImplicit false

/-!


For a finite measure `μ` on `ℝ^d` and a `WeakWell` well `V`,
`ℓ(v) = ∫(div v − ⟪v,∇V⟫) dμ − (β/2) ∬ ⟪v(x)−v(y), ∇g(x−y)⟫ dμ dμ`
is linear on compactly supported smooth fields (`testFields d`), provided the pair integrand is
integrable when `β > 0` (it is, under `pairEnergy t₁ μ < ⊤` with `s ≤ t₁`:
`integrable_pairForce_of_finite`).  The left side of `MarkedFirstOrderIneq` is `|ℓ v|`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.MarkRep

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.EuclidLimFirst
open RieszPoincare.Providers.PLimLog

variable {d : ℕ}

/-- Compactly supported smooth vector fields, as a submodule of all fields. -/
def testFields (d : ℕ) : Submodule ℝ (OneParticle d → OneParticle d) where
  carrier := {v | ContDiff ℝ ∞ v ∧ HasCompactSupport v}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun c _ hv => ⟨hv.1.const_smul c, hv.2.smul_left (f := fun _ => c)⟩

lemma mem_testFields {v : OneParticle d → OneParticle d} :
    v ∈ testFields d ↔ ContDiff ℝ ∞ v ∧ HasCompactSupport v := Iff.rfl

/-! ### Integrability -/

lemma measurable_gradient_of (V : OneParticle d → ℝ) : Measurable (gradient V) := by
  have : gradient V =
      fun z => (InnerProductSpace.toDual ℝ (OneParticle d)).symm (fderiv ℝ V z) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ _)

lemma norm_gradient_eq (V : OneParticle d → ℝ) (x : OneParticle d) :
    ‖gradient V x‖ = ‖fderiv ℝ V x‖ :=
  (InnerProductSpace.toDual ℝ (OneParticle d)).symm.norm_map _

lemma integrable_divergence_of_finite {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (μ : Measure (OneParticle d))
    [IsFiniteMeasure μ] : Integrable (divergence v) μ := by
  obtain ⟨D, hD⟩ := (continuous_divergence hv).bounded_above_of_compact_support
    (hasCompactSupport_divergence hvc)
  exact Integrable.of_bound (continuous_divergence hv).aestronglyMeasurable D
    (Eventually.of_forall hD)

/-- A bounded measurable field is integrable against `v` with compact support. -/
lemma integrable_inner_of_bound {v : OneParticle d → OneParticle d} (hv : Continuous v)
    (hvc : HasCompactSupport v) {G : OneParticle d → OneParticle d} (hG : Measurable G)
    (K : ℝ) (hK : ∀ x ∈ tsupport v, ‖G x‖ ≤ K) (μ : Measure (OneParticle d))
    [IsFiniteMeasure μ] : Integrable (fun x => ⟪v x, G x⟫) μ := by
  obtain ⟨Mv, hMv⟩ := hv.bounded_above_of_compact_support hvc
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  refine Integrable.of_bound (hv.measurable.inner hG).aestronglyMeasurable (Mv * max K 0)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport v
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hMv x) ((hK x hx).trans (le_max_left _ _)) (norm_nonneg _) hMv0)
  · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left, abs_zero]
    exact mul_nonneg hMv0 (le_max_right _ _)

lemma integrable_inner_gradient_of_weakWell {V : OneParticle d → ℝ} (hV : WeakWell V)
    {v : OneParticle d → OneParticle d} (hv : Continuous v) (hvc : HasCompactSupport v)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] :
    Integrable (fun x => ⟪v x, gradient V x⟫) μ := by
  obtain ⟨R, hR⟩ := hvc.isCompact.isBounded.exists_norm_le
  obtain ⟨K, hK⟩ := hV.2.1 R
  exact integrable_inner_of_bound hv hvc (measurable_gradient_of V) K
    (fun x hx => (norm_gradient_eq V x).le.trans (hK x (hR x hx))) μ

lemma integrable_wellIntegrand {V : OneParticle d → ℝ} (hV : WeakWell V)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] :
    Integrable (fun x => divergence v x - ⟪v x, gradient V x⟫) μ :=
  (integrable_divergence_of_finite hv hvc μ).sub
    (integrable_inner_gradient_of_weakWell hV hv.continuous hvc μ)

lemma lintegral_prod_edist_eq (μ : Measure (OneParticle d)) [SFinite μ] (t : ℝ) :
    ∫⁻ p, edist p.1 p.2 ^ (-t) ∂(μ.prod μ) = pairEnergy t μ := by
  rw [lintegral_prod _ ((continuous_fst.edist continuous_snd).measurable.pow_const _).aemeasurable]
  rfl

/-- The pair integrand of a Lipschitz field is `μ⊗μ`-integrable for a finite `μ` with finite
mean `t`-energy, `s ≤ t`. -/
lemma integrable_pairForce_of_finite {s b K t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {v : OneParticle d → OneParticle d} (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ K * ‖x - y‖) (hK : 0 ≤ K)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hE : pairEnergy t μ < ⊤) :
    Integrable (pairForce s b v) (μ.prod μ) := by
  refine ⟨(measurable_pairForce s b hvc).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hpt : ∀ p : OneParticle d × OneParticle d, ‖pairForce s b v p‖ₑ ≤
      ENNReal.ofReal (b * s * K) * (1 + edist p.1 p.2 ^ (-t)) := by
    intro p
    rw [← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |pairForce s b v p|
        ≤ ENNReal.ofReal (b * s * K * (1 + ‖p.1 - p.2‖ ^ (-t))) :=
          ENNReal.ofReal_le_ofReal ((abs_pairForce_le hs hb hv p.1 p.2).trans
            (mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hs hst _)
              (mul_nonneg (mul_nonneg hb hs.le) hK)))
      _ = ENNReal.ofReal (b * s * K) * (1 + ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hb hs.le) hK),
            ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _
  calc ∫⁻ p, ‖pairForce s b v p‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ p, ENNReal.ofReal (b * s * K) * (1 + edist p.1 p.2 ^ (-t)) ∂(μ.prod μ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (b * s * K) * ((μ.prod μ) univ + pairEnergy t μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_prod_edist_eq]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, hE⟩)

lemma lipschitz_bound_of_test {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖v x - v y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hv (by simp)
  exact ⟨C, C.2, fun x y => hC.norm_sub_le x y⟩

/-! ### Linearity -/

lemma divergence_add {v w : OneParticle d → OneParticle d} (hv : Differentiable ℝ v)
    (hw : Differentiable ℝ w) (x : OneParticle d) :
    divergence (v + w) x = divergence v x + divergence w x := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_add (hv x) (hw x), _root_.add_apply, inner_add_left]

lemma divergence_smul {v : OneParticle d → OneParticle d} (hv : Differentiable ℝ v) (c : ℝ)
    (x : OneParticle d) : divergence (c • v) x = c * divergence v x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_smul (hv x) c, _root_.smul_apply, real_inner_smul_left]

lemma pairForce_add (s b : ℝ) (v w : OneParticle d → OneParticle d)
    (p : OneParticle d × OneParticle d) :
    pairForce s b (v + w) p = pairForce s b v p + pairForce s b w p := by
  unfold pairForce
  rw [← inner_add_left]
  congr 1
  simp only [Pi.add_apply]
  abel

lemma pairForce_smul (s b : ℝ) (v : OneParticle d → OneParticle d) (c : ℝ)
    (p : OneParticle d × OneParticle d) :
    pairForce s b (c • v) p = c * pairForce s b v p := by
  unfold pairForce
  rw [← real_inner_smul_left]
  congr 1
  simp only [Pi.smul_apply, smul_sub]

/-- The marked first-order functional `ℓ(v)`. -/
noncomputable def markFun (s b β : ℝ) (V : OneParticle d → ℝ) (μ : Measure (OneParticle d))
    (v : OneParticle d → OneParticle d) : ℝ :=
  ∫ x, (divergence v x - ⟪v x, gradient V x⟫) ∂μ -
    β / 2 * ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ)

lemma markedFirstOrderIneq_iff {s b β L : ℝ} {V : OneParticle d → ℝ}
    {v : OneParticle d → OneParticle d} {μ : Measure (OneParticle d)} :
    MarkedFirstOrderIneq s b β L V v μ ↔ |markFun s b β V μ v| ≤ L * ∫ x, ‖v x‖ ∂μ :=
  Iff.rfl

/-- The pair term, as an integral of `pairForce`. -/
lemma pairTerm_eq (s b : ℝ) (v : OneParticle d → OneParticle d) (μ : Measure (OneParticle d)) :
    ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ) =
      ∫ p, pairForce s b v p ∂(μ.prod μ) := rfl

/-- Integrability hypothesis on the pair term: void at `β = 0`. -/
def PairIntegrable (s b β : ℝ) (μ : Measure (OneParticle d)) : Prop :=
  0 < β → ∀ v ∈ testFields d, Integrable (pairForce s b v) (μ.prod μ)

lemma pairIntegrable_of_energy {s b β : ℝ} (hd : KernelRange d s b)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (hE : 0 < β → ∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) :
    PairIntegrable s b β μ := by
  intro hβ v hv
  obtain ⟨t₁, hst, -, hE⟩ := hE hβ
  obtain ⟨K, hK0, hK⟩ := lipschitz_bound_of_test hv.1 hv.2
  have hs : 0 < s := by
    obtain ⟨h2, h1, -, -⟩ := hd
    have : (2 : ℝ) ≤ d := by exact_mod_cast h2
    linarith
  exact integrable_pairForce_of_finite hs hd.2.2.2.le hst.le hv.1.continuous hK hK0 μ hE

lemma markFun_add {s b β : ℝ} {V : OneParticle d → ℝ} (hV : WeakWell V)
    {μ : Measure (OneParticle d)} [IsFiniteMeasure μ] (hP : PairIntegrable s b β μ)
    (hβ : 0 ≤ β) {v w : OneParticle d → OneParticle d} (hv : v ∈ testFields d)
    (hw : w ∈ testFields d) :
    markFun s b β V μ (v + w) = markFun s b β V μ v + markFun s b β V μ w := by
  have hdv : Differentiable ℝ v := hv.1.differentiable (by simp)
  have hdw : Differentiable ℝ w := hw.1.differentiable (by simp)
  have h1 : ∫ x, (divergence (v + w) x - ⟪(v + w) x, gradient V x⟫) ∂μ =
      ∫ x, (divergence v x - ⟪v x, gradient V x⟫) ∂μ +
        ∫ x, (divergence w x - ⟪w x, gradient V x⟫) ∂μ := by
    rw [← integral_add (integrable_wellIntegrand hV hv.1 hv.2 μ)
      (integrable_wellIntegrand hV hw.1 hw.2 μ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [divergence_add hdv hdw x, Pi.add_apply, inner_add_left]
    ring
  have h2 : β / 2 * ∫ p, pairForce s b (v + w) p ∂(μ.prod μ) =
      β / 2 * ∫ p, pairForce s b v p ∂(μ.prod μ) +
        β / 2 * ∫ p, pairForce s b w p ∂(μ.prod μ) := by
    rcases hβ.eq_or_lt with h | h
    · subst h; simp
    · rw [← mul_add, ← integral_add (hP h v hv) (hP h w hw)]
      simp only [pairForce_add]
  unfold markFun
  rw [pairTerm_eq, pairTerm_eq, pairTerm_eq, h1, h2]
  ring

lemma markFun_smul {s b β : ℝ} {V : OneParticle d → ℝ} {μ : Measure (OneParticle d)}
    {v : OneParticle d → OneParticle d} (hv : v ∈ testFields d) (c : ℝ) :
    markFun s b β V μ (c • v) = c * markFun s b β V μ v := by
  have hdv : Differentiable ℝ v := hv.1.differentiable (by simp)
  unfold markFun
  rw [pairTerm_eq, pairTerm_eq]
  have h1 : ∫ x, (divergence (c • v) x - ⟪(c • v) x, gradient V x⟫) ∂μ =
      c * ∫ x, (divergence v x - ⟪v x, gradient V x⟫) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [divergence_smul hdv c x, Pi.smul_apply, real_inner_smul_left]
    ring
  rw [h1]
  simp only [pairForce_smul, integral_const_mul]
  ring

/-- `ℓ` as a linear functional on `testFields d`. -/
noncomputable def markLin (s b β : ℝ) (V : OneParticle d → ℝ) (hV : WeakWell V)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hP : PairIntegrable s b β μ)
    (hβ : 0 ≤ β) : testFields d →ₗ[ℝ] ℝ where
  toFun v := markFun s b β V μ v
  map_add' v w := markFun_add hV hP hβ v.2 w.2
  map_smul' c v := markFun_smul v.2 c

@[simp] lemma markLin_apply {s b β : ℝ} {V : OneParticle d → ℝ} (hV : WeakWell V)
    {μ : Measure (OneParticle d)} [IsFiniteMeasure μ] (hP : PairIntegrable s b β μ)
    (hβ : 0 ≤ β) (v : testFields d) :
    markLin s b β V hV μ hP hβ v = markFun s b β V μ v := rfl

end RieszPoincare.Providers.MarkRep
