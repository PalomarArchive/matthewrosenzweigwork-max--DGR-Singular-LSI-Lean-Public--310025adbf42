module

public import RieszPoincare.Providers.SmoothCase.MBWeak.Assembly

@[expose] public section

set_option autoImplicit false

/-!
# Localization in `μ` by smooth cylinder weights (`eq:weak#localization`, L774–L777)

* `smoothAlg`: functions on `𝕋^d` with smooth periodic lift; they separate points (the
  coordinate characters), so by Stone–Weierstrass they are dense, and probability measures with
  the same smooth moments coincide (`empSpace_ext`).
* `cylAlg`: smooth cylinder functions form a point-separating subalgebra of `C(𝒫(𝕋^d))`;
  squares of cylinder functions approximate every nonnegative continuous function
  (Stone–Weierstrass applied to its square root, L775–L777).
* `ae_nonneg_of_cylinder`: if `h ∈ L¹(Π)` and `∫ Φ h dΠ ≥ 0` for every nonnegative smooth
  cylinder `Φ`, then `h ≥ 0` `Π`-a.e. (continuous weights, closed sets via outer approximation,
  measurable sets via inner regularity of the finite measure `|h| Π`).
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBWeak

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MacroBnd

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Smooth functions on the torus -/

/-- Continuous functions on `𝕋^d` with a smooth periodic lift. -/
noncomputable def smoothAlg (d : ℕ) : Subalgebra ℝ C(UnitAddTorus (Fin d), ℝ) where
  carrier := {ψ | ContDiff ℝ ∞ (fun z => ψ (torusProj d z))}
  mul_mem' := fun {a b} ha hb => by
    show ContDiff ℝ ∞ (fun z => a (torusProj d z) * b (torusProj d z))
    exact ContDiff.mul ha hb
  add_mem' := fun {a b} ha hb => by
    show ContDiff ℝ ∞ (fun z => a (torusProj d z) + b (torusProj d z))
    exact ContDiff.add ha hb
  algebraMap_mem' := fun c => by
    show ContDiff ℝ ∞ (fun z => (algebraMap ℝ C(UnitAddTorus (Fin d), ℝ) c) (torusProj d z))
    simp only [algebraMap_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    exact contDiff_const

/-- The coordinate characters `cos(2π x_j)`, `sin(2π x_j)`. -/
noncomputable def charRe (j : Fin d) : C(UnitAddTorus (Fin d), ℝ) :=
  ⟨fun z => ((AddCircle.toCircle (z j) : Circle) : ℂ).re,
    Complex.continuous_re.comp (continuous_subtype_val.comp
      ((AddCircle.continuous_toCircle).comp (continuous_apply j)))⟩

noncomputable def charIm (j : Fin d) : C(UnitAddTorus (Fin d), ℝ) :=
  ⟨fun z => ((AddCircle.toCircle (z j) : Circle) : ℂ).im,
    Complex.continuous_im.comp (continuous_subtype_val.comp
      ((AddCircle.continuous_toCircle).comp (continuous_apply j)))⟩

theorem charRe_mem (j : Fin d) : charRe j ∈ smoothAlg d := by
  show ContDiff ℝ ∞ (fun z => ((AddCircle.toCircle (torusProj d z j) : Circle) : ℂ).re)
  have e : (fun z : E d => ((AddCircle.toCircle (torusProj d z j) : Circle) : ℂ).re) =
      fun z => Real.cos (2 * Real.pi / 1 * z j) := funext fun z => by
    simp only [torusProj]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [e]
  exact Real.contDiff_cos.comp (contDiff_const.mul
    (EuclideanSpace.proj j : (E d) →L[ℝ] ℝ).contDiff)

theorem charIm_mem (j : Fin d) : charIm j ∈ smoothAlg d := by
  show ContDiff ℝ ∞ (fun z => ((AddCircle.toCircle (torusProj d z j) : Circle) : ℂ).im)
  have e : (fun z : E d => ((AddCircle.toCircle (torusProj d z j) : Circle) : ℂ).im) =
      fun z => Real.sin (2 * Real.pi / 1 * z j) := funext fun z => by
    simp only [torusProj]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [e]
  exact Real.contDiff_sin.comp (contDiff_const.mul
    (EuclideanSpace.proj j : (E d) →L[ℝ] ℝ).contDiff)

theorem smoothAlg_separatesPoints : (smoothAlg d).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
  have hc : ((AddCircle.toCircle (x j) : Circle) : ℂ) ≠ (AddCircle.toCircle (y j) : Circle) :=
    fun h => hj (AddCircle.injective_toCircle one_ne_zero (Circle.ext h))
  by_cases hre : ((AddCircle.toCircle (x j) : Circle) : ℂ).re =
      ((AddCircle.toCircle (y j) : Circle) : ℂ).re
  · refine ⟨_, ⟨charIm j, charIm_mem j, rfl⟩, fun him => hc (Complex.ext hre ?_)⟩
    exact him
  · exact ⟨_, ⟨charRe j, charRe_mem j, rfl⟩, hre⟩

/-- Probability measures on `𝕋^d` with equal smooth moments are equal. -/
theorem empSpace_ext {μ ν : EmpSpace d}
    (h : ∀ ψ : UnitAddTorus (Fin d) → ℝ, ContDiff ℝ ∞ (fun z => ψ (torusProj d z)) →
      ∫ x, ψ x ∂μ.toMeasure = ∫ x, ψ x ∂ν.toMeasure) : μ = ν := by
  have hm : μ.toMeasure = ν.toMeasure := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (smoothAlg d) smoothAlg_separatesPoints g.toContinuousMap (ε / 2) (by positivity)
    have hψs : ContDiff ℝ ∞ (fun z => (ψ : C(UnitAddTorus (Fin d), ℝ)) (torusProj d z)) := ψ.2
    have hpt : ∀ x, ‖(ψ : C(UnitAddTorus (Fin d), ℝ)) x - g x‖ ≤ ε / 2 := fun x =>
      ((ContinuousMap.norm_coe_le_norm _ x).trans hψ.le)
    have hint : ∀ ρ : EmpSpace d, Integrable (fun x => (ψ : C(UnitAddTorus (Fin d), ℝ)) x)
        ρ.toMeasure := fun ρ =>
      (BoundedContinuousFunction.mkOfCompact (ψ : C(UnitAddTorus (Fin d), ℝ))).integrable _
    have hbd : ∀ ρ : EmpSpace d, |∫ x, (ψ : C(UnitAddTorus (Fin d), ℝ)) x ∂ρ.toMeasure -
        ∫ x, g x ∂ρ.toMeasure| ≤ ε / 2 := fun ρ => by
      rw [← integral_sub (hint ρ) (g.integrable _), ← Real.norm_eq_abs]
      have := norm_integral_le_of_norm_le_const (μ := ρ.toMeasure)
        (f := fun x => (ψ : C(UnitAddTorus (Fin d), ℝ)) x - g x) (ae_of_all _ hpt)
      simpa using this
    have e := h _ hψs
    rw [Real.dist_eq]
    have h1 := hbd μ
    have h2 := hbd ν
    rw [e] at h1
    calc |∫ x, g x ∂μ.toMeasure - ∫ x, g x ∂ν.toMeasure|
        = |(∫ x, (ψ : C(UnitAddTorus (Fin d), ℝ)) x ∂ν.toMeasure - ∫ x, g x ∂ν.toMeasure) -
          (∫ x, (ψ : C(UnitAddTorus (Fin d), ℝ)) x ∂ν.toMeasure - ∫ x, g x ∂μ.toMeasure)| := by
          ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  exact Subtype.ext hm

/-! ### Cylinder functions -/

theorem isCylinder_const (c : ℝ) : IsCylinder (fun _ : EmpSpace d => c) :=
  ⟨0, fun _ => c, Fin.elim0, contDiff_const, fun i => i.elim0, fun _ => rfl⟩

theorem isCylinder_comb {F G : EmpSpace d → ℝ} (hF : IsCylinder F) (hG : IsCylinder G)
    {op : ℝ → ℝ → ℝ} (hop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => op p.1 p.2)) :
    IsCylinder (fun μ => op (F μ) (G μ)) := by
  obtain ⟨m₁, φ₁, ψ₁, hφ₁, hψ₁, hF⟩ := hF
  obtain ⟨m₂, φ₂, ψ₂, hφ₂, hψ₂, hG⟩ := hG
  refine ⟨m₁ + m₂, fun t => op (φ₁ (fun i => t (Fin.castAdd m₂ i)))
    (φ₂ (fun i => t (Fin.natAdd m₁ i))), Fin.append ψ₁ ψ₂, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun t : Fin (m₁ + m₂) → ℝ => fun i => t (Fin.castAdd m₂ i)) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => ℝ) (Fin.castAdd m₂ i)
    have h2 : ContDiff ℝ ∞ (fun t : Fin (m₁ + m₂) → ℝ => fun i => t (Fin.natAdd m₁ i)) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => ℝ) (Fin.natAdd m₁ i)
    exact hop.comp ((hφ₁.comp h1).prodMk (hφ₂.comp h2))
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hψ₁ i
    · simp only [Fin.append_right]; exact hψ₂ i
  · intro μ
    simp only [Fin.append_left, Fin.append_right]
    rw [hF, hG]

theorem isCylinder_integral {ψ : UnitAddTorus (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ (fun z => ψ (torusProj d z))) :
    IsCylinder (fun μ : EmpSpace d => ∫ x, ψ x ∂μ.toMeasure) :=
  ⟨1, fun t => t 0, fun _ => ψ, contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 1), fun _ => hψ, fun _ => rfl⟩

/-- Smooth cylinder functions, as a subalgebra of `C(𝒫(𝕋^d), ℝ)`. -/
noncomputable def cylAlg (d : ℕ) : Subalgebra ℝ C(EmpSpace d, ℝ) where
  carrier := {F | IsCylinder (F : EmpSpace d → ℝ)}
  mul_mem' := fun {F G} hF hG =>
    isCylinder_comb (op := fun x y => x * y) hF hG (contDiff_fst.mul contDiff_snd)
  add_mem' := fun {F G} hF hG =>
    isCylinder_comb (op := fun x y => x + y) hF hG (contDiff_fst.add contDiff_snd)
  algebraMap_mem' := fun c => by
    have e : ((algebraMap ℝ C(EmpSpace d, ℝ) c : C(EmpSpace d, ℝ)) : EmpSpace d → ℝ) =
        fun _ => c := by
      funext μ; simp [algebraMap_apply]
    show IsCylinder _
    rw [e]
    exact isCylinder_const c

theorem cylAlg_separatesPoints : (cylAlg d).SeparatesPoints := by
  intro μ ν hμν
  by_contra hcon
  push Not at hcon
  apply hμν
  refine empSpace_ext fun ψ hψ => ?_
  have hc := continuous_integral_emp (continuous_of_smoothLift hψ)
  exact hcon _ ⟨⟨_, hc⟩, isCylinder_integral hψ, rfl⟩

/-- Squares of smooth cylinder functions approximate nonnegative continuous functions. -/
theorem exists_cylinder_near {g : C(EmpSpace d, ℝ)} (hg : ∀ μ, 0 ≤ g μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : EmpSpace d → ℝ, IsCylinder Φ ∧ (∀ μ, 0 ≤ Φ μ) ∧ Continuous Φ ∧
      ∀ μ, |Φ μ - g μ| ≤ ε := by
  set r : C(EmpSpace d, ℝ) := ⟨fun μ => Real.sqrt (g μ), g.continuous.sqrt⟩ with hr
  set δ : ℝ := min 1 (ε / (2 * ‖r‖ + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (cylAlg d) cylAlg_separatesPoints r δ hδ0
  have hΨc : IsCylinder ((Ψ : C(EmpSpace d, ℝ)) : EmpSpace d → ℝ) := Ψ.2
  refine ⟨fun μ => (Ψ : C(EmpSpace d, ℝ)) μ * (Ψ : C(EmpSpace d, ℝ)) μ,
    isCylinder_comb (op := fun x y => x * y) hΨc hΨc (contDiff_fst.mul contDiff_snd),
    fun μ => mul_self_nonneg _, by fun_prop, fun μ => ?_⟩
  have h1 : |(Ψ : C(EmpSpace d, ℝ)) μ - r μ| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact ((ContinuousMap.norm_coe_le_norm _ μ).trans hΨ.le)
  have h2 : |r μ| ≤ ‖r‖ := by rw [← Real.norm_eq_abs]; exact r.norm_coe_le_norm μ
  have hrg : r μ * r μ = g μ := Real.mul_self_sqrt (hg μ)
  have e : (Ψ : C(EmpSpace d, ℝ)) μ * (Ψ : C(EmpSpace d, ℝ)) μ - g μ =
      ((Ψ : C(EmpSpace d, ℝ)) μ - r μ) * (((Ψ : C(EmpSpace d, ℝ)) μ - r μ) + 2 * r μ) := by
    rw [← hrg]; ring
  rw [e, abs_mul]
  have h3 : |((Ψ : C(EmpSpace d, ℝ)) μ - r μ) + 2 * r μ| ≤ δ + 2 * ‖r‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (2 * ‖r‖ + 1) ≤ ε := by
    have := min_le_right 1 (ε / (2 * ‖r‖ + 1))
    rw [← hδ] at this
    calc δ * (2 * ‖r‖ + 1) ≤ ε / (2 * ‖r‖ + 1) * (2 * ‖r‖ + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε := by field_simp
  calc |(Ψ : C(EmpSpace d, ℝ)) μ - r μ| * |((Ψ : C(EmpSpace d, ℝ)) μ - r μ) + 2 * r μ|
      ≤ δ * (δ + 2 * ‖r‖) := mul_le_mul h1 h3 (abs_nonneg _) hδ0.le
    _ ≤ δ * (2 * ‖r‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    _ ≤ ε := hδε

/-! ### From cylinder tests to `Π`-a.e. inequalities -/

section AE

variable {Q : Measure (EmpSpace d)} [IsFiniteMeasure Q] {h : EmpSpace d → ℝ}

theorem integral_continuous_mul_nonneg (hh : Integrable h Q)
    (hΦ : ∀ Φ : EmpSpace d → ℝ, IsCylinder Φ → (∀ μ, 0 ≤ Φ μ) → 0 ≤ ∫ μ, Φ μ * h μ ∂Q)
    {g : C(EmpSpace d, ℝ)} (hg : ∀ μ, 0 ≤ g μ) : 0 ≤ ∫ μ, g μ * h μ ∂Q := by
  have hgi : Integrable (fun μ => g μ * h μ) Q :=
    hh.bdd_mul (c := ‖g‖) g.continuous.aestronglyMeasurable
      (ae_of_all _ fun μ => g.norm_coe_le_norm μ)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M : ℝ := ∫ μ, |h μ| ∂Q
  have hM : 0 ≤ M := integral_nonneg fun μ => abs_nonneg _
  obtain ⟨Φ, hΦc, hΦ0, hΦcont, hΦg⟩ := exists_cylinder_near hg (ε := ε / (M + 1)) (by positivity)
  have hΦB : ∀ μ, ‖Φ μ‖ ≤ ‖g‖ + ε / (M + 1) := fun μ => by
    rw [Real.norm_eq_abs]
    have := hΦg μ
    have h2 : |g μ| ≤ ‖g‖ := by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm μ
    have : |Φ μ| ≤ |Φ μ - g μ| + |g μ| := by
      have := abs_add_le (Φ μ - g μ) (g μ); rwa [sub_add_cancel] at this
    linarith
  have hΦi : Integrable (fun μ => Φ μ * h μ) Q :=
    hh.bdd_mul (c := ‖g‖ + ε / (M + 1)) hΦcont.aestronglyMeasurable (ae_of_all _ hΦB)
  have h1 := hΦ Φ hΦc hΦ0
  have h2 : |∫ μ, Φ μ * h μ ∂Q - ∫ μ, g μ * h μ ∂Q| ≤ ε / (M + 1) * M := by
    rw [← integral_sub hΦi hgi]
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun μ => abs_nonneg _)
      (hh.abs.const_mul _) (ae_of_all _ fun μ => ?_)
    dsimp only
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hΦg μ) (abs_nonneg _)
  have h3 : ε / (M + 1) * M ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have := le_abs_self (∫ μ, Φ μ * h μ ∂Q - ∫ μ, g μ * h μ ∂Q)
  linarith

theorem setIntegral_closed_nonneg (hh : Integrable h Q)
    (hΦ : ∀ Φ : EmpSpace d → ℝ, IsCylinder Φ → (∀ μ, 0 ≤ Φ μ) → 0 ≤ ∫ μ, Φ μ * h μ ∂Q)
    {F : Set (EmpSpace d)} (hF : IsClosed F) : 0 ≤ ∫ μ in F, h μ ∂Q := by
  have hlim : Tendsto (fun n => ∫ μ, ((hF.apprSeq n μ : ℝ≥0) : ℝ) * h μ ∂Q) atTop
      (𝓝 (∫ μ, ((F.indicator (fun _ => (1 : ℝ≥0)) μ : ℝ≥0) : ℝ) * h μ ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun μ => |h μ|)
      (fun n => ((NNReal.continuous_coe.comp (hF.apprSeq n).continuous).aestronglyMeasurable.mul
        hh.aestronglyMeasurable)) hh.abs (fun n => ae_of_all _ fun μ => ?_)
      (ae_of_all _ fun μ => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |((hF.apprSeq n μ : ℝ≥0) : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n μ
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (le_of_eq (one_mul _))
    · have h1 := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF) μ
      exact ((NNReal.continuous_coe.tendsto _).comp h1).mul_const _
  have hval : ∫ μ, ((F.indicator (fun _ => (1 : ℝ≥0)) μ : ℝ≥0) : ℝ) * h μ ∂Q =
      ∫ μ in F, h μ ∂Q := by
    rw [← integral_indicator hF.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    by_cases hμ : μ ∈ F
    · simp [hμ]
    · simp [hμ]
  rw [← hval]
  refine ge_of_tendsto' hlim fun n => ?_
  exact integral_continuous_mul_nonneg hh hΦ
    (g := ⟨fun μ => ((hF.apprSeq n μ : ℝ≥0) : ℝ),
      NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩) fun μ => NNReal.coe_nonneg _

/-- **Localization in `μ`**: nonnegative cylinder tests detect a.e. nonnegativity. -/
theorem ae_nonneg_of_cylinder (hh : Integrable h Q)
    (hΦ : ∀ Φ : EmpSpace d → ℝ, IsCylinder Φ → (∀ μ, 0 ≤ Φ μ) → 0 ≤ ∫ μ, Φ μ * h μ ∂Q) :
    0 ≤ᵐ[Q] h := by
  refine ae_nonneg_of_forall_setIntegral_nonneg hh fun A hA _ => ?_
  set ν : Measure (EmpSpace d) := Q.withDensity (fun μ => ENNReal.ofReal |h μ|) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hh.abs.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_isClosed_lt_add (μ := ν) (measure_ne_top ν A)
    (ENNReal.ofReal_pos.2 hε).ne'
  have hAF : ν (A \ F) < ENNReal.ofReal ε := by
    rw [measure_sdiff hFA hFc.measurableSet.nullMeasurableSet (measure_ne_top ν F)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hFA) (by rwa [add_comm])
  have hsplit : ∫ μ in A, h μ ∂Q = ∫ μ in F, h μ ∂Q + ∫ μ in A \ F, h μ ∂Q := by
    rw [← setIntegral_union disjoint_sdiff_right (hA.diff hFc.measurableSet)
      hh.integrableOn hh.integrableOn, union_sdiff_cancel hFA]
  have h1 := setIntegral_closed_nonneg hh hΦ hFc
  have h2 : -(∫ μ in A \ F, |h μ| ∂Q) ≤ ∫ μ in A \ F, h μ ∂Q := by
    have := abs_integral_le_integral_abs (μ := Q.restrict (A \ F)) (f := h)
    linarith [neg_abs_le (∫ μ in A \ F, h μ ∂Q)]
  have h3 : ∫ μ in A \ F, |h μ| ∂Q ≤ ε := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun μ => abs_nonneg _)
      hh.abs.aestronglyMeasurable.restrict]
    have e : ∫⁻ μ in A \ F, ENNReal.ofReal |h μ| ∂Q = ν (A \ F) := by
      rw [hν, withDensity_apply _ (hA.diff hFc.measurableSet)]
    rw [e]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hAF.le
  linarith

end AE

end RieszPoincare.Providers.SmoothCase.MBWeak
