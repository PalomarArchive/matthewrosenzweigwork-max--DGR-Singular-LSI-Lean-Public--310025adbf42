import RieszPoincare.Providers.WholeMain.Interfaces
import RieszPoincare.Providers.EuclidBulk.Reduction
import RieszPoincare.Providers.EuclidMacro.Statement
import RieszPoincare.Providers.EuclidMacro.QBounds
import RieszPoincare.Providers.EuclidMacro.WellBounds

set_option autoImplicit false

/-!
# Basic facts for `sec:closeeu#failing-test-reduction`

* the reference-law bridge `bulkLaw (Z_V⁻¹e^{-V}) = wholeLaw V`;
* relabel invariance of `G_N = bulkGood`;
* normalization (`P` is a probability measure) for wells of the centred class;
* the normalized centred test `v = Var(f)^{-1/2}(f − E f)`;
* the centering calculation of `sec:reduction` (L297–L303), carrier-generic.

The centering calculation follows the audited torus provider
`frozen/torus/.../SmoothCase/Centering.lean` (re-proved here on the Euclidean carrier).
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain

variable {d : ℕ}

/-! ### Reference-law bridge -/

theorem refLaw_refDensity (V : OneParticle d → ℝ) :
    refLaw (EuclidMacro.refDensity V) = ReferenceLaw V (fun _ => 1) := by
  unfold refLaw ReferenceLaw ReferencePartition EuclidMacro.refDensity
  congr 1; funext x; congr 1
  simp only [neg_zero, Real.exp_zero, mul_one, one_mul]
  rw [integral_const_mul]
  set Z := ∫ y, Real.exp (-V y)
  rcases eq_or_ne Z 0 with hZ | hZ
  · simp [hZ]
  · rw [inv_mul_cancel₀ hZ, inv_one, one_mul]

theorem bulkLaw_refDensity (N : ℕ) (s b β : ℝ) (V : OneParticle d → ℝ) :
    bulkLaw d N s b β (EuclidMacro.refDensity V) = wholeLaw d N s b β V := by
  simp only [bulkLaw, wholeLaw, refLaw_refDensity]

/-! ### Relabeling -/

theorem particlePosition_relabel {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N)
    (i : Fin N) : ParticlePosition (relabel σ X) i = ParticlePosition X (σ i) := by
  ext k; simp [ParticlePosition, relabel]

theorem cellCount_relabel {N : ℕ} (σ : Equiv.Perm (Fin N)) (j : ℕ) (κ : Fin d → ℤ)
    (X : ParticleConfig d N) : cellCount j κ (relabel σ X) = cellCount j κ X := by
  classical
  unfold cellCount
  simp only [particlePosition_relabel, Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if dyadicIndex j (ParticlePosition X i) = κ then 1 else 0)

theorem relabel_mem_bulkGood {N : ℕ} (s K u : ℝ) (M : ℕ) (σ : Equiv.Perm (Fin N))
    (X : ParticleConfig d N) :
    relabel σ X ∈ bulkGood d s K u M N ↔ X ∈ bulkGood d s K u M N := by
  simp only [bulkGood, BulkAdmissible, Set.mem_ofPred_eq, cellCount_relabel,
    particlePosition_relabel]
  refine and_congr Iff.rfl ⟨fun h i => ?_, fun h i => h (σ i)⟩
  simpa using h (σ.symm i)

/-! ### Normalization -/

/-- Wells of the centred class have integrable `e^{-V}`. -/
theorem integrable_exp_neg_of_class {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) {V : OneParticle d → ℝ} (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) :
    Integrable fun x => Real.exp (-V x) := by
  obtain ⟨h1, h2, h3⟩ := hV
  refine EuclidMacro.integrable_exp_neg (K := C₀ + Lam) h1.continuous hlam fun y => ?_
  have := EuclidMacro.ray_lower_bound h1 hlam.le hLam.le hC₀ h2 h3 y
  rw [h0] at this
  linarith

theorem isProbabilityMeasure_wholeLaw {lam Lam C₀ : ℝ} (hd : 0 < d) {N : ℕ} {s b β : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β) (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    {V : OneParticle d → ℝ} (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) :
    IsProbabilityMeasure (wholeLaw d N s b β V) :=
  (Norm.gibbsLaw_isProbability hd hs (by positivity) V
    (integrable_exp_neg_of_class hlam hLam hC₀ hV h0)).1

theorem integrable_of_contDiff_compact {N : ℕ} {P : Measure (ParticleConfig d N)}
    [IsFiniteMeasure P] {f : ParticleConfig d N → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable f P := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-! ### The normalized centred test -/

/-- `v = a (f − c)`. -/
noncomputable def affineTest {N : ℕ} (f : ParticleConfig d N → ℝ) (a c : ℝ)
    (X : ParticleConfig d N) : ℝ := a * (f X - c)

theorem contDiff_affineTest {N : ℕ} {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f)
    (a c : ℝ) : ContDiff ℝ ∞ (affineTest f a c) :=
  contDiff_const.mul (hf.sub contDiff_const)

theorem gradient_affineTest {N : ℕ} {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f)
    (a c : ℝ) (X : ParticleConfig d N) :
    gradient (affineTest f a c) X = a • gradient f X := by
  have hd : DifferentiableAt ℝ (fun Y => f Y - c) X :=
    ((hf.sub contDiff_const).differentiable (by simp)) X
  have e : fderiv ℝ (affineTest f a c) X = a • fderiv ℝ f X := by
    show fderiv ℝ (fun Y => a * (f Y - c)) X = _
    rw [fderiv_const_mul hd, fderiv_sub_const]
  simp only [gradient, e, map_smul]

theorem physicalEnergy_affineTest {N : ℕ} (P : Measure (ParticleConfig d N))
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (a c : ℝ) :
    PhysicalEnergy P (affineTest f a c) = a ^ 2 * PhysicalEnergy P f := by
  unfold PhysicalEnergy EuclideanGradient
  simp_rw [gradient_affineTest hf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul]

theorem integrable_affineTest {N : ℕ} {P : Measure (ParticleConfig d N)} [IsFiniteMeasure P]
    {f : ParticleConfig d N → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (a c : ℝ) :
    Integrable (affineTest f a c) P ∧ Integrable (fun X => affineTest f a c X ^ 2) P := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hb : ∀ X, ‖affineTest f a c X‖ ≤ |a| * (C + |c|) := by
    intro X
    rw [affineTest, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    have := hC X
    rw [Real.norm_eq_abs] at this
    calc |f X - c| ≤ |f X| + |c| := abs_sub _ _
      _ ≤ C + |c| := by linarith
  have hm : Continuous (affineTest f a c) := continuous_const.mul (hf.sub continuous_const)
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb),
    Integrable.of_bound (hm.pow 2).aestronglyMeasurable ((|a| * (C + |c|)) ^ 2)
      (ae_of_all _ fun X => ?_)⟩
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb X) 2

/-- Properties of `v = Var(f)^{-1/2}(f − E f)`. -/
theorem affineTest_props {N : ℕ} {P : Measure (ParticleConfig d N)} [IsProbabilityMeasure P]
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hV : 0 < variance f P) :
    ∫ X, affineTest f (Real.sqrt (variance f P))⁻¹ (∫ Y, f Y ∂P) X ∂P = 0 ∧
    ∫ X, affineTest f (Real.sqrt (variance f P))⁻¹ (∫ Y, f Y ∂P) X ^ 2 ∂P = 1 ∧
    PhysicalEnergy P (affineTest f (Real.sqrt (variance f P))⁻¹ (∫ Y, f Y ∂P)) =
      PhysicalEnergy P f / variance f P := by
  have hfi : Integrable f P := integrable_of_contDiff_compact hf.continuous hfc
  set m := ∫ Y, f Y ∂P
  set V := variance f P
  have hVeq : V = ∫ X, (f X - m) ^ 2 ∂P :=
    variance_eq_integral hf.continuous.measurable.aemeasurable
  have hsV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  refine ⟨?_, ?_, ?_⟩
  · simp only [affineTest]
    rw [integral_const_mul, integral_sub hfi (integrable_const _), integral_const]
    simp [m]
  · simp only [affineTest, mul_pow]
    rw [integral_const_mul, ← hVeq, inv_pow, hsV, inv_mul_cancel₀ hV.ne']
  · rw [physicalEnergy_affineTest P hf, inv_pow, hsV]
    ring

/-! ### The centering calculation (`sec:reduction#centering-calculation`, L297–L303) -/

section Centering

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cauchy–Schwarz on a set: `(∫_A v)² ≤ μ(A) ∫_A v²`. -/
theorem sq_setIntegral_le {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} {v : Ω → ℝ}
    (hv : Integrable v μ) (hv2 : Integrable (fun x => v x ^ 2) μ) :
    (∫ x in A, v x ∂μ) ^ 2 ≤ μ.real A * ∫ x in A, v x ^ 2 ∂μ := by
  set S := ∫ x in A, v x ∂μ
  set T := ∫ x in A, v x ^ 2 ∂μ
  set m := μ.real A
  have key : ∀ t : ℝ, 0 ≤ m * (t * t) + (-2 * S) * t + T := by
    intro t
    have h0 : 0 ≤ ∫ x in A, (v x - t) ^ 2 ∂μ := setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun x => sq_nonneg _)
    have e : ∫ x in A, (v x - t) ^ 2 ∂μ = T - 2 * t * S + t ^ 2 * m := by
      have h1 : (fun x => (v x - t) ^ 2) = fun x => (v x ^ 2 - 2 * t * v x) + t ^ 2 := by
        funext x; ring
      have hi : Integrable (fun x => v x ^ 2 - 2 * t * v x) (μ.restrict A) :=
        hv2.restrict.sub (hv.restrict.const_mul (2 * t))
      rw [h1, integral_add hi (integrable_const _),
        integral_sub hv2.restrict (hv.restrict.const_mul (2 * t)), integral_const_mul,
        setIntegral_const, smul_eq_mul]
      ring
    rw [e] at h0
    nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- **Centering calculation**: for `E v = 0`, `E v² = 1`, `p = μ(G) > 0`,
`E[v² 1_G] ≤ ∫_G |v − E[v|G]|² + (1−p)/p`. -/
theorem setIntegral_sq_le_centered {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Set Ω}
    (hG : MeasurableSet G) {v : Ω → ℝ} (hv : Integrable v μ)
    (hv2 : Integrable (fun x => v x ^ 2) μ) (hv0 : ∫ x, v x ∂μ = 0)
    (hv1 : ∫ x, v x ^ 2 ∂μ = 1) (hp : 0 < μ.real G) :
    ∫ x in G, v x ^ 2 ∂μ ≤
      ∫ x in G, (v x - (∫ y in G, v y ∂μ) / μ.real G) ^ 2 ∂μ + (1 - μ.real G) / μ.real G := by
  set p := μ.real G
  set S := ∫ y in G, v y ∂μ
  set T := ∫ x in G, v x ^ 2 ∂μ
  set c := S / p
  have e : ∫ x in G, (v x - c) ^ 2 ∂μ = T - S ^ 2 / p := by
    have h1 : (fun x => (v x - c) ^ 2) = fun x => (v x ^ 2 - 2 * c * v x) + c ^ 2 := by
      funext x; ring
    have hi : Integrable (fun x => v x ^ 2 - 2 * c * v x) (μ.restrict G) :=
      hv2.restrict.sub (hv.restrict.const_mul (2 * c))
    rw [h1, integral_add hi (integrable_const _),
      integral_sub hv2.restrict (hv.restrict.const_mul (2 * c)), integral_const_mul,
      setIntegral_const, smul_eq_mul]
    simp only [c]
    field_simp
    ring
  have hS : S = -∫ x in Gᶜ, v x ∂μ := by
    have := integral_add_compl hG hv
    rw [hv0] at this
    linarith
  have hcs := sq_setIntegral_le (A := Gᶜ) hv hv2
  have hcompl : μ.real Gᶜ = 1 - p := by
    rw [measureReal_compl hG]
    simp [p]
  have ha1 : ∫ x in Gᶜ, v x ^ 2 ∂μ ≤ 1 := by
    rw [← hv1]
    exact setIntegral_le_integral hv2 (ae_of_all _ fun x => sq_nonneg _)
  have hp1 : p ≤ 1 := measureReal_le_one
  have hS2 : S ^ 2 ≤ 1 - p := by
    rw [hS, neg_sq, ← hcompl]
    calc _ ≤ μ.real Gᶜ * ∫ x in Gᶜ, v x ^ 2 ∂μ := hcs
      _ ≤ μ.real Gᶜ * 1 := by
          apply mul_le_mul_of_nonneg_left ha1
          rw [hcompl]; linarith
      _ = μ.real Gᶜ := mul_one _
  rw [e]
  have : S ^ 2 / p ≤ (1 - p) / p := div_le_div_of_nonneg_right hS2 hp.le
  linarith

end Centering

/-- The centred integral of `v = a(f − c)` on `G` is `a²` times that of `f`. -/
theorem setIntegral_centered_affine {N : ℕ} {P : Measure (ParticleConfig d N)}
    [IsFiniteMeasure P] {G : Set (ParticleConfig d N)} {f : ParticleConfig d N → ℝ}
    (hfi : Integrable f P) (a c : ℝ) (hp : 0 < P.real G) :
    ∫ X in G, (affineTest f a c X - (∫ Y in G, affineTest f a c Y ∂P) / P.real G) ^ 2 ∂P =
      a ^ 2 * ∫ X in G, (f X - (∫ Y in G, f Y ∂P) / P.real G) ^ 2 ∂P := by
  have hm : ∫ Y in G, affineTest f a c Y ∂P = a * ((∫ Y in G, f Y ∂P) - c * P.real G) := by
    simp only [affineTest]
    rw [integral_const_mul, integral_sub hfi.restrict (integrable_const _), setIntegral_const,
      smul_eq_mul]
    ring
  rw [hm, ← integral_const_mul]
  congr 1; funext X
  simp only [affineTest]
  field_simp
  ring

end RieszPoincare.Providers.WholeFTR
