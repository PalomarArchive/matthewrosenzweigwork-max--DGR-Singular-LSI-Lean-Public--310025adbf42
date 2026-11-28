import RieszPoincare.Providers.WholeTail.WeightedForceProof
import RieszPoincare.Providers.WholeTail.WholeTailReduction
import RieszPoincare.Providers.WholeTail.WholeTailStatement
import Tablet.ClosedPhysicalEnergy

/-!
# `prop:whole-tail` on the closed form domain

Source: §4.2, L2248–L2251 (`prop:whole-tail#form-domain-closure`).  The core estimate
`wholeTailCore` (tests in `C_c^∞`) is extended to `q ∈ ClosedGradientGraph P` by graph-norm
approximation (`ClosedGradientGraph P` is by definition the `L² × L²` closure of the
`C_c^∞` graph), an a.e.-convergent subsequence, and Fatou's lemma.

Proof-route note: the Lean form domain is the closure of the `C_c^∞` graph itself, so the
source's ball-cutoff step (smooth finite-energy tests → `C_c^∞`) is not needed; and all three
conclusions are extended by Fatou directly (the source extends the first and derives the
other two pointwise).
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.WholeTail.Closed

open RieszPoincare.WholeTail

/-- In `L²` of an inner-product-space-valued function, `‖u‖² = ∫ ‖u x‖²`. -/
lemma Lp_norm_sq_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Real-valued version: `‖u‖² = ∫ u x ^ 2`. -/
lemma Lp_real_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [Lp_norm_sq_eq_integral]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- Fatou / lower semicontinuity of `g ↦ ∫⁻ (g² w)⁺` along `L²`-convergent sequences. -/
lemma lintegral_sq_mul_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → Lp ℝ 2 μ} {g₀ : Lp ℝ 2 μ} (hg : Tendsto g atTop (𝓝 g₀))
    {w : α → ℝ} (hw : Measurable w) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hle : ∀ n, ∫⁻ x, ENNReal.ofReal (g n x ^ 2 * w x) ∂μ ≤ ENNReal.ofReal (c n)) :
    ∫⁻ x, ENNReal.ofReal (g₀ x ^ 2 * w x) ∂μ ≤ ENNReal.ofReal c₀ := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hmeas : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (g (ns k) x ^ 2 * w x)) μ :=
    fun k => ENNReal.measurable_ofReal.comp_aemeasurable
      (((Lp.aestronglyMeasurable (g (ns k))).aemeasurable.pow_const 2).mul hw.aemeasurable)
  calc ∫⁻ x, ENNReal.ofReal (g₀ x ^ 2 * w x) ∂μ
      = ∫⁻ x, liminf (fun k => ENNReal.ofReal (g (ns k) x ^ 2 * w x)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        exact (ENNReal.tendsto_ofReal ((hx.pow 2).mul_const (w x))).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (g (ns k) x ^ 2 * w x) ∂μ) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ liminf (fun k => ENNReal.ofReal (c (ns k))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => hle (ns k))
    _ = ENNReal.ofReal c₀ :=
        (ENNReal.tendsto_ofReal (hc.comp hns.tendsto_atTop)).liminf_eq

/-- Extension of a weighted `C_c^∞` estimate to the closed form domain, for any measurable
weight `w` and any right side continuous in `(E[f²], energy)`. -/
lemma lintegral_le_of_mem_closedGradientGraph {d N : ℕ} {P : Measure (ParticleConfig d N)}
    {w : ParticleConfig d N → ℝ} (hw : Measurable w) (F : ℝ → ℝ → ℝ)
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hcore : ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫⁻ X, ENNReal.ofReal (f X ^ 2 * w X) ∂P ≤
        ENNReal.ofReal (F (∫ X, f X ^ 2 ∂P) (PhysicalEnergy P f)))
    {q : Lp ℝ 2 P × Lp (ParticleConfig d N) 2 P} (hq : q ∈ ClosedGradientGraph P) :
    ∫⁻ X, ENNReal.ofReal (q.1 X ^ 2 * w X) ∂P ≤
      ENNReal.ofReal (F (∫ X, q.1 X ^ 2 ∂P) (ClosedPhysicalEnergy q)) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hq
  have hu' : ∀ n, ∃ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∃ hf : MemLp f 2 P, ∃ hg : MemLp (EuclideanGradient f) 2 P,
        u n = (hf.toLp f, hg.toLp (EuclideanGradient f)) := hu
  choose f hf hfc hfm hgm hueq using hu'
  have hcoe1 : ∀ n, (u n).1 =ᵐ[P] f n := fun n => by
    rw [hueq n]; exact (hfm n).coeFn_toLp
  have hcoe2 : ∀ n, (u n).2 =ᵐ[P] EuclideanGradient (f n) := fun n => by
    rw [hueq n]; exact (hgm n).coeFn_toLp
  have hI : ∀ n, ∫ X, f n X ^ 2 ∂P = ‖(u n).1‖ ^ 2 := fun n => by
    rw [Lp_real_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hcoe1 n] with X hX
    rw [hX]
  have hE : ∀ n, PhysicalEnergy P (f n) = ‖(u n).2‖ ^ 2 := fun n => by
    rw [Lp_norm_sq_eq_integral]
    unfold PhysicalEnergy
    refine integral_congr_ae ?_
    filter_upwards [hcoe2 n] with X hX
    rw [hX]
  have hle : ∀ n, ∫⁻ X, ENNReal.ofReal ((u n).1 X ^ 2 * w X) ∂P ≤
      ENNReal.ofReal (F (‖(u n).1‖ ^ 2) (‖(u n).2‖ ^ 2)) := fun n => by
    have h := hcore (f n) (hf n) (hfc n)
    rw [hI n, hE n] at h
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [hcoe1 n] with X hX
    rw [hX]
  have hq1 : Tendsto (fun n => (u n).1) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hlim
  have hcont : Continuous fun p : Lp ℝ 2 P × Lp (ParticleConfig d N) 2 P =>
      F (‖p.1‖ ^ 2) (‖p.2‖ ^ 2) :=
    hF.comp (((continuous_norm.comp continuous_fst).pow 2).prodMk
      ((continuous_norm.comp continuous_snd).pow 2))
  have hc : Tendsto (fun n => F (‖(u n).1‖ ^ 2) (‖(u n).2‖ ^ 2)) atTop
      (𝓝 (F (‖q.1‖ ^ 2) (‖q.2‖ ^ 2))) :=
    (hcont.tendsto q).comp hlim
  rw [← Lp_real_norm_sq_eq_integral]
  exact lintegral_sq_mul_le_of_tendsto hq1 hw hc hle

/-- **`prop:whole-tail`** (source reading `WholeTail`, closed form domain). -/
theorem wholeTail : WholeTail := by
  intro d s b B lam C₀ Λ hp
  obtain ⟨a, C, ha, H⟩ := wholeTailCore d s b B lam C₀ Λ hp
  refine ⟨a, C, ha, ?_⟩
  intro N hN β hβ0 hβB V hV
  dsimp only
  intro q hq
  have hN0 : 0 < N := by omega
  have Hf : ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → _ :=
    fun f hf hfc => H N hN β hβ0 hβB V hV f hf hfc
  dsimp only at Hf
  refine ⟨?_, ?_, ?_⟩
  · exact lintegral_le_of_mem_closedGradientGraph (continuous_softmaxMean hN0 a).measurable
      (fun I E => C * (I + E)) (by fun_prop) (fun f hf hfc => (Hf f hf hfc).1) hq
  · exact lintegral_le_of_mem_closedGradientGraph
      (Real.measurable_log.comp ((contDiff_softmaxNorm a).continuous.measurable.div_const _))
      (fun I E => a * (C * (I + E))) (by fun_prop) (fun f hf hfc => (Hf f hf hfc).2.1) hq
  · exact lintegral_le_of_mem_closedGradientGraph
      (Measurable.iSup fun i => (contDiff_radius i).continuous.measurable)
      (fun I E => C * (I + E) + a⁻¹ * Real.log N * I) (by fun_prop)
      (fun f hf hfc => (Hf f hf hfc).2.2) hq

end RieszPoincare.Providers.WholeTail.Closed
