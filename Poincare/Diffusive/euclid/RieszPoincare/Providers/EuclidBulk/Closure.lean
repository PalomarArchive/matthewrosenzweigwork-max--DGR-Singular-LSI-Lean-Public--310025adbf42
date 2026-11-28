import Tablet.ClosedPhysicalEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closure of the centered bulk inequality to the form domain

Source L2263–L2264 ("by closure on the form domain").  For a finite measure `P` and a measurable
set `G`, the centered functional `g ↦ ∫_G (g - (∫_G g)/P(G))²` is lower semicontinuous along
`L²`-convergent sequences (the mean is an `L²` inner product with `1_G`; Fatou on an a.e.
subsequence), so an inequality `≤ C ℰ(f)` on `C_c^∞` passes to `ClosedGradientGraph P`, whose
elements are by definition `L² × L²` limits of `C_c^∞` graphs.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.EuclidBulk

lemma Lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The centered square on `G` of an `L²` function is a nonnegative real lower integral. -/
lemma centered_eq_lintegral {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {G : Set α} (v : α → ℝ) (hv : MemLp v 2 P) (c : ℝ) :
    ENNReal.ofReal (∫ x in G, (v x - c) ^ 2 ∂P) = ∫⁻ x in G, ENNReal.ofReal ((v x - c) ^ 2) ∂P := by
  have hi : Integrable (fun x => (v x - c) ^ 2) P := (hv.sub (memLp_const c)).integrable_sq
  exact ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Filter.Eventually.of_forall fun x => sq_nonneg _)

/-- **Closure step** (L2263–L2264). -/
theorem centered_closure {d N : ℕ} (P : Measure (ParticleConfig d N)) [IsFiniteMeasure P]
    (G : Set (ParticleConfig d N)) (hG : MeasurableSet G) (C : ℝ) (hC : 0 ≤ C)
    (hcore : ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ X in G, (f X - (∫ Y in G, f Y ∂P) / P.real G) ^ 2 ∂P ≤ C * PhysicalEnergy P f)
    (p : Lp ℝ 2 P × Lp (ParticleConfig d N) 2 P) (hp : p ∈ ClosedGradientGraph P) :
    ∫ X in G, (p.1 X - (∫ Y in G, p.1 Y ∂P) / P.real G) ^ 2 ∂P ≤ C * ClosedPhysicalEnergy p := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have hu' : ∀ n, ∃ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∃ hf : MemLp f 2 P, ∃ hg : MemLp (EuclideanGradient f) 2 P,
        u n = (hf.toLp f, hg.toLp (EuclideanGradient f)) := hu
  choose f hf hfc hfm hgm hueq using hu'
  have hcoe1 : ∀ n, (u n).1 =ᵐ[P] f n := fun n => by
    rw [hueq n]; exact (hfm n).coeFn_toLp
  have hcoe2 : ∀ n, (u n).2 =ᵐ[P] EuclideanGradient (f n) := fun n => by
    rw [hueq n]; exact (hgm n).coeFn_toLp
  have hE : ∀ n, PhysicalEnergy P (f n) = ‖(u n).2‖ ^ 2 := fun n => by
    rw [Lp_norm_sq_eq_integral']
    unfold PhysicalEnergy
    refine integral_congr_ae ?_
    filter_upwards [hcoe2 n] with X hX
    rw [hX]
  -- the mean on `G` as an inner product
  have hμG : P G ≠ ⊤ := measure_ne_top _ _
  set ind : Lp ℝ 2 P := indicatorConstLp 2 hG hμG (1 : ℝ)
  have hmean : ∀ v : Lp ℝ 2 P, ∫ x in G, v x ∂P = inner ℝ ind v := fun v =>
    (L2.inner_indicatorConstLp_one hG hμG v).symm
  set mean : Lp ℝ 2 P → ℝ := fun v => (inner ℝ ind v) / P.real G
  have hmean_cont : Continuous mean := (continuous_const.inner continuous_id).div_const _
  have hq1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hc : Tendsto (fun n => mean (u n).1) atTop (𝓝 (mean p.1)) :=
    (hmean_cont.tendsto p.1).comp hq1
  have hE2 : Tendsto (fun n => C * ‖(u n).2‖ ^ 2) atTop (𝓝 (C * ‖p.2‖ ^ 2)) :=
    ((((continuous_norm.comp continuous_snd).pow 2).const_mul C).tendsto p).comp hlim
  -- the core inequality for the `L²` representatives
  have hle : ∀ n, ∫⁻ x in G, ENNReal.ofReal (((u n).1 x - mean (u n).1) ^ 2) ∂P ≤
      ENNReal.ofReal (C * ‖(u n).2‖ ^ 2) := by
    intro n
    have h := hcore (f n) (hf n) (hfc n)
    rw [hE n] at h
    have hint : ∫ Y in G, f n Y ∂P = ∫ Y in G, (u n).1 Y ∂P :=
      integral_congr_ae (ae_restrict_of_ae ((hcoe1 n).mono fun X hX => hX.symm))
    rw [hint, hmean] at h
    rw [← centered_eq_lintegral _ (Lp.memLp _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h)
    refine integral_congr_ae (ae_restrict_of_ae ((hcoe1 n).mono fun X hX => ?_))
    simp only [mean]
    rw [hX]
  -- Fatou along an a.e. convergent subsequence
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hq1).exists_seq_tendsto_ae
  have hmeas : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (((u (ns k)).1 x -
      mean (u (ns k)).1) ^ 2)) (P.restrict G) := fun k =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((Lp.aestronglyMeasurable (u (ns k)).1).aemeasurable.sub aemeasurable_const).pow_const
        2).restrict)
  have hfatou : ∫⁻ x in G, ENNReal.ofReal ((p.1 x - mean p.1) ^ 2) ∂P ≤
      ENNReal.ofReal (C * ‖p.2‖ ^ 2) := by
    calc ∫⁻ x in G, ENNReal.ofReal ((p.1 x - mean p.1) ^ 2) ∂P
        = ∫⁻ x in G, liminf (fun k => ENNReal.ofReal (((u (ns k)).1 x -
            mean (u (ns k)).1) ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hae] with x hx
          refine (ENNReal.tendsto_ofReal (((hx.sub ((hc.comp hns.tendsto_atTop))).pow 2))).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x in G, ENNReal.ofReal (((u (ns k)).1 x -
            mean (u (ns k)).1) ^ 2) ∂P) atTop := lintegral_liminf_le' hmeas
      _ ≤ liminf (fun k => ENNReal.ofReal (C * ‖(u (ns k)).2‖ ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => hle (ns k))
      _ = ENNReal.ofReal (C * ‖p.2‖ ^ 2) :=
          (ENNReal.tendsto_ofReal (hE2.comp hns.tendsto_atTop)).liminf_eq
  have hpos : 0 ≤ C * ‖p.2‖ ^ 2 := by positivity
  rw [hmean]
  change ∫ X in G, (p.1 X - mean p.1) ^ 2 ∂P ≤ C * ClosedPhysicalEnergy p
  rw [ClosedPhysicalEnergy]
  rw [← centered_eq_lintegral _ (Lp.memLp _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp hfatou

end RieszPoincare.Providers.EuclidBulk
