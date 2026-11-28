import RieszPoincare.Providers.WholeTail.Kraichnan.FiniteCutoff

/-!
# Integrated finite-cutoff bound and removal of the frequency cutoff
(`prop:whole-tail#frequency-cutoff-removal`)

`finiteCutoff_bound`: for `β > 0` and every `M ≥ 1`,
`∫⁻ (βbc/N) f² closePairSum ≤ Bnd + (βb/N) s(n+s+2) E[Err_M]`.
`tendsto_integral_errM`: `E[Err_{k+1}] → 0` (dominated convergence; dominator `f²|z|^{-t}`,
`P`-integrable since `t < d`).  `weightedForce_bound`: the limit `∫⁻ (βbc/N) f² closePairSum ≤ Bnd`.

Proof-route deviation (recorded): the source removes the cutoff by dominated convergence of all
summed second-derivative terms with dominator `C_f(|z|^{-s-2}+|z|^{-s-1})`, which needs the
`β > 0` collision cutoff.  Here the pair lower bound is proved at finite cutoff with an explicit
high-frequency error `C_q|z|^{-s-2}E_M(z) ≤ C|z|^{-t}`, so only `|z|^{-t}` (`t < d`) must be
`P`-integrable; that uses only the bounded density, not the collision cutoff.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma softmaxWeight_le_one (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) (i : Fin N) :
    softmaxWeight a R i ≤ 1 := by
  rw [← sum_softmaxWeight hN a R]
  exact Finset.single_le_sum (f := fun j => softmaxWeight a R j)
    (fun j _ => (softmaxWeight_pos hN a R j).le) (Finset.mem_univ i)

lemma rpow_mul_mM_le (hn : 1 ≤ n) {s t ξ : ℝ} (hξ : ξ = 2 + s - t) (hξ0 : 0 < ξ) (hξ2 : ξ < 2)
    (hs : 0 < s) (M : ℝ) (z : E n) :
    ‖z‖ ^ (-s - 2) * mM n ξ M z ≤ (n + 1) / n * cxi n ξ * ‖z‖ ^ (-t) := by
  have hc : 0 ≤ (n + 1) / n * cxi n ξ := by
    have := (cxi_pos hn hξ0 hξ2).le; positivity
  rcases eq_or_ne z 0 with hz | hz
  · subst hz
    rw [norm_zero, Real.zero_rpow (by linarith), zero_mul]
    positivity
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc ‖z‖ ^ (-s - 2) * mM n ξ M z ≤ ‖z‖ ^ (-s - 2) * ((n + 1) / n * cxi n ξ * ‖z‖ ^ ξ) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_pos_of_pos hzp _).le
    _ = (n + 1) / n * cxi n ξ * (‖z‖ ^ (-s - 2) * ‖z‖ ^ ξ) := by ring
    _ = _ := by rw [← Real.rpow_add hzp, hξ]; ring_nf

/-- The dominator of `Err_M`. -/
noncomputable def errDom (n N : ℕ) (ξ t : ℝ) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) : ℝ :=
  ∑ i, ∑ j, if i < j then 2 * ((n + 1) / n * cxi n ξ) *
    (f X ^ 2 * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t)) else 0

lemma integrable_errDom (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 1 V) {f : ParticleConfig (n + 1) N → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (ξ : ℝ) {t : ℝ}
    (ht : t < ((n + 1 : ℕ) : ℝ)) :
    Integrable (errDom n N ξ t f) (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hcs : HasCompactSupport (fun X => f X ^ 2) :=
      hfc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
    have hI := integrable_gibbs_mul_rpow (n := n) (N := N) hN hs hc hV (g := fun X => f X ^ 2)
      (hf.pow 2) hcs (i := i) (j := j) (ne_of_lt hij) (t := t) ht
    exact hI.const_mul _
  · simp only [hij, if_false]; exact integrable_zero _ _ _

lemma measurable_errM (hN : 0 < N) {f : ParticleConfig (n + 1) N → ℝ} (hf : Continuous f)
    (ξ s M a : ℝ) : Measurable (errM n N ξ s M a f) := by
  unfold errM
  refine (hf.pow 2).measurable.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hz : Continuous fun X : ParticleConfig (n + 1) N =>
        ParticlePosition X i - ParticlePosition X j :=
      (posCLM (n + 1) N i).continuous.sub (posCLM (n + 1) N j).continuous
    exact ((contDiff_softmaxWeight hN a i).continuous.add
      (contDiff_softmaxWeight hN a j).continuous).measurable.mul
      ((hz.norm.measurable.pow_const _).mul ((measurable_mM ξ M).comp hz.measurable))
  · simp only [hij, if_false]; exact measurable_const

lemma abs_errM_le (hN : 0 < N) (hn : 1 ≤ n) {s t ξ : ℝ} (hξ : ξ = 2 + s - t) (hξ0 : 0 < ξ)
    (hξ2 : ξ < 2) (hs : 0 < s) (M a : ℝ) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) : ‖errM n N ξ s M a f X‖ ≤ errDom n N ξ t f X := by
  have h0 : 0 ≤ errM n N ξ s M a f X := by
    unfold errM
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    split_ifs
    · have := (softmaxWeight_pos hN a (radii X) i).le
      have := (softmaxWeight_pos hN a (radii X) j).le
      have := mM_nonneg hn hξ0 hξ2 M (ParticlePosition X i - ParticlePosition X j)
      positivity
    · exact le_rfl
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  unfold errM errDom
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · have hp : softmaxWeight a (radii X) i + softmaxWeight a (radii X) j ≤ 2 := by
      linarith [softmaxWeight_le_one hN a (radii X) i, softmaxWeight_le_one hN a (radii X) j]
    have hp0 : 0 ≤ softmaxWeight a (radii X) i + softmaxWeight a (radii X) j := by
      linarith [(softmaxWeight_pos hN a (radii X) i).le, (softmaxWeight_pos hN a (radii X) j).le]
    have hr := rpow_mul_mM_le hn hξ hξ0 hξ2 hs M (ParticlePosition X i - ParticlePosition X j)
    have hr0 : 0 ≤ ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
        mM n ξ M (ParticlePosition X i - ParticlePosition X j) :=
      mul_nonneg (by positivity) (mM_nonneg hn hξ0 hξ2 M _)
    have hf2 := sq_nonneg (f X)
    calc f X ^ 2 * ((softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) *
          (‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
            mM n ξ M (ParticlePosition X i - ParticlePosition X j)))
        ≤ f X ^ 2 * (2 * ((n + 1) / n * cxi n ξ *
            ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t))) := by gcongr
      _ = _ := by ring
  · simp

/-- **`E[Err_{k+1}] → 0`.** -/
theorem tendsto_integral_errM (hN : 0 < N) (hn : 1 ≤ n) {s t ξ coupling : ℝ}
    (hξ : ξ = 2 + s - t) (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hs : 0 < s) (hc : 0 ≤ coupling)
    (ht : t < ((n + 1 : ℕ) : ℝ)) {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 1 V)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (a : ℝ) :
    Tendsto (fun k : ℕ => ∫ X, errM n N ξ s ((k : ℝ) + 1) a f X
      ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)) atTop (𝓝 0) := by
  have hR : Tendsto (fun k : ℕ => tailR n ξ ((k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_tailR hξ0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hm : ∀ z : E n, Tendsto (fun k : ℕ => mM n ξ ((k : ℝ) + 1) z) atTop (𝓝 0) := fun z =>
    squeeze_zero (fun k => mM_nonneg hn hξ0 hξ2 _ z) (fun k => min_le_left _ _)
      (by simpa using hR.const_mul 2)
  have := tendsto_integral_of_dominated_convergence (errDom n N ξ t f)
    (F := fun k : ℕ => errM n N ξ s ((k : ℝ) + 1) a f) (f := fun _ => 0)
    (fun k => (measurable_errM hN hf ξ s _ a).aestronglyMeasurable)
    (integrable_errDom hN hs hc hV hf hfc ξ ht)
    (fun k => Eventually.of_forall fun X => abs_errM_le hN hn hξ hξ0 hξ2 hs _ a f X)
    (Eventually.of_forall fun X => by
      have hT : Tendsto (fun k : ℕ => errM n N ξ s ((k : ℝ) + 1) a f X) atTop
          (𝓝 (f X ^ 2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then
            (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) *
              (‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) * 0) else 0)) := by
        unfold errM
        refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
        by_cases hij : i < j
        · simp only [hij, if_true]
          exact ((hm _).const_mul _).const_mul _
        · simp only [hij, if_false]; exact tendsto_const_nhds
      simpa using hT)
  simpa using this

end RieszPoincare.WholeTail.Kraichnan
