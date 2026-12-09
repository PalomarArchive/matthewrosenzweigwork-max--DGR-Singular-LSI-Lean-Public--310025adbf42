module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Core
public import UniformLSI.Lib.SmoothTransfer.Cas

/-!
# The smooth-test bound

For the Fejér kernels `K_n` the channel bound holds with defect `≤ D_K √(...)` (`Lipschitz`
constant `L_K`); letting `n → ∞` (`K_n → K` pointwise, uniformly bounded) gives, for every
smooth test `f`,
`Ent_P(f²) ≤ (1+η) A 𝓔_P(f) + (D + D_K √((1+η) A β/2 · (1 + (1+η⁻¹) A β L_K²/2))) P(f²)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexOrder

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState UniformLSI.Lib.LSI
open UniformLSI.Lib.CondPI UniformLSI.Lib.Gibbs

variable {d N : ℕ}

/-- **The bound for `K_n`.** -/
theorem smooth_transfer_fejer (hN : 0 < N) {S K : Torus d → ℝ} (hSm : Measurable S)
    (hS0 : ∀ x, 0 ≤ S x) (hKc : Continuous K)
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
    {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) {η : ℝ} (hη : 0 < η)
    (hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β q r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β q r))
    (n : ℕ) [hP : IsProbabilityMeasure (repLaw (fun z => S z + kfej n K z) β q)]
    (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    entR (repLaw (fun z => S z + kfej n K z) β q) (fun X => f X ^ 2) ≤
      (1 + η) * A * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (fun z => S z + kfej n K z) β q +
        (D + fourierDefect K * Real.sqrt ((1 + η) * A * β / 2 *
          (1 + (1 + η⁻¹) * A * β * fourierLip K ^ 2 / 2))) *
          ∫ X, f X ^ 2 ∂repLaw (fun z => S z + kfej n K z) β q := by
  set ι := ↥(fset n K)
  have hQn : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S (kfej n K) β q r)] (u : Config d N → ℝ)
      (hu : IsSmoothTest u),
      entropyExt (tiltLaw S (kfej n K) β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S (kfej n K) β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S (kfej n K) β q r) := by
    intro r _ hT u hu
    have heq : tiltLaw S (kfej n K) β q r = tiltLaw S K β q (rprime n r) := by
      unfold tiltLaw tiltRef
      simp_rw [convMeas_kfej n r hKc]
    have := isProbabilityMeasure_rprime n r
    revert hT
    rw [heq]
    intro hT
    exact hQ (rprime n r) u hu
  have hK : ∀ x x', kfej n K (x - x') = fw n (0 : Fin d → ℤ) * fcoef K 0 +
      ∑ j : ι, fw n j.1 * fcoef K j.1 * cas j.1 x * cas j.1 x' := fun x x' => by
    rw [kfej_sub_eq hKc hKF, Finset.sum_coe_sort (fset n K)
      (fun m => fw n m * fcoef K m * cas m x * cas m x')]
  have hs : ∀ j : ι, IsSmoothTest (featSum (N := N) (fun j : ι => cas j.1) j) := fun j =>
    isSmoothTest_casSum j.1
  have hL : ∀ X v, ∑ j : ι, fw n j.1 * fcoef K j.1 *
      inner ℝ (labeledGradient _ (hs j) X) v ^ 2 ≤ N * fourierLip K ^ 2 * ‖v‖ ^ 2 := by
    intro X v
    have h := sum_lam_inner_casSum_le (N := N) hKF hKs n X v
    rw [← Finset.sum_coe_sort (fset n K)] at h
    exact h
  have hgr : ∀ (j : ι) X, ‖labeledGradient _ (hs j) X‖ ^ 2 ≤
      N * (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq j.1)) ^ 2 := fun j X =>
    norm_labeledGradient_casSum_sq_le j.1 X
  have hc := channel_opt hN hSm hS0 (continuous_kfej hKc n) hβ hqm hq0 hq1
    (lam := fun j : ι => fw n j.1 * fcoef K j.1) (fun j => lam_pos_of_mem_fset j.2)
    (φ := fun j : ι => cas j.1) (fun j => by
      unfold cas
      exact (Complex.continuous_re.comp (UnitAddTorus.mFourier j.1).continuous).add
        (Complex.continuous_im.comp (UnitAddTorus.mFourier j.1).continuous))
    hK hs hL hA hD hη hQn _ (fun j => by positivity) hgr f hf
  refine hc.trans ?_
  have hDι : ∑ j : ι, (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq j.1)) *
      Real.sqrt (fw n j.1 * fcoef K j.1) ≤ fourierDefect K := by
    rw [Finset.sum_coe_sort (fset n K) (fun m => (1 + 2 * Real.sqrt 2 * Real.pi *
      Real.sqrt (freqSq m)) * Real.sqrt (fw n m * fcoef K m))]
    exact sum_defect_le hKF hKs _ (fun m hm => ne_zero_of_mem_fset hm) (fw n) (fw_le_one n)
  have hI : 0 ≤ ∫ X, f X ^ 2 ∂repLaw (fun z => S z + kfej n K z) β q :=
    integral_nonneg fun _ => sq_nonneg _
  have hsq := Real.sqrt_nonneg ((1 + η) * A * β / 2 *
    (1 + (1 + η⁻¹) * A * β * fourierLip K ^ 2 / 2))
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDι hsq) hI
  nlinarith

/-! ### The limit `n → ∞` -/

theorem tendsto_pairEnergy {g : ℕ → Torus d → ℝ} {g' : Torus d → ℝ}
    (hconv : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (g' x))) (X : Config d N) :
    Tendsto (fun n => pairEnergy (g n) X) atTop (𝓝 (pairEnergy g' X)) := by
  unfold pairEnergy
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  split_ifs
  · exact hconv _
  · exact tendsto_const_nhds

theorem gibbsWeight_le {g : Torus d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, -M ≤ g x) {β : ℝ}
    (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hq0 : ∀ i x, 0 ≤ q i x) (X : Config d N) :
    gibbsWeight g β q X ≤ Real.exp (β / N * (N * N * M)) * ∏ i, q i (X i) := by
  unfold gibbsWeight
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (Finset.prod_nonneg fun i _ => hq0 i _)
  have h := pairEnergy_ge hM hg X
  have hβN : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  nlinarith

/-- Integrals against `repLaw (g n)` converge for pointwise convergent, uniformly
lower-bounded `g n`. -/
theorem tendsto_integral_repLaw {g : ℕ → Torus d → ℝ} {g' : Torus d → ℝ}
    (hgm : ∀ n, Measurable (g n)) (hg'm : Measurable g') {M : ℝ} (hM : 0 ≤ M)
    (hlow : ∀ n x, -M ≤ g n x)
    (hconv : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (g' x))) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    [∀ n, IsProbabilityMeasure (repLaw (g n) β q)] [IsProbabilityMeasure (repLaw g' β q)]
    {G : Config d N → ℝ} (hG : BM G) :
    Tendsto (fun n => ∫ X, G X ∂repLaw (g n) β q) atTop (𝓝 (∫ X, G X ∂repLaw g' β q)) := by
  have hW0 : ∀ (h : Torus d → ℝ) X, 0 ≤ gibbsWeight h β q X := fun h X =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => hq0 i _)
  have hrep : ∀ (h : Torus d → ℝ), Measurable h → ∫ X, G X ∂repLaw h β q =
      (∫ X, gibbsWeight h β q X * G X ∂configHaar d N) /
        ∫ X, gibbsWeight h β q X ∂configHaar d N := fun h hm => by
    rw [integral_repLaw (measurable_gibbsWeight hm β hqm) (hW0 h), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only
    ring
  simp_rw [hrep _ (hgm _)]
  rw [hrep _ hg'm]
  obtain ⟨CG, -, hCG⟩ := hG.exists_bound
  have hqi : Integrable (fun X : Config d N => ∏ i, q i (X i)) (configHaar d N) :=
    Integrable.fintype_prod fun i => integrable_of_integral_eq_one (hq1 i)
  have hWconv : ∀ X, Tendsto (fun n => gibbsWeight (g n) β q X) atTop
      (𝓝 (gibbsWeight g' β q X)) := fun X => by
    unfold gibbsWeight
    exact ((Real.continuous_exp.tendsto _).comp
      ((tendsto_pairEnergy hconv X).const_mul _)).mul_const _
  have hlim : ∀ G' : Config d N → ℝ, BM G' → Tendsto
      (fun n => ∫ X, gibbsWeight (g n) β q X * G' X ∂configHaar d N) atTop
      (𝓝 (∫ X, gibbsWeight g' β q X * G' X ∂configHaar d N)) := by
    intro G' hG'
    obtain ⟨C', -, hC'⟩ := hG'.exists_bound
    refine tendsto_integral_of_dominated_convergence
      (fun X => C' * (Real.exp (β / N * (N * N * M)) * ∏ i, q i (X i)))
      (fun n => ((measurable_gibbsWeight (hgm n) β hqm).mul hG'.1).aestronglyMeasurable)
      (hqi.const_mul _ |>.const_mul _) (fun n => ae_of_all _ fun X => ?_)
      (ae_of_all _ fun X => (hWconv X).mul_const _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 _ X), mul_comm]
    exact mul_le_mul (hC' X) (gibbsWeight_le hM (hlow n) hβ hq0 X) (hW0 _ X)
      ((abs_nonneg _).trans (hC' X))
  have hZ : (∫ X, gibbsWeight g' β q X ∂configHaar d N) ≠ 0 :=
    repLaw_Z_ne_zero (measurable_gibbsWeight hg'm β hqm) (hW0 g')
  have h1 := hlim (fun _ => 1) (BM.const 1)
  simp only [mul_one] at h1
  exact (hlim G hG).div h1 hZ

/-- **The smooth-test bound.** -/
theorem smooth_transfer_smooth (hN : 0 < N) {S K : Torus d → ℝ} (hSm : Measurable S)
    (hS0 : ∀ x, 0 ≤ S x) (hKc : Continuous K)
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
    {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) {η : ℝ} (hη : 0 < η)
    (hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β q r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β q r))
    [hP : IsProbabilityMeasure (repLaw (fun z => S z + K z) β q)]
    (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    entR (repLaw (fun z => S z + K z) β q) (fun X => f X ^ 2) ≤
      (1 + η) * A * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (fun z => S z + K z) β q +
        (D + fourierDefect K * Real.sqrt ((1 + η) * A * β / 2 *
          (1 + (1 + η⁻¹) * A * β * fourierLip K ^ 2 / 2))) *
          ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hKc
  have hlow : ∀ n x, -M ≤ S x + kfej n K x := fun n x => by
    have := abs_le.1 (abs_kfej_le hKc hM n x); linarith [hS0 x]
  have hgm : ∀ n, Measurable fun z => S z + kfej n K z := fun n =>
    hSm.add (continuous_kfej hKc n).measurable
  have hg'm : Measurable fun z => S z + K z := hSm.add hKc.measurable
  have hPn : ∀ n, IsProbabilityMeasure (repLaw (fun z => S z + kfej n K z) β q) := fun n =>
    isProbabilityMeasure_repLaw (hgm n) (hlow n) hβ hqm (fun i => ae_of_all _ (hq0 i)) hq1
  have hconv : ∀ x, Tendsto (fun n => S x + kfej n K x) atTop (𝓝 (S x + K x)) := fun x =>
    (tendsto_kfej hKc x).const_add _
  have hT : ∀ {G : Config d N → ℝ}, BM G → Tendsto
      (fun n => ∫ X, G X ∂repLaw (fun z => S z + kfej n K z) β q) atTop
      (𝓝 (∫ X, G X ∂repLaw (fun z => S z + K z) β q)) := fun hG =>
    tendsto_integral_repLaw hgm hg'm hM0 hlow hconv hβ hqm hq0 hq1 hG
  have hf2 : BM fun X => f X ^ 2 := bm_sq (bm_of_isSmoothTest hf)
  have hT2 := hT hf2
  have hTE := hT (bm_normSq_labeledGradient hf)
  have hTL := hT (bm_mul_log (bm_of_isSmoothTest hf))
  have hent : Tendsto (fun n => entR (repLaw (fun z => S z + kfej n K z) β q)
      (fun X => f X ^ 2)) atTop (𝓝 (entR (repLaw (fun z => S z + K z) β q)
        (fun X => f X ^ 2))) := by
    unfold entR
    exact hTL.sub ((Real.continuous_mul_log.tendsto _).comp hT2)
  refine le_of_tendsto_of_tendsto' hent ((hTE.const_mul _).add (hT2.const_mul _)) fun n => ?_
  exact smooth_transfer_fejer hN hSm hS0 hKc hKF hKs hβ hqm hq0 hq1 hA hD hη hQ n f hf

end UniformLSI.Lib.SmoothTransfer
