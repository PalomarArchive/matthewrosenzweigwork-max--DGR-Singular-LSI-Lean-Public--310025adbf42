module

public import RieszPoincare.Providers.TorusPair.RegFamilySum

@[expose] public section

/-!
# Auxiliary bounds for the regularity estimates

* finiteness of the canonical law for a bounded reference; bounded measurable functions are
  integrable;
* smooth tests: measurability and boundedness of `f` and `∇f`;
* the radial-cutoff frequency sets `freqCut d n = [-n,n]^d ∖ {0}`, their signed-permutation
  symmetry for `rieszWeight` (premises of `shear_covariance_scalar`), the uniform weight bound,
  orthonormal bases of `k^⊥`, and the frequency limit `S^{K_n}_w(z) → S_w(z)`;
* kernel derivative bounds on the shortest-lift cell: `|D²G(z)_{ij}| ≤ C|z|^{-s-2}`,
  `‖DG(z)‖ ≤ C|z|^{-s-1}`, hence `|S^K_w(z) : D²G(z)| ≤ C|z|^{-t}` uniformly in `K`.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### The canonical law -/

theorem gibbsWeight_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) {q : UnitAddTorus (Fin d) → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    {Q : ℝ} (hqQ : ∀ x, q x ≤ Q) :
    ∃ M : ℝ, ∀ X : Configuration d N, GibbsWeight (RieszKernel d s a 0) q β X ≤ M := by
  obtain ⟨-, -, -, c, hc, hgc⟩ := rieszKernel_facts d hd s a hs hsd ha
  refine ⟨Real.exp (β * c * N) * Q ^ N, fun X => ?_⟩
  have hA := pairEnergy_lower (RieszKernel d s a 0) c hc (fun x => by linarith [hgc x]) X
  have hex : Real.exp (-β * PairEnergy (RieszKernel d s a 0) X) ≤ Real.exp (β * c * N) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hA hβ]
  have hP : ProductDensity q X ≤ Q ^ N := by
    unfold ProductDensity
    calc ∏ i, q (X i) ≤ ∏ _i : Fin N, Q :=
          Finset.prod_le_prod₀ (fun i _ => hq0 _) fun i _ => hqQ _
      _ = Q ^ N := by simp
  exact mul_le_mul hex hP (Finset.prod_nonneg fun i _ => hq0 _) (Real.exp_nonneg _)

theorem isFiniteMeasure_canonicalLaw (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) {q : UnitAddTorus (Fin d) → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ} (hqQ : ∀ x, q x ≤ Q) :
    IsFiniteMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  obtain ⟨M, hM⟩ := gibbsWeight_le (N := N) hd hs hsd ha hβ hq0 hqQ
  have hW0 : ∀ X : Configuration d N, 0 ≤ GibbsWeight (RieszKernel d s a 0) q β X := fun X =>
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => hq0 _)
  set Z := ∫ Y, GibbsWeight (N := N) (RieszKernel d s a 0) q β Y ∂volume
  have hZ : 0 ≤ Z := integral_nonneg hW0
  haveI := torus_volume_isProbability d
  constructor
  unfold CanonicalLaw NormalizedTilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ X, ENNReal.ofReal (GibbsWeight (RieszKernel d s a 0) q β X / Z) ∂volume
      ≤ ∫⁻ _X : Configuration d N, ENNReal.ofReal (M / Z) ∂volume :=
        lintegral_mono fun X => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hM X) hZ)
    _ < ⊤ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

lemma integrable_of_abs_le {P : Measure (Configuration d N)} [IsFiniteMeasure P]
    {F : Configuration d N → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ X, |F X| ≤ C) :
    Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs]; exact hC X)

/-! ### Smooth tests and lifted functions -/

lemma measurable_of_lift {f : Configuration d N → ℝ}
    (hf : Continuous (fun y => f (ConfigurationLift d N y))) : Measurable f := by
  have : f = fun X => f (ConfigurationLift d N (configRep d N X)) := funext fun X => by
    rw [lift_configRep]
  rw [this]
  exact hf.measurable.comp measurable_configRep

lemma exists_abs_le_of_lift {f : Configuration d N → ℝ}
    (hf : Continuous (fun y => f (ConfigurationLift d N y))) : ∃ C, ∀ X, |f X| ≤ C := by
  obtain ⟨C, hC⟩ := (liftInv_comp_lift f).exists_bound hf
  exact ⟨C, fun X => by have := hC (configRep d N X); rwa [lift_configRep] at this⟩

lemma coordinateGradient_eq (f : Configuration d N → ℝ) (X : Configuration d N) :
    CoordinateGradient f X = WithLp.toLp 2 (fun ij =>
      fderiv ℝ (fun y => f (ConfigurationLift d N y)) (configRep d N X)
        (EuclideanSpace.single ij 1)) := rfl

lemma measurable_coordinateGradient {f : Configuration d N → ℝ}
    (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y))) :
    Measurable (fun X => CoordinateGradient f X) := by
  have hc : Continuous (fun y => fderiv ℝ (fun y => f (ConfigurationLift d N y)) y) :=
    hf.continuous_fderiv (by simp)
  simp only [coordinateGradient_eq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun ij => ?_)
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single ij (1 : ℝ))).continuous.comp
    hc).measurable.comp measurable_configRep

lemma exists_norm_coordinateGradient_le {f : Configuration d N → ℝ}
    (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y))) :
    ∃ C, ∀ X, ‖CoordinateGradient f X‖ ≤ C := by
  set ft := fun y => f (ConfigurationLift d N y)
  have hc : Continuous (fderiv ℝ ft) := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (liftInv_comp_lift f).fderivInv.exists_bound_clm hc
  refine ⟨√(Fintype.card (Fin N × Fin d) * C ^ 2), fun X => ?_⟩
  rw [coordinateGradient_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ ij, ‖fderiv ℝ ft (configRep d N X) (EuclideanSpace.single ij 1)‖ ^ 2
      ≤ ∑ _ij : Fin N × Fin d, C ^ 2 := sum_le_sum fun ij _ => by
        have h1 := (fderiv ℝ ft (configRep d N X)).le_opNorm (EuclideanSpace.single ij 1)
        rw [PiLp.norm_single, norm_one, mul_one] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hC _)) 2
    _ = _ := by simp

lemma exists_abs_le_torusRep {φ : (E d) → ℝ} (hφ : Continuous φ) :
    ∃ C, ∀ x : UnitAddTorus (Fin d), |φ (torusRep d x)| ≤ C := by
  obtain ⟨C, hC⟩ := (unitBox_compact d).exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC _ (torusRep_mem_unitBox d x)⟩

lemma measurable_torusRep_comp {φ : (E d) → ℝ} (hφ : Continuous φ) (i : Fin N) :
    Measurable (fun X : Configuration d N => φ (torusRep d (X i))) :=
  hφ.measurable.comp ((torusRep_measurable d).comp (measurable_pi_apply i))

/-! ### Radial cutoffs of the Riesz weights -/

/-- The frequency cutoff `[-n,n]^d ∖ {0}`. -/
noncomputable def freqCut (d n : ℕ) : Finset (Fin d → ℤ) := (intBox d n).erase 0

lemma zero_not_mem_freqCut (n : ℕ) : (0 : Fin d → ℤ) ∉ freqCut d n := by
  simp [freqCut]

lemma rieszWeight_eq_of_norm {ξ : ℝ} {k k' : Fin d → ℤ}
    (h : ‖freqVec k'‖ ^ 2 = ‖freqVec k‖ ^ 2) : rieszWeight d ξ k' = rieszWeight d ξ k := by
  unfold rieszWeight
  rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h]

lemma freqCut_flip (n : ℕ) (ξ : ℝ) :
    ∀ k ∈ freqCut d n, ∀ i, flipAt i k ∈ freqCut d n ∧
      rieszWeight d ξ (flipAt i k) = rieszWeight d ξ k := by
  intro k hk i
  refine ⟨?_, rieszWeight_eq_of_norm (norm_sq_freqVec_flipAt i k)⟩
  simp only [freqCut, Finset.mem_erase, intBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  refine ⟨fun h => hk.1 ?_, fun j => ?_⟩
  · rw [← flipAt_flipAt i k, h]
    funext j; simp [flipAt, Function.update_apply]
  · by_cases hj : j = i
    · subst hj; simp only [flipAt, Function.update_self]; have := hk.2 j; constructor <;> omega
    · simp only [flipAt, Function.update_of_ne hj]; exact hk.2 j

lemma freqCut_swap (n : ℕ) (ξ : ℝ) :
    ∀ k ∈ freqCut d n, ∀ i j, k ∘ Equiv.swap i j ∈ freqCut d n ∧
      rieszWeight d ξ (k ∘ Equiv.swap i j) = rieszWeight d ξ k := by
  intro k hk i j
  refine ⟨?_, rieszWeight_eq_of_norm (norm_sq_freqVec_swap i j k)⟩
  simp only [freqCut, Finset.mem_erase, intBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  refine ⟨fun h => hk.1 ?_, fun l => hk.2 _⟩
  rw [← swap_swap i j k, h]
  rfl

lemma rieszWeight_zero {ξ : ℝ} (hξ : 0 < ξ) : rieszWeight d ξ 0 = 0 := by
  have h0 : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
  rw [rieszWeight, h0, norm_zero, Real.zero_rpow]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- Uniform bound on the total weight of every finite set of frequencies. -/
theorem rieszWeight_sum_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ F : Finset (Fin d → ℤ), ∑ k ∈ F, rieszWeight d ξ k ≤ W := by
  set B : ℝ := 2 * d * 3 ^ (d - 1)
  refine ⟨B * (1 + ξ⁻¹), by positivity, fun F => ?_⟩
  obtain ⟨M, hM⟩ := shell_bound hd (rieszWeight d ξ) (rieszWeight_nonneg ξ) (rieszWeight_zero hξ)
    (fun m => ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ))) (fun m => by positivity)
    (fun m k _ hk => Real.rpow_le_rpow_of_nonpos (by positivity) (le_norm_freqVec_of_not_mem hk)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)) F
  refine hM.trans ?_
  have hpow : ∀ m : ℕ, ((m : ℝ) + 1) ^ (d - 1) * ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) =
      ((m : ℝ) + 1) ^ (-1 - ξ) := fun m => by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_add hm1, Nat.cast_sub hd]
    congr 1; push_cast; ring
  calc ∑ m ∈ range M, 2 * d * 3 ^ (d - 1) * ((m : ℝ) + 1) ^ (d - 1) *
        ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ))
      = B * ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) := by
        rw [mul_sum]; refine sum_congr rfl fun m _ => ?_; rw [mul_assoc, hpow]
    _ ≤ B * (1 + ξ⁻¹) := by gcongr; exact full_sum hξ M

/-- An orthonormal basis (of `d-1` vectors) of `k^⊥`. -/
lemma exists_perp_onb (hd : 1 ≤ d) (k : Fin d → ℤ) :
    ∃ Ev : Fin (d - 1) → E d, Orthonormal ℝ Ev ∧ ∀ i, ⟪Ev i, freqVec k⟫ = 0 := by
  have hfin : d - 1 ≤ Module.finrank ℝ (ℝ ∙ freqVec k)ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ freqVec k)
    have h2 : Module.finrank ℝ (ℝ ∙ freqVec k) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({freqVec k} : Set (E d))
      simpa using this
    rw [finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  set S : Submodule ℝ (E d) := (ℝ ∙ freqVec k)ᗮ
  set b := stdOrthonormalBasis ℝ S
  refine ⟨fun i => (b (Fin.castLE hfin i) : E d), ?_, fun i => ?_⟩
  · exact (b.orthonormal.comp_linearIsometry S.subtypeₗᵢ).comp _ (Fin.castLE_injective hfin)
  · have := (b (Fin.castLE hfin i)).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [real_inner_comm]; exact this

lemma covTerm_zero_freq (w : (Fin d → ℤ) → ℝ) (z : E d) : covTerm w z 0 = 0 := by
  have h0 : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
  refine ContinuousLinearMap.ext fun u => ?_
  simp [covTerm, h0]

lemma covSK_freqCut (w : (Fin d → ℤ) → ℝ) (n : ℕ) (z : E d) :
    covSK w (freqCut d n) z = ∑ k ∈ intBox d n, covTerm w z k := by
  unfold covSK freqCut
  by_cases h : (0 : Fin d → ℤ) ∈ intBox d n
  · exact Finset.sum_erase _ (covTerm_zero_freq w z)
  · rw [Finset.erase_eq_of_notMem h]

lemma continuous_hessPair (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    Continuous (fun S : (E d) →L[ℝ] (E d) => hessPair S B) := by
  unfold hessPair
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.inner ((ContinuousLinearMap.apply ℝ (E d)
    (EuclideanSpace.single j (1 : ℝ))).continuous)).mul continuous_const

/-- **Frequency limit** (pointwise): `S^{K_n}_w(z) : B → S_w(z) : B`. -/
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tendsto_hessPair_freqCut (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    Tendsto (fun n => hessPair (covSK (rieszWeight d ξ) (freqCut d n) z) B) atTop
      (𝓝 (hessPair (covS (rieszWeight d ξ) z) B)) := by
  obtain ⟨C, -, hC⟩ := covariance_norm hd hξ0 hξ2
  have hs : Summable (covTerm (rieszWeight d ξ) z) := (hC z).2.1.of_norm
  have hcov : Tendsto (fun n => ∑ k ∈ intBox d n, covTerm (rieszWeight d ξ) z k) atTop
      (𝓝 (covS (rieszWeight d ξ) z)) := by
    refine hs.hasSum.comp (tendsto_atTop_finset_of_monotone intBox_mono fun k => ?_)
    refine ⟨Finset.univ.sup fun j => (k j).natAbs, ?_⟩
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have := Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ j)
    constructor <;> omega
  simp only [covSK_freqCut]
  exact ((continuous_hessPair B).tendsto _).comp hcov

/-! ### Kernel derivative bounds on the shortest-lift cell -/

/-- The kernel lift `G = g ∘ torusProj`. -/
local notation "Gk" s a => fun y : EuclideanSpace ℝ (Fin _) => RieszKernel _ s a 0 (torusProj _ y)

lemma cell_mem_nearCell {z : E d} (hz : z ≠ 0) (hc : ∀ j, |z j| ≤ 1 / 2) : z ∈ nearCell d :=
  ⟨norm_pos_iff.mpr hz, fun j => by linarith [hc j]⟩

lemma norm_cell_le {z : E d} (hc : ∀ j, |z j| ≤ 1 / 2) : ‖z‖ ≤ √(d : ℝ) :=
  norm_le_sqrt_of_half hc

/-- A continuous function on `nearCell` is bounded on the far part of the cell. -/
lemma far_bound {F : (E d) → ℝ} (hF : ContinuousOn F (nearCell d)) :
    ∃ M, ∀ z : E d, 1 / 2 ≤ ‖z‖ → (∀ j, |z j| ≤ 1 / 2) → |F z| ≤ M := by
  set Kset := {y : E d | 1 / 2 ≤ ‖y‖ ∧ ∀ j, |y j| ≤ 1 / 2}
  have hKsub : Kset ⊆ nearCell d := fun y hy =>
    ⟨lt_of_lt_of_le (by norm_num) hy.1, fun j => lt_of_le_of_lt (hy.2 j) (by norm_num)⟩
  have hKc : IsCompact Kset := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : Kset = {y : E d | 1 / 2 ≤ ‖y‖} ∩ ⋂ j, {y : E d | |y j| ≤ 1 / 2} := by
        ext y; simp [Kset]
      rw [this]
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_iInter fun j =>
        isClosed_le (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous))
          continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : E d)) (r := √d)).subset fun y hy => ?_
      simpa using norm_le_sqrt_of_half hy.2
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hF.mono hKsub)
  exact ⟨M, fun z h1 h2 => by rw [← Real.norm_eq_abs]; exact hM z ⟨h1, h2⟩⟩

/-- Combine a near bound `C₁|z|^{-p}` and a far bound `C₂` into a cell bound `C|z|^{-p}`. -/
lemma cell_bound {p : ℝ} (hp : 0 ≤ p) {F : (E d) → ℝ} {C₁ C₂ : ℝ}
    (hnear : ∀ z : E d, 0 < ‖z‖ → ‖z‖ < 1 / 2 → |F z| ≤ C₁ * ‖z‖ ^ (-p))
    (hfar : ∀ z : E d, 1 / 2 ≤ ‖z‖ → (∀ j, |z j| ≤ 1 / 2) → |F z| ≤ C₂) :
    ∃ C, 0 ≤ C ∧ ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) → |F z| ≤ C * ‖z‖ ^ (-p) := by
  refine ⟨max C₁ 0 + |C₂| * (√(d : ℝ)) ^ p, by positivity, fun z hz hc => ?_⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrp : 0 < ‖z‖ ^ (-p) := Real.rpow_pos_of_pos hr _
  have hsd : 0 < √(d : ℝ) := lt_of_lt_of_le hr (norm_cell_le hc)
  by_cases h : ‖z‖ < 1 / 2
  · have := hnear z hr h
    have h2 : C₁ * ‖z‖ ^ (-p) ≤ max C₁ 0 * ‖z‖ ^ (-p) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hrp.le
    have h3 : 0 ≤ |C₂| * (√(d : ℝ)) ^ p * ‖z‖ ^ (-p) := by positivity
    nlinarith
  · push Not at h
    have hf := hfar z h hc
    have h1 : 1 ≤ (√(d : ℝ)) ^ p * ‖z‖ ^ (-p) := by
      rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hr _)]
      exact Real.rpow_le_rpow hr.le (norm_cell_le hc) hp
    have h2 : |C₂| ≤ |C₂| * ((√(d : ℝ)) ^ p * ‖z‖ ^ (-p)) := le_mul_of_one_le_right (abs_nonneg _) h1
    have h3 : 0 ≤ max C₁ 0 * ‖z‖ ^ (-p) := mul_nonneg (le_max_right _ _) hrp.le
    nlinarith [le_abs_self C₂]

lemma one_le_rpow_neg_of_lt {r p : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) (hp : 0 ≤ p) :
    1 ≤ r ^ (-p) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr (by linarith) (by linarith)

/-- `|D²G(z)(e_i, e_j)| ≤ C |z|^{-s-2}` on the cell. -/
theorem kernel_D2_cell_bound (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) → ∀ i j : Fin d,
      |fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C * ‖z‖ ^ (-s - 2) := by
  set G : (E d) → ℝ := fun y => RieszKernel d s a 0 (torusProj d y)
  obtain ⟨c₀, hc₀, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs0 hsd ha
  have hG := contDiffOn_kernel_nearCell (d := d) (s := s) (a := a) hsd
  have hD2c : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ G) y) (nearCell d) :=
    (hG.fderiv_of_isOpen isOpen_nearCell (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen
      isOpen_nearCell (by norm_num)
  have hp : 0 ≤ s + 2 := by linarith
  have key : ∀ i j : Fin d, ∃ C, 0 ≤ C ∧ ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      |fderiv ℝ (fderiv ℝ G) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        C * ‖z‖ ^ (-(s + 2)) := fun i j => by
    obtain ⟨M, hM⟩ := far_bound (F := fun y => fderiv ℝ (fderiv ℝ G) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      ((hD2c.clm_apply continuousOn_const).clm_apply continuousOn_const)
    refine cell_bound hp (C₁ := c₀ * (s * (s + 3)) + C₀) (fun z hr hr2 => ?_) hM
    have hz : z ≠ 0 := norm_pos_iff.mp hr
    have hzN : z ∈ nearCell d := ⟨hr, fun j => by
      have := PiLp.norm_apply_le z j
      rw [Real.norm_eq_abs] at this
      linarith⟩
    have hGz : ContDiffAt ℝ ∞ G z := hG.contDiffAt (isOpen_nearCell.mem_nhds hzN)
    set Nf : (E d) → ℝ := fun y => ‖y‖ ^ (-s)
    have hNz : ∀ y : E d, y ≠ 0 → ContDiffAt ℝ ∞ Nf y := fun y hy =>
      (contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)
    set R' : (E d) → ℝ := fun y => G y - c₀ * Nf y
    have hR'z : ContDiffAt ℝ ∞ R' z := hGz.sub ((hNz z hz).const_smul c₀)
    have hfd : fderiv ℝ G =ᶠ[𝓝 z] fun y => c₀ • fderiv ℝ Nf y + fderiv ℝ R' y := by
      filter_upwards [isOpen_nearCell.mem_nhds hzN] with y hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp hy.1
      have hGy : DifferentiableAt ℝ G y :=
        (hG.contDiffAt (isOpen_nearCell.mem_nhds hy)).differentiableAt (by simp)
      have hNy : DifferentiableAt ℝ Nf y := (hNz y hy0).differentiableAt (by simp)
      have hR'y : DifferentiableAt ℝ R' y := hGy.sub (hNy.const_mul c₀)
      have : G = fun y => c₀ * Nf y + R' y := funext fun y => by simp only [R']; ring
      rw [this]
      exact ((hNy.hasFDerivAt.const_mul c₀).add hR'y.hasFDerivAt).fderiv
    have hD2 : fderiv ℝ (fderiv ℝ G) z =
        c₀ • fderiv ℝ (fderiv ℝ Nf) z + fderiv ℝ (fderiv ℝ R') z := by
      rw [hfd.fderiv_eq]
      have hN1 : DifferentiableAt ℝ (fderiv ℝ Nf) z :=
        ((hNz z hz).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
      have hR1 : DifferentiableAt ℝ (fderiv ℝ R') z :=
        (hR'z.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
      exact ((hN1.hasFDerivAt.const_smul c₀).add hR1.hasFDerivAt).fderiv
    have hrem : |fderiv ℝ (fderiv ℝ R') z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ C₀ := by
      have hK3 := (hloc z hr hr2).2.2
      have e2 := iteratedFDeriv_two_apply (𝕜 := ℝ) R' z ![EuclideanSpace.single i 1,
        EuclideanSpace.single j 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e2
      rw [← e2, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ 2 R' z).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.norm_single, norm_one, mul_one]
      exact hK3
    have hmain := abs_D2_norm_rpow_le hs0 hz i j
    have h1 := one_le_rpow_neg_of_lt hr hr2 hp
    rw [hD2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hrr : ‖z‖ ^ (-s - 2) = ‖z‖ ^ (-(s + 2)) := by congr 1; ring
    rw [hrr] at hmain
    calc _ ≤ |c₀ * fderiv ℝ (fderiv ℝ Nf) z (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)| + |fderiv ℝ (fderiv ℝ R') z (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)| := abs_add_le _ _
      _ ≤ c₀ * (s * (s + 3) * ‖z‖ ^ (-(s + 2))) + C₀ * ‖z‖ ^ (-(s + 2)) := by
          rw [abs_mul, abs_of_pos hc₀]
          gcongr
          exact hrem.trans (le_mul_of_one_le_right hC₀ h1)
      _ = _ := by ring
  choose Cij hCij0 hCij using key
  refine ⟨∑ i, ∑ j, Cij i j, sum_nonneg fun i _ => sum_nonneg fun j _ => hCij0 i j,
    fun z hz hc i j => ?_⟩
  have hrr : ‖z‖ ^ (-s - 2) = ‖z‖ ^ (-(s + 2)) := by congr 1; ring
  rw [hrr]
  refine (hCij i j z hz hc).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (single_le_sum (f := fun j => Cij i j) (fun j _ => hCij0 i j) (mem_univ j)).trans ?_
  exact single_le_sum (f := fun i => ∑ j, Cij i j)
    (fun i _ => sum_nonneg fun j _ => hCij0 i j) (mem_univ i)

/-- `‖DG(z)‖ ≤ C |z|^{-s-1}` on the cell. -/
theorem kernel_D1_cell_bound (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      ‖fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z‖ ≤
        C * ‖z‖ ^ (-(s + 1)) := by
  set G : (E d) → ℝ := fun y => RieszKernel d s a 0 (torusProj d y)
  obtain ⟨c₀, hc₀, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs0 hsd ha
  have hG := contDiffOn_kernel_nearCell (d := d) (s := s) (a := a) hsd
  have hD1c : ContinuousOn (fun y => fderiv ℝ G y) (nearCell d) :=
    hG.continuousOn_fderiv_of_isOpen isOpen_nearCell (by simp)
  obtain ⟨M, hM⟩ := far_bound (F := fun y => ‖fderiv ℝ G y‖) hD1c.norm
  have hp : 0 ≤ s + 1 := by linarith
  have hnear : ∀ z : E d, 0 < ‖z‖ → ‖z‖ < 1 / 2 →
      |‖fderiv ℝ G z‖| ≤ (c₀ * s + C₀) * ‖z‖ ^ (-(s + 1)) := fun z hr hr2 => by
    have hK2 := (hloc z hr hr2).2.1
    have h1 := one_le_rpow_neg_of_lt hr hr2 hp
    rw [abs_of_nonneg (norm_nonneg _)]
    have hin : ‖(c₀ * s * ‖z‖ ^ (-s - 2)) • innerSL ℝ z‖ = c₀ * s * ‖z‖ ^ (-(s + 1)) := by
      rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc,
        show ‖z‖ ^ (-s - 2) * ‖z‖ = ‖z‖ ^ (-(s + 1)) by
          rw [← Real.rpow_add_one hr.ne']; congr 1; ring]
    calc ‖fderiv ℝ G z‖ ≤ ‖fderiv ℝ G z + (c₀ * s * ‖z‖ ^ (-s - 2)) • innerSL ℝ z‖ +
          ‖(c₀ * s * ‖z‖ ^ (-s - 2)) • innerSL ℝ z‖ := norm_le_add_norm_add _ _
      _ ≤ C₀ * ‖z‖ ^ (-(s + 1)) + c₀ * s * ‖z‖ ^ (-(s + 1)) := by
          rw [hin]; gcongr; exact hK2.trans (le_mul_of_one_le_right hC₀ h1)
      _ = _ := by ring
  obtain ⟨C, hC, h⟩ := cell_bound hp (F := fun y => ‖fderiv ℝ G y‖) hnear hM
  exact ⟨C, hC, fun z hz hc => by have := h z hz hc; rwa [abs_of_nonneg (norm_nonneg _)] at this⟩

/-- Uniform domination of the partial pair contractions: `|S^F_w(z) : D²G(z)| ≤ C|z|^{-t}` on
the cell, for every finite `F`, and also for the full `S_w`. -/
theorem hessPair_cell_bound (hd : 2 ≤ d) {s t a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (hst : s < t) (htd : t < (d : ℝ)) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ z : E d, (∀ j, |z j| ≤ 1 / 2) →
      (∀ F : Finset (Fin d → ℤ),
        |hessPair (covSK (rieszWeight d (2 + s - t)) F z)
          (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) z)| ≤
          C * ‖z‖ ^ (-t)) ∧
      |hessPair (covS (rieszWeight d (2 + s - t)) z)
          (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) z)| ≤
          C * ‖z‖ ^ (-t) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < 2 + s - t := by linarith
  have hξ2 : 2 + s - t < 2 := by linarith
  obtain ⟨CS, hCS, hcov⟩ := covariance_norm hd hξ0 hξ2
  obtain ⟨CG, hCG, hG2⟩ := kernel_D2_cell_bound hd hs0 hsd ha
  refine ⟨(d : ℝ) ^ 2 * (CS * CG), by positivity, fun z hc => ?_⟩
  by_cases hz : z = 0
  · have h0 : ∀ k, covTerm (rieszWeight d (2 + s - t)) z k = 0 := fun k =>
      ContinuousLinearMap.ext fun u => by simp [covTerm, hz]
    have hS : covS (rieszWeight d (2 + s - t)) z = 0 := by simp [covS, h0]
    refine ⟨fun F => ?_, ?_⟩
    · simp [covSK, h0, hessPair]
      positivity
    · simp [hS, hessPair]
      positivity
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow : ‖z‖ ^ (2 + s - t) * ‖z‖ ^ (-s - 2) = ‖z‖ ^ (-t) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have gen : ∀ S : (E d) →L[ℝ] (E d), ‖S‖ ≤ CS * ‖z‖ ^ (2 + s - t) →
      |hessPair S (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) z)| ≤
        (d : ℝ) ^ 2 * (CS * CG) * ‖z‖ ^ (-t) := fun S hS => by
    refine (abs_hessPair_le' S _ fun i j => hG2 z hz hc i j).trans ?_
    calc (d : ℝ) ^ 2 * (‖S‖ * (CG * ‖z‖ ^ (-s - 2)))
        ≤ (d : ℝ) ^ 2 * (CS * ‖z‖ ^ (2 + s - t) * (CG * ‖z‖ ^ (-s - 2))) := by
          gcongr
      _ = _ := by rw [← hpow]; ring
  exact ⟨fun F => gen _ ((hcov z).1 F), gen _ (hcov z).2.2⟩

end RieszPoincare.Providers.TorusPair
