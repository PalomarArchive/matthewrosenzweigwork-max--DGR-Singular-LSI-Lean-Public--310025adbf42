module

public import RieszPoincare.Providers.Ann.Coeff

@[expose] public section

/-!
# `lem:ann#fourier-coefficient` (manuscript L592–L597) and Part 1 of `lem:ann`

`T̂_R(ℓ) = ∑_{k} w_k 4π² |P_k ℓ|² [ĝ(ℓ+k) + ĝ(ℓ-k) - 2ĝ(ℓ)]` (`P_k k = 0`), hence `T̂_R(0) = 0`.
-/

open MeasureTheory Set Filter Real Topology
open scoped ContDiff

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma integral_kernel_ex {s a : ℝ} (m : Fin d → ℤ) :
    ∫ x, kernelLift d s a (shortLift d x) • ex m (shortLift d x) = gHat d s a (-m) := by
  rw [gHat, mFourierCoeff_eq, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [kernelLift, torusProj_shortLift, ex_eq_mFourier, Complex.real_smul]
  ring

lemma integrable_kernel_ex (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (m : Fin d → ℤ) :
    Integrable (fun x => kernelLift d s a (shortLift d x) • ex m (shortLift d x)) := by
  have hg := (RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s a hs hsd ha).2.1
  refine hg.norm.mono' (((measurable_kernelLift hd hs hsd ha).comp measurable_shortLift).smul
    ((contDiff_ex m).continuous.measurable.comp measurable_shortLift)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_ex, mul_one, kernelLift, torusProj_shortLift]

/-- `∫ g · ∂_j∂_i φ_{k,ℓ}` in terms of `ĝ`. -/
lemma integral_kernel_d2phi (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (k ℓ : Fin d → ℤ) (v w : E d) :
    ∫ x, kernelLift d s a (shortLift d x) •
        fderiv ℝ (fun y => fderiv ℝ (phiK k ℓ) y v) (shortLift d x) w =
      2 * (freqCLM (-ℓ) v * freqCLM (-ℓ) w * gHat d s a ℓ) -
        freqCLM (k - ℓ) v * freqCLM (k - ℓ) w * gHat d s a (ℓ - k) -
        freqCLM (-k - ℓ) v * freqCLM (-k - ℓ) w * gHat d s a (ℓ + k) := by
  have he : (fun x => kernelLift d s a (shortLift d x) •
      fderiv ℝ (fun y => fderiv ℝ (phiK k ℓ) y v) (shortLift d x) w) = fun x =>
      (2 * (freqCLM (-ℓ) v * freqCLM (-ℓ) w)) *
          (kernelLift d s a (shortLift d x) • ex (-ℓ) (shortLift d x)) -
        (freqCLM (k - ℓ) v * freqCLM (k - ℓ) w) *
          (kernelLift d s a (shortLift d x) • ex (k - ℓ) (shortLift d x)) -
        (freqCLM (-k - ℓ) v * freqCLM (-k - ℓ) w) *
          (kernelLift d s a (shortLift d x) • ex (-k - ℓ) (shortLift d x)) := by
    funext x
    rw [fderiv_dphiK_apply]
    simp only [Complex.real_smul]
    ring
  have i1 := (integrable_kernel_ex hd hs hsd ha (-ℓ)).const_mul (2 * (freqCLM (-ℓ) v * freqCLM (-ℓ) w))
  have i2 := (integrable_kernel_ex hd hs hsd ha (k - ℓ)).const_mul
    (freqCLM (k - ℓ) v * freqCLM (k - ℓ) w)
  have i3 := (integrable_kernel_ex hd hs hsd ha (-k - ℓ)).const_mul
    (freqCLM (-k - ℓ) v * freqCLM (-k - ℓ) w)
  have i12 : Integrable (fun x => 2 * (freqCLM (-ℓ) v * freqCLM (-ℓ) w) *
      (kernelLift d s a (shortLift d x) • ex (-ℓ) (shortLift d x)) -
      (freqCLM (k - ℓ) v * freqCLM (k - ℓ) w) *
      (kernelLift d s a (shortLift d x) • ex (k - ℓ) (shortLift d x))) := i1.sub i2
  rw [he, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_kernel_ex, integral_kernel_ex, integral_kernel_ex, neg_neg,
    neg_sub, show -(-k - ℓ) = ℓ + k by abel]
  ring

lemma freqCLM_single_mul (m : Fin d → ℤ) (i j : Fin d) :
    freqCLM m (EuclideanSpace.single i 1) * freqCLM m (EuclideanSpace.single j 1) =
      ((-(4 * π ^ 2) * (freqVec m i * freqVec m j) : ℝ) : ℂ) := by
  simp only [freqCLM_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma sum_inner_quad (P : (E d) →L[ℝ] (E d)) (v : E d) :
    ∑ i, ∑ j, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) *
      (v i * v j) = inner ℝ v (P v) := by
  have hv : v = ∑ j, v j • (EuclideanSpace.single j (1 : ℝ) : E d) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  have hPv : ∀ i, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P v) =
      ∑ j, v j * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) := by
    intro i
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  have hin : inner ℝ v (P v) = ∑ i, v i * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P v) := by
    nth_rewrite 1 [hv]
    simp only [sum_inner, inner_smul_left, conj_trivial]
  rw [hin]
  simp only [hPv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma inner_projPerp_self (k v : E d) :
    inner ℝ v (projPerp k v) = ‖v‖ ^ 2 - (‖k‖ ^ 2)⁻¹ * inner ℝ k v ^ 2 := by
  rw [projPerp_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm v k]
  ring

lemma quad_projPerp_shift (k ℓ : E d) (hk : k ≠ 0) (σ τ : ℝ) (hτ : τ ^ 2 = 1) :
    inner ℝ (σ • k + τ • ℓ) (projPerp k (σ • k + τ • ℓ)) = ‖projPerp k ℓ‖ ^ 2 := by
  rw [inner_projPerp_self, norm_projPerp_apply_sq]
  have hk2 : ‖k‖ ^ 2 ≠ 0 := by positivity
  rw [@norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, norm_smul, norm_smul,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [conj_trivial]
  have key : σ ^ 2 * ‖k‖ ^ 2 + 2 * (τ * (σ * inner ℝ k ℓ)) + τ ^ 2 * ‖ℓ‖ ^ 2 -
      (‖k‖ ^ 2)⁻¹ * (σ * ‖k‖ ^ 2 + τ * inner ℝ k ℓ) ^ 2 -
      (‖ℓ‖ ^ 2 - (‖k‖ ^ 2)⁻¹ * inner ℝ k ℓ ^ 2) =
      (τ ^ 2 - 1) * (‖ℓ‖ ^ 2 - (‖k‖ ^ 2)⁻¹ * inner ℝ k ℓ ^ 2) := by
    field_simp; ring
  have h0 : τ ^ 2 - 1 = 0 := by rw [hτ]; ring
  rw [h0, zero_mul] at key
  linarith

/-- The `(i,j)`-contraction of `-4π²` times the rank-one form `m ⊗ m` with `P`. -/
lemma sum_quad_freqCLM (P : (E d) →L[ℝ] (E d)) (m : Fin d → ℤ) :
    ∑ i, ∑ j, ((inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) : ℝ) : ℂ)
      * (freqCLM m (EuclideanSpace.single i 1) * freqCLM m (EuclideanSpace.single j 1)) =
      ((-(4 * π ^ 2) * inner ℝ (freqVec m) (P (freqVec m)) : ℝ) : ℂ) := by
  rw [← sum_inner_quad]
  simp only [freqCLM_single_mul]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


/-- For fixed `k ≠ 0`, the `P_k`-contraction of the coefficients `∫ ∂_i∂_j g · φ_{k,ℓ}`. -/
lemma contract_k (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (k ℓ : Fin d → ℤ) (hk : freqVec k ≠ 0) :
    ∑ i, ∑ j, ((inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (projPerp (freqVec k) (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
      ∫ x, (fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • phiK k ℓ (shortLift d x) =
      ((4 * π ^ 2 * ‖projPerp (freqVec k) (freqVec ℓ)‖ ^ 2 : ℝ) : ℂ) *
        (gHat d s a (ℓ + k) + gHat d s a (ℓ - k) - 2 * gHat d s a ℓ) := by
  set P := projPerp (freqVec k)
  have hterm : ∀ i j, ((inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
      ∫ x, (fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • phiK k ℓ (shortLift d x) =
      2 * gHat d s a ℓ * (((inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
          (freqCLM (-ℓ) (EuclideanSpace.single i 1) * freqCLM (-ℓ) (EuclideanSpace.single j 1))) -
        gHat d s a (ℓ - k) * (((inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
          (freqCLM (k - ℓ) (EuclideanSpace.single i 1) * freqCLM (k - ℓ) (EuclideanSpace.single j 1))) -
        gHat d s a (ℓ + k) * (((inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
          (freqCLM (-k - ℓ) (EuclideanSpace.single i 1) *
            freqCLM (-k - ℓ) (EuclideanSpace.single j 1))) := by
    intro i j
    rw [integral_hess_phiK hd hs hsd ha, integral_kernel_d2phi hd hs hsd ha]
    ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hq : ∀ m : Fin d → ℤ, ∑ i, ∑ j,
      ((inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
        (freqCLM m (EuclideanSpace.single i 1) * freqCLM m (EuclideanSpace.single j 1)) =
      ((-(4 * π ^ 2) * inner ℝ (freqVec m) (P (freqVec m)) : ℝ) : ℂ) := fun m =>
    sum_quad_freqCLM P m
  rw [hq, hq, hq]
  have h1 : freqVec (-ℓ) = (0 : ℝ) • freqVec k + (-1 : ℝ) • freqVec ℓ := by
    rw [freqVec_neg]; simp
  have h2 : freqVec (k - ℓ) = (1 : ℝ) • freqVec k + (-1 : ℝ) • freqVec ℓ := by
    rw [freqVec_sub]; simp [sub_eq_add_neg]
  have h3 : freqVec (-k - ℓ) = (-1 : ℝ) • freqVec k + (-1 : ℝ) • freqVec ℓ := by
    rw [freqVec_sub, freqVec_neg]; simp [sub_eq_add_neg]
  rw [h1, h2, h3, quad_projPerp_shift _ _ hk _ _ (by norm_num),
    quad_projPerp_shift _ _ hk _ _ (by norm_num), quad_projPerp_shift _ _ hk _ _ (by norm_num)]
  push_cast
  ring

lemma integrable_hess_phiK (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (k ℓ : Fin d → ℤ) (i j : Fin d) :
    Integrable (fun x => (fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • phiK k ℓ (shortLift d x)) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨C0, C1, C2, -, -, hC2, hB⟩ := kernel_cell_bounds hd hs0 hsd ha
  set Kφ : ℝ := 4 * π ^ 2 * ‖freqVec k‖ ^ 2
  have hmeas : Measurable fun x => fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    (((measurable_fderiv ℝ (fderiv ℝ (kernelLift d s a))).comp measurable_shortLift).apply_continuousLinearMap
      _).apply_continuousLinearMap _
  refine ((integrable_shortLift_rpow hd1 hsd).const_mul (C2 * Kφ)).mono'
    (hmeas.smul ((contDiff_phiK k ℓ).continuous.measurable.comp
      measurable_shortLift)).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero hd1] with x hx
  have hny : 0 < ‖shortLift d x‖ := norm_pos_iff.mpr (shortLift_ne_zero hx)
  obtain ⟨-, -, h2⟩ := hB (shortLift d x) (shortLift_ne_zero hx) (shortLift_mem_cell x)
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ C2 * ‖shortLift d x‖ ^ (-s - 2) * (Kφ * ‖shortLift d x‖ ^ 2) := by
        gcongr
        · exact h2 i j
        · exact norm_phiK_le k ℓ _
    _ = C2 * Kφ * ‖shortLift d x‖ ^ (-s) := by rw [← rpow_mul_sq (s := s) hny]; ring

/-- Coefficient `w_k ⟨e_i, P_k e_j⟩`. -/
noncomputable def annCoef (d R : ℕ) (k : Fin d → ℤ) (i j : Fin d) : ℝ :=
  annWeight d R k * inner ℝ (EuclideanSpace.single i (1 : ℝ))
    (projPerp (freqVec k) (EuclideanSpace.single j 1))

/-- `∂_i∂_j g(x̃) · φ_{k,ℓ}(x̃)`. -/
noncomputable def hessPhi (d : ℕ) (s a : ℝ) (k ℓ : Fin d → ℤ) (i j : Fin d)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  (fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • phiK k ℓ (shortLift d x)

lemma sum_rot (S : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → Fin d → Fin d → ℂ) :
    ∑ i, ∑ j, ∑ k ∈ S, f k i j = ∑ k ∈ S, ∑ i, ∑ j, f k i j :=
  calc ∑ i, ∑ j, ∑ k ∈ S, f k i j = ∑ i, ∑ k ∈ S, ∑ j, f k i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ S, ∑ i, ∑ j, f k i j := Finset.sum_comm

/-- Pointwise expansion of `e_{-ℓ}(x) T_R(x)`. -/
lemma mFourier_mul_annT (s a : ℝ) (R : ℕ) (ℓ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-ℓ) x * (annT d s a R x : ℂ) =
      ∑ i, ∑ j, ∑ k ∈ annulus d R, (annCoef d R k i j : ℂ) * hessPhi d s a k ℓ i j x := by
  have hex : UnitAddTorus.mFourier (-ℓ) x = ex (-ℓ) (shortLift d x) := by
    rw [ex_eq_mFourier, torusProj_shortLift]
  rw [hex]
  unfold annT hessPair covSK covTerm annCoef hessPhi
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    inner_sum, inner_smul_right, phiK_eq, Complex.real_smul, Finset.sum_mul]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **lem:ann#fourier-coefficient** (L592–L597):
`T̂_R(ℓ) = ∑_{k} w_k 4π² |P_k ℓ|² [ĝ(ℓ+k) + ĝ(ℓ-k) - 2ĝ(ℓ)]` for `R ≥ 1`. -/
theorem annTHat_eq (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {R : ℕ} (hR : 1 ≤ R) (ℓ : Fin d → ℤ) :
    annTHat d s a R ℓ = ∑ k ∈ annulus d R,
      ((annWeight d R k * (4 * π ^ 2 * ‖projPerp (freqVec k) (freqVec ℓ)‖ ^ 2) : ℝ) : ℂ) *
        (gHat d s a (ℓ + k) + gHat d s a (ℓ - k) - 2 * gHat d s a ℓ) := by
  rw [annTHat, mFourierCoeff_eq]
  simp_rw [mFourier_mul_annT]
  have hint : ∀ k i j, Integrable (fun x => (annCoef d R k i j : ℂ) * hessPhi d s a k ℓ i j x) :=
    fun k i j => (integrable_hess_phiK hd hs hsd ha k ℓ i j).const_mul _
  have step : ∫ x, ∑ i, ∑ j, ∑ k ∈ annulus d R, (annCoef d R k i j : ℂ) * hessPhi d s a k ℓ i j x =
      ∑ i, ∑ j, ∑ k ∈ annulus d R, (annCoef d R k i j : ℂ) * ∫ x, hessPhi d s a k ℓ i j x := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun k _ => hint k i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => hint k i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ (fun k _ => hint k i j)]
    simp_rw [integral_const_mul]
  rw [step, sum_rot (annulus d R) (fun k i j => (annCoef d R k i j : ℂ) *
    ∫ x, hessPhi d s a k ℓ i j x)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : freqVec k ≠ 0 := by
    intro h
    have := (mem_annulus.1 hk).1
    rw [h, norm_zero] at this
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hc := contract_k hd hs hsd ha k ℓ hk0
  simp only [annCoef, hessPhi]
  push_cast at hc ⊢
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [hc]
  ring

/-- Part 1 of `lem:ann` (L580), for every `R ≥ 1`: `T̂_R(0) = 0`. -/
theorem annTHat_zero (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {R : ℕ} (hR : 1 ≤ R) : annTHat d s a R 0 = 0 := by
  rw [annTHat_eq hd hs hsd ha hR]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
  simp [this, projPerp_apply]

theorem annZero : AnnZeroStmt := fun _ _ _ hd hs hsd ha =>
  ⟨1, fun _ hR => annTHat_zero hd hs hsd ha hR⟩

end RieszPoincare.Providers.Ann
