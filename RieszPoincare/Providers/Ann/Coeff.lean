module

public import RieszPoincare.Providers.Ann.Trig
public import RieszPoincare.Providers.Ann.Pointwise

@[expose] public section

/-!
# `lem:ann#fourier-coefficient` (manuscript L592–L597)

`T̂_R(ℓ) = 4π² ∑_k w_k |P_k ℓ|² [ĝ(ℓ+k) + ĝ(ℓ-k) - 2ĝ(ℓ)]`, in particular `T̂_R(0) = 0`.

Route (the source's "the product agrees with distributional multiplication because boundary
terms at radius `r` are `O_R(r^{d-s})`"): for each `k` in the annulus and each `i, j`,
`∫ ∂_i∂_j g · φ_{k,ℓ} = ∫ g ∂_j∂_i φ_{k,ℓ}` with `φ_{k,ℓ} = 2(1-cos 2πk·z) e_{-ℓ}` vanishing
to second order at `0`, by two applications of `ibp_cut` (the cutoff boundary terms vanish by
dominated convergence, majorant `C|z|^{-s}`, integrable since `s < d`); then
`∂_j∂_i φ_{k,ℓ}` is a combination of `e_{-ℓ}, e_{k-ℓ}, e_{-k-ℓ}`, and `P_k k = 0`.
-/

open MeasureTheory Set Filter Real Topology
open scoped ContDiff

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Facts about the kernel lift -/

lemma kernelLift_eq (s a : ℝ) :
    kernelLift d s a = fun y => RieszKernel d s a 0 (torusProj d y) := rfl

lemma kernelLift_latInv (s a : ℝ) : LatInv (kernelLift d s a) := fun y p hp => by
  simp [kernelLift, torusProj_add, hp]

lemma offLattice_of_theta_pos {y : E d} (h : 0 < theta y) :
    ∀ n : Fin d → ℤ, y ≠ WithLp.toLp 2 (fun j => (n j : ℝ)) := by
  rintro n rfl
  have : theta (WithLp.toLp 2 (fun j => (n j : ℝ)) : E d) = 0 := by
    unfold theta
    refine Finset.sum_eq_zero fun j _ => ?_
    have : 2 * π * (n j : ℝ) = (n j : ℤ) * (2 * π) := by ring
    simp only [PiLp.toLp_apply]
    rw [this, Real.cos_int_mul_two_pi, sub_self]
  linarith

lemma contDiffOn_kernelLift {s : ℝ} (hsd : s < (d : ℝ)) (a : ℝ) :
    ContDiffOn ℝ ∞ (kernelLift d s a) {y | 0 < theta y} :=
  (RieszPoincare.Providers.TorusCrs.periodicRiesz_smooth_offLattice d s a hsd).mono
    fun _ hy => offLattice_of_theta_pos hy

lemma continuous_torusProj : Continuous (torusProj d) :=
  RieszPoincare.Providers.TorusCrs.lift_continuous d

lemma measurable_kernelLift (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) : Measurable (kernelLift d s a) :=
  (RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s a hs hsd ha).1.comp
    continuous_torusProj.measurable

lemma kernel_D0_cell_bound (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      |kernelLift d s a z| ≤ C * ‖z‖ ^ (-s) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs0 hsd ha
  obtain ⟨M, hM⟩ := far_bound (F := kernelLift d s a)
    (contDiffOn_kernel_nearCell (d := d) (s := s) (a := a) hsd).continuousOn
  refine cell_bound hs0.le (C₁ := c₀ + C₀) (fun z hr hr2 => ?_) hM
  have h1 := (hloc z hr hr2).1
  have h2 : 1 ≤ ‖z‖ ^ (-s) := one_le_rpow_neg_of_lt hr hr2 hs0.le
  rw [kernelLift_eq]
  have := abs_sub_abs_le_abs_sub (RieszKernel d s a 0 (torusProj d z)) (c₀ * ‖z‖ ^ (-s))
  rw [abs_of_pos (by positivity : 0 < c₀ * ‖z‖ ^ (-s))] at this
  nlinarith

lemma integrable_shortLift_rpow (hd : 1 ≤ d) {t : ℝ} (ht : t < d) :
    Integrable (fun x : UnitAddTorus (Fin d) => ‖shortLift d x‖ ^ (-t)) := by
  refine ⟨((continuous_norm.measurable.pow_const _).comp measurable_shortLift).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
  exact lintegral_shortLift_rpow_lt_top hd ht

lemma fderiv_apply_const_eq {F : (E d) → ((E d) →L[ℝ] ℝ)} {y : E d}
    (hF : DifferentiableAt ℝ F y) (v w : E d) :
    fderiv ℝ (fun z => F z v) y w = fderiv ℝ F y w v := by
  have h := HasFDerivAt.clm_apply hF.hasFDerivAt (hasFDerivAt_const v y)
  rw [h.fderiv]
  simp

lemma fderiv_apply_const_eq' {F : (E d) → ((E d) →L[ℝ] ℂ)} {y : E d}
    (hF : DifferentiableAt ℝ F y) (v w : E d) :
    fderiv ℝ (fun z => F z v) y w = fderiv ℝ F y w v := by
  have h := HasFDerivAt.clm_apply hF.hasFDerivAt (hasFDerivAt_const v y)
  rw [h.fderiv]
  simp

lemma rpow_mul_sq {r s : ℝ} (hr : 0 < r) : r ^ (-s - 2) * r ^ 2 = r ^ (-s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring

lemma rpow_mul_self {r s : ℝ} (hr : 0 < r) : r ^ (-(s + 1)) * r = r ^ (-s) := by
  have h : r ^ (-s) = r ^ (-(s + 1)) * r ^ (1 : ℝ) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  rw [h, Real.rpow_one]

/-- Cell bounds for `g`, `Dg`, `D²g` (from the audited local expansion). -/
lemma kernel_cell_bounds (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ z : E d, z ≠ 0 → z ∈ cell d →
      |kernelLift d s a z| ≤ C0 * ‖z‖ ^ (-s) ∧
      (∀ v, |fderiv ℝ (kernelLift d s a) z v| ≤ C1 * ‖z‖ ^ (-(s + 1)) * ‖v‖) ∧
      (∀ i j : Fin d, |fderiv ℝ (fderiv ℝ (kernelLift d s a)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C2 * ‖z‖ ^ (-s - 2)) := by
  obtain ⟨C0, hC0, hB0⟩ := kernel_D0_cell_bound hd hs0 hsd ha
  obtain ⟨C1, hC1, hB1⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  obtain ⟨C2, hC2, hB2⟩ := kernel_D2_cell_bound hd hs0 hsd ha
  rw [← kernelLift_eq] at hB1 hB2
  refine ⟨C0, C1, C2, hC0, hC1, hC2, fun z hz hc => ⟨hB0 z hz hc, fun v => ?_, hB2 z hz hc⟩⟩
  have := (fderiv ℝ (kernelLift d s a) z).le_opNorm v
  rw [← Real.norm_eq_abs]
  exact this.trans (mul_le_mul_of_nonneg_right (hB1 z hz hc) (norm_nonneg _))

/-! ### The double integration by parts -/

/-- `∫ ∂_i∂_j g · φ_{k,ℓ} = ∫ g · ∂_j(∂_i φ_{k,ℓ})` on the torus. -/
theorem integral_hess_phiK (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (k ℓ : Fin d → ℤ) (i j : Fin d) :
    ∫ x, (fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • phiK k ℓ (shortLift d x) =
      ∫ x, kernelLift d s a (shortLift d x) •
        fderiv ℝ (fun y => fderiv ℝ (phiK k ℓ) y (EuclideanSpace.single i 1)) (shortLift d x)
          (EuclideanSpace.single j 1) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hei : ‖(EuclideanSpace.single i 1 : E d)‖ = 1 := by simp
  have hej : ‖(EuclideanSpace.single j 1 : E d)‖ = 1 := by simp
  have hopen : IsOpen {y : E d | 0 < theta y} :=
    isOpen_lt continuous_const contDiff_theta.continuous
  have hGs := contDiffOn_kernelLift (d := d) hsd a
  have hDG : ContDiffOn ℝ ∞ (fderiv ℝ (kernelLift d s a)) {y | 0 < theta y} :=
    hGs.fderiv_of_isOpen hopen (m := ∞) (by simp)
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hB⟩ := kernel_cell_bounds hd hs0 hsd ha
  obtain ⟨M, hM0, hM⟩ := exists_fderiv_phiK_bound (d := d) k ℓ
  have hC : ContDiff ℝ ∞ (phiK (d := d) k ℓ) := contDiff_phiK k ℓ
  have hψ2 : ContDiff ℝ 2 (fun y => fderiv ℝ (phiK k ℓ) y (EuclideanSpace.single i 1)) :=
    ((contDiff_infty.mp hC 3).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hψL : LatInv (fun y => fderiv ℝ (phiK k ℓ) y (EuclideanSpace.single i 1)) :=
    (phiK_latInv k ℓ).fderiv.comp (fun L => L (EuclideanSpace.single i 1))
  obtain ⟨M2, hM2⟩ : ∃ M2, ∀ y, ‖fderiv ℝ (fun y => fderiv ℝ (phiK k ℓ) y
      (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1)‖ ≤ M2 :=
    (hψL.fderiv.comp (fun L => L (EuclideanSpace.single j 1))).exists_bound
      ((hψ2.continuous_fderiv two_ne_zero).clm_apply continuous_const)
  set Kφ : ℝ := 4 * π ^ 2 * ‖freqVec k‖ ^ 2 with hKφ
  have hKφ0 : 0 ≤ Kφ := by positivity
  set K : ℝ := C2 * Kφ + C1 * M + C1 * Kφ + C0 * |M2| + C0 * M with hK
  have p1 := mul_nonneg hC2 hKφ0
  have p2 := mul_nonneg hC1 hM0
  have p3 := mul_nonneg hC1 hKφ0
  have p4 := mul_nonneg hC0 (abs_nonneg M2)
  have p5 := mul_nonneg hC0 hM0
  have hH : Integrable (fun x : UnitAddTorus (Fin d) => K * ‖shortLift d x‖ ^ (-s)) :=
    (integrable_shortLift_rpow hd1 hsd).const_mul K
  have hpt : ∀ x : UnitAddTorus (Fin d), x ≠ 0 → 0 < ‖shortLift d x‖ ∧
      0 < theta (shortLift d x) := fun x hx => by
    have hy0 : shortLift d x ≠ 0 := shortLift_ne_zero hx
    exact ⟨norm_pos_iff.mpr hy0, theta_pos_of_cell (shortLift_mem_cell x) hy0⟩
  -- Step A: u = φ, V = ∂_j g, e = e_i
  have hstepA := ibp_cut hd1 (u := phiK k ℓ)
    (V := fun y => fderiv ℝ (kernelLift d s a) y (EuclideanSpace.single j 1))
    (hC.of_le (by simp)) (phiK_latInv k ℓ) ((hDG.of_le (by simp)).clm_apply contDiffOn_const)
    ((kernelLift_latInv s a).fderiv.comp (fun L => L (EuclideanSpace.single j 1)))
    (measurable_fderiv_apply_const ℝ _ _) (EuclideanSpace.single i 1) hH (fun x hx => by
      obtain ⟨hny, hθ⟩ := hpt x hx
      obtain ⟨-, h1, h2⟩ := hB (shortLift d x) (shortLift_ne_zero hx) (shortLift_mem_cell x)
      have hdiff : DifferentiableAt ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x) :=
        (hDG.contDiffAt (hopen.mem_nhds hθ)).differentiableAt (by simp)
      rw [fderiv_apply_const_eq hdiff]
      have hVy := h1 (EuclideanSpace.single j 1)
      rw [hej, mul_one] at hVy
      have hφy := norm_phiK_le k ℓ (shortLift d x)
      have hDφ := hM (shortLift d x) (EuclideanSpace.single i 1)
      rw [hei, mul_one] at hDφ
      have e1 := rpow_mul_sq (s := s) hny
      have e2 := rpow_mul_self (s := s) hny
      have hp : 0 < ‖shortLift d x‖ ^ (-s) := Real.rpow_pos_of_pos hny _
      refine ⟨?_, ?_, ?_⟩
      · calc _ ≤ C2 * ‖shortLift d x‖ ^ (-s - 2) * (Kφ * ‖shortLift d x‖ ^ 2) := by
              gcongr; exact h2 i j
          _ = C2 * Kφ * ‖shortLift d x‖ ^ (-s) := by rw [← e1]; ring
          _ ≤ K * ‖shortLift d x‖ ^ (-s) := by gcongr; linarith
      · calc _ ≤ C1 * ‖shortLift d x‖ ^ (-(s + 1)) * (M * ‖shortLift d x‖) := by gcongr
          _ = C1 * M * ‖shortLift d x‖ ^ (-s) := by rw [← e2]; ring
          _ ≤ K * ‖shortLift d x‖ ^ (-s) := by gcongr; linarith
      · calc _ ≤ C1 * ‖shortLift d x‖ ^ (-(s + 1)) * (Kφ * ‖shortLift d x‖ ^ 2) /
              ‖shortLift d x‖ := by gcongr
          _ = C1 * Kφ * ‖shortLift d x‖ ^ (-s) := by rw [← e2]; field_simp
          _ ≤ K * ‖shortLift d x‖ ^ (-s) := by gcongr; linarith)
  -- Step B: u = ∂_i φ, V = g, e = e_j
  have hstepB := ibp_cut hd1 (u := fun y => fderiv ℝ (phiK k ℓ) y (EuclideanSpace.single i 1))
    (V := kernelLift d s a) (hψ2.of_le (by norm_num)) hψL (hGs.of_le (by simp))
    (kernelLift_latInv s a) (measurable_kernelLift hd hs hsd ha) (EuclideanSpace.single j 1) hH
    (fun x hx => by
      obtain ⟨hny, hθ⟩ := hpt x hx
      obtain ⟨h0, h1, -⟩ := hB (shortLift d x) (shortLift_ne_zero hx) (shortLift_mem_cell x)
      have hVy := h1 (EuclideanSpace.single j 1)
      rw [hej, mul_one] at hVy
      have hDφ := hM (shortLift d x) (EuclideanSpace.single i 1)
      rw [hei, mul_one] at hDφ
      have e2 := rpow_mul_self (s := s) hny
      have hp : 0 < ‖shortLift d x‖ ^ (-s) := Real.rpow_pos_of_pos hny _
      refine ⟨?_, ?_, ?_⟩
      · calc _ ≤ C1 * ‖shortLift d x‖ ^ (-(s + 1)) * (M * ‖shortLift d x‖) := by gcongr
          _ = C1 * M * ‖shortLift d x‖ ^ (-s) := by rw [← e2]; ring
          _ ≤ K * ‖shortLift d x‖ ^ (-s) := by gcongr; linarith
      · calc _ ≤ C0 * ‖shortLift d x‖ ^ (-s) * |M2| := by
              gcongr; exact (hM2 _).trans (le_abs_self _)
          _ = C0 * |M2| * ‖shortLift d x‖ ^ (-s) := by ring
          _ ≤ K * ‖shortLift d x‖ ^ (-s) := by gcongr; linarith
      · calc _ ≤ C0 * ‖shortLift d x‖ ^ (-s) * (M * ‖shortLift d x‖) / ‖shortLift d x‖ := by
              gcongr
          _ = C0 * M * ‖shortLift d x‖ ^ (-s) := by field_simp
          _ ≤ K * ‖shortLift d x‖ ^ (-s) := by gcongr; linarith)
  have hA' : ∫ x, (fderiv ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) • phiK k ℓ (shortLift d x) =
      ∫ x, (fderiv ℝ (fun y => fderiv ℝ (kernelLift d s a) y (EuclideanSpace.single j 1))
        (shortLift d x) (EuclideanSpace.single i 1)) • phiK k ℓ (shortLift d x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero hd1] with x hx
    obtain ⟨-, hθ⟩ := hpt x hx
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (kernelLift d s a)) (shortLift d x) :=
      (hDG.contDiffAt (hopen.mem_nhds hθ)).differentiableAt (by simp)
    rw [fderiv_apply_const_eq hdiff]
  rw [hA', hstepA, hstepB, neg_neg]

end RieszPoincare.Providers.Ann
