module

public import RieszPoincare.Providers.TorusCrs.FarImages
public import RieszPoincare.Defs.torusProj

@[expose] public section

/-!
# Periodic Riesz kernel: local expansion at the origin (replaces `ext:crs`)

For `0 < s < d`, `0 < a`, and `0 < ‖y‖ < 3/4`,

  `RieszKernel d s a 0 (torusProj d y) = c_{d,s} ‖y‖^{-s} + R y`

with `c_{d,s} = a Γ(s/2) / (2^{d-s} π^{d/2} Γ((d-s)/2)) > 0` and `R` smooth on `ball 0 (3/4)`.
Route (SC-1 report): heat-kernel representation, Poisson summation, splitting off the `n = 0`
Gaussian image, and the Euclidean Mellin identity for that image.
-/

open MeasureTheory Set Function Filter
open scoped ContDiff Topology

namespace RieszPoincare.Providers.TorusCrs

theorem torusProj_eq_torusLift (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    RieszPoincareDraft.torusProj d y = TorusLift d y := rfl

theorem torusLift_ne_zero_of_norm_lt_one {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (hy0 : 0 < ‖y‖) (hy : ‖y‖ < 1) : TorusLift d y ≠ 0 := by
  intro h
  apply (norm_pos_iff.mp hy0)
  ext j
  have hj := congrFun h j
  change ((y j : ℝ) : AddCircle (1 : ℝ)) = 0 at hj
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hj
  have hk' : (k : ℝ) = y j := by simpa using hk
  have hyj : ‖y j‖ ≤ ‖y‖ := PiLp.norm_apply_le y j
  rw [Real.norm_eq_abs] at hyj
  have h1 : |(k : ℝ)| < 1 := by rw [hk']; linarith
  have h2 : |k| < 1 := by exact_mod_cast h1
  have h3 : k = 0 := by
    rcases abs_lt.mp h2 with ⟨h4, h5⟩
    omega
  rw [← hk', h3]
  simp

/-- Euclidean Mellin identity (substitution `t ↦ 1/t` and the Gamma integral). -/
theorem gauss_mellin (b σ : ℝ) (hσ : 0 < σ) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (-σ - 1) * Real.exp (-b / t)) (Ioi 0) ∧
    ∫ t in Ioi 0, t ^ (-σ - 1) * Real.exp (-b / t) = (1 / b) ^ σ * Real.Gamma σ := by
  set g : ℝ → ℝ := fun t => t ^ (-σ - 1) * Real.exp (-b / t) with hg
  have hcongr : EqOn (fun x : ℝ => (|(-1:ℝ)| * x ^ ((-1:ℝ) - 1)) • g (x ^ (-1:ℝ)))
      (fun x => x ^ (σ - 1) * Real.exp (-(b * x))) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [hg, smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one]
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, div_inv_eq_mul]
    rw [← mul_assoc, ← Real.rpow_add hx]
    congr 2 <;> ring
  have hint : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * Real.exp (-(b * x))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := b)
      (by linarith) one_pos hb
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one, neg_mul]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)]
    exact hint.congr_fun hcongr.symm measurableSet_Ioi
  · rw [← integral_comp_rpow_Ioi g (p := -1) (by norm_num),
      setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hb

theorem image_zero_eq {d : ℕ} (s : ℝ) (t : ℝ) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    image (((d : ℝ) - s) / 2) (0 : Fin d → ℤ) t y =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (t ^ (-(s / 2) - 1) * Real.exp (-(‖y‖ ^ 2 / 4) / t)) := by
  simp only [image, latticePoint_zero, add_zero]
  rw [Real.mul_rpow (by positivity) ht.le]
  have he : t ^ ((((d : ℝ) - s) / 2) - 1) * t ^ (-(d : ℝ) / 2) = t ^ (-(s / 2) - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hx : -‖y‖ ^ 2 / (4 * t) = -(‖y‖ ^ 2 / 4) / t := by
    field_simp
  rw [hx]
  calc _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((t ^ ((((d : ℝ) - s) / 2) - 1) * t ^ (-(d : ℝ) / 2)) *
          Real.exp (-(‖y‖ ^ 2 / 4) / t)) := by ring
    _ = _ := by rw [he]

/-- The `n = 0` Gaussian image integrates (over all `t > 0`) to an exact multiple of `‖y‖^{-s}`. -/
theorem image_zero_mellin {d : ℕ} (s : ℝ) (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d))
    (hy : 0 < ‖y‖) :
    IntegrableOn (fun t => image (((d : ℝ) - s) / 2) (0 : Fin d → ℤ) t y) (Ioi 0) ∧
    ∫ t in Ioi 0, image (((d : ℝ) - s) / 2) (0 : Fin d → ℤ) t y =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 ^ s * Real.Gamma (s / 2)) * ‖y‖ ^ (-s) := by
  have hb : 0 < ‖y‖ ^ 2 / 4 := by positivity
  obtain ⟨hi, he⟩ := gauss_mellin (‖y‖ ^ 2 / 4) (s / 2) (by linarith) hb
  have hcongr : EqOn (fun t => image (((d : ℝ) - s) / 2) (0 : Fin d → ℤ) t y)
      (fun t => (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (t ^ (-(s / 2) - 1) * Real.exp (-(‖y‖ ^ 2 / 4) / t))) (Ioi 0) :=
    fun t ht => image_zero_eq s t ht y
  have hi2 : IntegrableOn (fun t => (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      (t ^ (-(s / 2) - 1) * Real.exp (-(‖y‖ ^ 2 / 4) / t))) (Ioi 0) := hi.const_mul _
  refine ⟨hi2.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, he]
  have hpow : (1 / (‖y‖ ^ 2 / 4)) ^ (s / 2) = 2 ^ s * ‖y‖ ^ (-s) := by
    have h1 : 1 / (‖y‖ ^ 2 / 4) = (2 * ‖y‖⁻¹) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; field_simp; norm_num
    rw [h1, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (s / 2) = s by ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hy.le, Real.rpow_neg hy.le]
  rw [hpow]
  ring

/-- The smooth remainder: `A (R₂ − R₁ − 1/α + R₃)` in the notation of SC-1. -/
noncomputable def localRemainder (d : ℕ) (s a : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  a / Real.Gamma (((d : ℝ) - s) / 2) *
    (farIntegral d (((d : ℝ) - s) / 2) y - longGauss d (((d : ℝ) - s) / 2) y -
      (∫ t in Ioc 0 1, t ^ ((((d : ℝ) - s) / 2) - 1)) +
      ∫ t in Ioi (1 : ℝ), t ^ ((((d : ℝ) - s) / 2) - 1) * (HeatKernel d t (TorusLift d y) - 1))

/-- The singular coefficient, in the form produced by the proof. -/
noncomputable def localCoeff (d : ℕ) (s a : ℝ) : ℝ :=
  a / Real.Gamma (((d : ℝ) - s) / 2) *
    ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 ^ s * Real.Gamma (s / 2)))

theorem localCoeff_eq (d : ℕ) (s a : ℝ) :
    localCoeff d s a = a * Real.Gamma (s / 2) /
      (2 ^ ((d : ℝ) - s) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2)) := by
  have h1 : (4 * Real.pi) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ (-(d : ℝ)) * Real.pi ^ (-(d : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h2 : (2 : ℝ) ^ (-(d : ℝ)) * 2 ^ s = (2 ^ ((d : ℝ) - s))⁻¹ := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_neg (by norm_num)]
    ring_nf
  have h3 : Real.pi ^ (-(d : ℝ) / 2) = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg Real.pi_pos.le]
    ring_nf
  unfold localCoeff
  rw [h1, h3]
  calc _ = a / Real.Gamma (((d : ℝ) - s) / 2) *
        (((2 : ℝ) ^ (-(d : ℝ)) * 2 ^ s) * (Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma (s / 2)) := by
        ring
    _ = _ := by rw [h2]; field_simp

theorem localCoeff_pos (d : ℕ) (s a : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    0 < localCoeff d s a := by
  have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
  have hg1 := Real.Gamma_pos_of_pos hα
  have hg2 := Real.Gamma_pos_of_pos (show 0 < s / 2 by linarith)
  unfold localCoeff
  have : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos two_pos _
  positivity

/-- Core decomposition on the punctured ball of radius `3/4`. -/
theorem kernel_local_decomposition (d : ℕ) (s a : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ))
    (y : EuclideanSpace ℝ (Fin d)) (hy0 : 0 < ‖y‖) (hy : ‖y‖ < 3 / 4) :
    RieszKernel d s a 0 (TorusLift d y) =
      localCoeff d s a * ‖y‖ ^ (-s) + localRemainder d s a y := by
  set α : ℝ := ((d : ℝ) - s) / 2 with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  have hlift : TorusLift d y ≠ 0 := torusLift_ne_zero_of_norm_lt_one y hy0 (by linarith)
  have hk : RieszKernel d s a 0 (TorusLift d y) =
      a / Real.Gamma α * ∫ t in Ioi 0, t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1) := by
    simp only [RieszKernel, hlift, and_false, if_false, add_zero]
    rfl
  have hyball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) := by simpa using hy
  have hF := farImage_integrable d α y hyball
  have hF' : Integrable (fun p : ℝ × (Fin d → ℤ) => farImage α p.2 p.1 y)
      ((volume.restrict (Ioc 0 1)).prod Measure.count) := hF
  have hae : (fun t : ℝ => ∫ n : Fin d → ℤ, farImage α n t y ∂Measure.count)
      =ᵐ[volume.restrict (Ioc 0 1)]
      (fun t : ℝ => t ^ (α - 1) * HeatKernel d t (TorusLift d y) - image α 0 t y) := by
    filter_upwards [hF'.prod_right_ae, ae_restrict_mem measurableSet_Ioc] with t hf ht
    rw [integral_countable hf]
    simp only [count_real_singleton, one_smul]
    have hsum : Summable (fun n : Fin d → ℤ => farImage α n t y) :=
      (integrable_count_iff.mp hf).of_norm
    rw [← image_tsum d α t ht.1 y, Summable.tsum_eq_add_tsum_ite' (0 : Fin d → ℤ)
      (f := fun n => image α n t y) (by
        convert hsum using 1
        funext n
        by_cases hn : n = 0 <;> simp [Function.update_apply, farImage, hn])]
    simp only [farImage]
    ring
  have hshort_int : IntegrableOn
      (fun t : ℝ => t ^ (α - 1) * HeatKernel d t (TorusLift d y) - image α 0 t y) (Ioc 0 1) :=
    hF'.integral_prod_left.congr hae
  have hshort_eq : (∫ t in Ioc 0 1,
      (t ^ (α - 1) * HeatKernel d t (TorusLift d y) - image α 0 t y)) = farIntegral d α y := by
    unfold farIntegral μ
    rw [integral_prod _ hF']
    exact (integral_congr_ae hae).symm
  obtain ⟨hmel_int, hmel_eq⟩ := image_zero_mellin (d := d) s hs y hy0
  rw [← hαdef] at hmel_int hmel_eq
  have hI0c : IntegrableOn (fun t => image α (0 : Fin d → ℤ) t y) (Ioc 0 1) :=
    hmel_int.mono_set Ioc_subset_Ioi_self
  have hI1 : IntegrableOn (fun t => image α (0 : Fin d → ℤ) t y) (Ioi 1) :=
    hmel_int.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit0 : (∫ t in Ioi 0, image α (0 : Fin d → ℤ) t y) =
      (∫ t in Ioc 0 1, image α (0 : Fin d → ℤ) t y) + longGauss d α y := by
    unfold longGauss
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI0c hI1]
  have hw : IntegrableOn (fun t : ℝ => t ^ (α - 1)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hfun : (fun t : ℝ => t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1)) =
      (fun t : ℝ => ((t ^ (α - 1) * HeatKernel d t (TorusLift d y) - image α 0 t y) +
        image α 0 t y) - t ^ (α - 1)) := by
    funext t; ring
  have hsint : IntegrableOn (fun t : ℝ => t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1))
      (Ioc 0 1) := by
    rw [hfun]; exact (hshort_int.add hI0c).sub hw
  have hseq : (∫ t in Ioc 0 1, t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1)) =
      farIntegral d α y + (∫ t in Ioc 0 1, image α (0 : Fin d → ℤ) t y) -
        ∫ t in Ioc 0 1, t ^ (α - 1) := by
    have h1 : IntegrableOn (fun t : ℝ => (t ^ (α - 1) * HeatKernel d t (TorusLift d y) -
        image α 0 t y) + image α 0 t y) (Ioc 0 1) := hshort_int.add hI0c
    rw [hfun, integral_sub h1 hw, integral_add hshort_int hI0c, hshort_eq]
  obtain ⟨C, _, htailint⟩ := (RieszHeatTail d α hα).2
  have htint : IntegrableOn (fun t : ℝ => t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1))
      (Ioi 1) volume := (htailint (TorusLift d y)).1
  have hsplit : (∫ t in Ioi 0, t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1)) =
      (∫ t in Ioc 0 1, t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1)) +
      (∫ t in Ioi 1, t ^ (α - 1) * (HeatKernel d t (TorusLift d y) - 1)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hsint htint]
  have hIoc0 : (∫ t in Ioc 0 1, image α (0 : Fin d → ℤ) t y) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 ^ s * Real.Gamma (s / 2)) * ‖y‖ ^ (-s) -
        longGauss d α y := by
    rw [← hmel_eq, hsplit0]; ring
  rw [hk, hsplit, hseq, hIoc0]
  unfold localCoeff localRemainder
  rw [← hαdef]
  ring

theorem localRemainder_smooth (d : ℕ) (s a : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ)) :
    ContDiffOn ℝ ∞ (localRemainder d s a) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) := by
  have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
  have hα' : ((d : ℝ) - s) / 2 - 1 - (d : ℝ) / 2 < -1 := by linarith
  unfold localRemainder
  apply contDiffOn_const.mul
  apply ContDiffOn.add
  · exact ((farIntegral_smooth d _).sub (longGauss_smooth d _ hα').contDiffOn).sub contDiffOn_const
  · exact (RieszHeatTail d _ hα).1.contDiffOn

end RieszPoincare.Providers.TorusCrs
