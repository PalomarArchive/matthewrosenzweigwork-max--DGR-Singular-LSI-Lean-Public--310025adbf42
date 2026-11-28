import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigDivergence
import RieszPoincare.Providers.EuclidIBP.SecondOrder

set_option autoImplicit false

/-!
# Pointwise bounds for the transverse plane-wave fields (E-27, `FrequencyLimitStep`)

For `w = envField n ξ h k m b` (`w(x) = |k|^{-(d+ξ)/2} h(x) trig_b(k·x) P_k e_m`) and its common
deformation `Y = D_w` (`Y_i = w(x_i)`), with `a = |k|^{-(d+ξ)/2}`:

* `‖Y(X)‖ ≤ 2a ∑_i |h(x_i)|`;
* `|D_Y div Y (X)| ≤ 4a² ∑_i |h(x_i)| ‖D²h(x_i)‖`;
* `‖DY(X) Y(X)‖ ≤ 4a² ∑_i |h(x_i)| ‖Dh(x_i)‖`;

(the phase derivatives drop out because `k ⊥ P_k e_m`), and the generic chain rule
`D_Y(D_Y σ) = D²σ[Y,Y] + Dσ[DY·Y]`.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoFreq

open RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

lemma abs_trig_le (b : Bool) (t : ℝ) : |trig b t| ≤ 1 := by
  cases b
  · exact Real.abs_sin_le_one t
  · exact Real.abs_cos_le_one t

lemma amp_nonneg (ξ : ℝ) (k : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ amp n ξ k := by
  unfold amp; positivity

lemma norm_transv_le (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) :
    ‖transv k m‖ ≤ 2 := by
  unfold transv
  refine (norm_sub_le _ _).trans ?_
  rw [PiLp.norm_single, norm_one, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne k 0 with h | h
  · subst h; norm_num
  · have hk : 0 < ‖k‖ := norm_pos_iff.mpr h
    have h1 : |⟪k, EuclideanSpace.single m (1 : ℝ)⟫| ≤ ‖k‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [PiLp.norm_single, norm_one, mul_one]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖k‖ ^ 2)]
    have : |⟪k, EuclideanSpace.single m (1 : ℝ)⟫| / ‖k‖ ^ 2 * ‖k‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    linarith

lemma norm_envField_le (ξ : ℝ) (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) (b : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖envField n ξ h k m b x‖ ≤ 2 * amp n ξ k * |h x| := by
  rw [envField_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (amp_nonneg ξ k)]
  have ht := abs_trig_le b ⟪k, x⟫
  have htr := norm_transv_le k m
  have h1 : |trig b ⟪k, x⟫| * ‖transv k m‖ ≤ 2 := by
    nlinarith [abs_nonneg (trig b ⟪k, x⟫), norm_nonneg (transv k m)]
  have h0 : 0 ≤ amp n ξ k * |h x| := mul_nonneg (amp_nonneg ξ k) (abs_nonneg _)
  calc amp n ξ k * |h x| * |trig b ⟪k, x⟫| * ‖transv k m‖
      = (amp n ξ k * |h x|) * (|trig b ⟪k, x⟫| * ‖transv k m‖) := by ring
    _ ≤ (amp n ξ k * |h x|) * 2 := mul_le_mul_of_nonneg_left h1 h0
    _ = 2 * amp n ξ k * |h x| := by ring

lemma inner_k_envField (ξ : ℝ) (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) (b : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ⟪k, envField n ξ h k m b x⟫ = 0 := by
  rw [envField_eq, inner_smul_right, inner_k_transv, mul_zero]

/-- `‖(w·∇)w(x)‖ ≤ 4a²|h(x)| ‖Dh(x)‖`. -/
lemma norm_fderiv_envField_self_le {ξ : ℝ} {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hh : DifferentiableAt ℝ h x)
    (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) (b : Bool) :
    ‖fderiv ℝ (envField n ξ h k m b) x (envField n ξ h k m b x)‖ ≤
      4 * amp n ξ k ^ 2 * (|h x| * ‖fderiv ℝ h x‖) := by
  rw [fderiv_envField hh, inner_k_envField]
  simp only [mul_zero, add_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (amp_nonneg ξ k)]
  have hD : |fderiv ℝ h x (envField n ξ h k m b x)| ≤
      ‖fderiv ℝ h x‖ * (2 * amp n ξ k * |h x|) := by
    have := (fderiv ℝ h x).le_opNorm (envField n ξ h k m b x)
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_envField_le ξ h k m b x) (norm_nonneg _))
  have ht := abs_trig_le b ⟪k, x⟫
  have htr := norm_transv_le k m
  have ha := amp_nonneg ξ k
  have hD0 : 0 ≤ |fderiv ℝ h x (envField n ξ h k m b x)| := abs_nonneg _
  have e1 : |fderiv ℝ h x (envField n ξ h k m b x)| * |trig b ⟪k, x⟫| ≤
      ‖fderiv ℝ h x‖ * (2 * amp n ξ k * |h x|) := by
    calc _ ≤ |fderiv ℝ h x (envField n ξ h k m b x)| * 1 := mul_le_mul_of_nonneg_left ht hD0
      _ ≤ _ := by rw [mul_one]; exact hD
  have hR : 0 ≤ amp n ξ k * (‖fderiv ℝ h x‖ * (2 * amp n ξ k * |h x|)) :=
    mul_nonneg ha (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) ha)
      (abs_nonneg _)))
  calc amp n ξ k * (|fderiv ℝ h x (envField n ξ h k m b x)| * |trig b ⟪k, x⟫|) * ‖transv k m‖
      ≤ amp n ξ k * (‖fderiv ℝ h x‖ * (2 * amp n ξ k * |h x|)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 ha) htr (norm_nonneg _) hR
    _ = _ := by ring

/-- `|w·∇ div w(x)| ≤ 4a²|h(x)| ‖D²h(x)‖`. -/
lemma abs_fderiv_odiv_envField_self_le {ξ : ℝ} {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : ContDiff ℝ 2 h) (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) (b : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |fderiv ℝ (odiv (envField n ξ h k m b)) x (envField n ξ h k m b x)| ≤
      4 * amp n ξ k ^ 2 * (|h x| * ‖fderiv ℝ (fderiv ℝ h) x‖) := by
  rw [(hasFDerivAt_odiv_envField hh k m b x).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    innerSL_apply_apply, ContinuousLinearMap.flip_apply, inner_k_envField, mul_zero, zero_add]
  have hB := (fderiv ℝ (fderiv ℝ h) x).le_opNorm₂ (envField n ξ h k m b x) (transv k m)
  rw [Real.norm_eq_abs] at hB
  have hw := norm_envField_le ξ h k m b x
  have htr := norm_transv_le k m
  have ht := abs_trig_le b ⟪k, x⟫
  have ha := amp_nonneg ξ k
  have hB' : |fderiv ℝ (fderiv ℝ h) x (envField n ξ h k m b x) (transv k m)| ≤
      ‖fderiv ℝ (fderiv ℝ h) x‖ * (2 * amp n ξ k * |h x|) * 2 := by
    refine hB.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw (ContinuousLinearMap.opNorm_nonneg _)) htr
      (norm_nonneg _) ?_)
    exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) ha) (abs_nonneg _))
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  have hR : 0 ≤ ‖fderiv ℝ (fderiv ℝ h) x‖ * (2 * amp n ξ k * |h x|) * 2 :=
    mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) ha)
      (abs_nonneg _))) (by norm_num)
  calc amp n ξ k * |trig b ⟪k, x⟫| *
        |fderiv ℝ (fderiv ℝ h) x (envField n ξ h k m b x) (transv k m)|
      ≤ amp n ξ k * 1 * (‖fderiv ℝ (fderiv ℝ h) x‖ * (2 * amp n ξ k * |h x|) * 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht ha) hB' (abs_nonneg _) (by simpa using ha)
    _ = _ := by ring

/-! ### Configuration level -/

lemma norm_sq_configEquiv {d : ℕ} (z : Fin N → OneParticle d) :
    ‖configEquiv d N z‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

lemma norm_configEquiv_le {d : ℕ} (z : Fin N → OneParticle d) :
    ‖configEquiv d N z‖ ≤ ∑ i, ‖z i‖ := by
  have h1 := norm_sq_configEquiv z
  have h2 : ∑ i, ‖z i‖ ^ 2 ≤ (∑ i, ‖z i‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  have h3 : 0 ≤ ∑ i, ‖z i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  nlinarith [norm_nonneg (configEquiv d N z)]

lemma norm_commonField_le {d : ℕ} (v : OneParticle d → OneParticle d) (X : ParticleConfig d N) :
    ‖commonField (N := N) v X‖ ≤ ∑ i, ‖v (ParticlePosition X i)‖ :=
  norm_configEquiv_le _

lemma fderiv_commonField_apply {d : ℕ} {v : OneParticle d → OneParticle d}
    (hv : Differentiable ℝ v) (X W : ParticleConfig d N) :
    fderiv ℝ (commonField (N := N) v) X W =
      configEquiv d N (fun i => fderiv ℝ v (ParticlePosition X i) (ParticlePosition W i)) := by
  have hG : HasFDerivAt (fun X : ParticleConfig d N => fun i => v (ParticlePosition X i))
      (ContinuousLinearMap.pi fun i => (fderiv ℝ v (ParticlePosition X i)).comp (posCLM d N i))
      X := by
    refine hasFDerivAt_pi'.mpr fun i => ?_
    exact (hv _).hasFDerivAt.comp X (posCLM d N i).hasFDerivAt
  have hY := (configEquiv d N).hasFDerivAt.comp X hG
  have hYeq : (⇑(configEquiv d N) ∘ fun X : ParticleConfig d N => fun i =>
      v (ParticlePosition X i)) = commonField (N := N) v := rfl
  rw [hYeq] at hY
  rw [hY.fderiv]
  rfl

lemma particlePosition_commonField' {d : ℕ} (v : OneParticle d → OneParticle d)
    (X : ParticleConfig d N) (i : Fin N) :
    ParticlePosition (commonField v X) i = v (ParticlePosition X i) := by
  ext j; rfl

/-- `‖D_w(X)‖ ≤ 2a ∑_i |h(x_i)|`. -/
lemma norm_commonField_envField_le (ξ : ℝ) (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) (b : Bool)
    (X : ParticleConfig (n + 1) N) :
    ‖commonField (N := N) (envField n ξ h k m b) X‖ ≤
      2 * amp n ξ k * ∑ i, |h (ParticlePosition X i)| := by
  refine (norm_commonField_le _ X).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => norm_envField_le ξ h k m b _

/-- `‖DY(X) Y(X)‖ ≤ 4a² ∑_i |h(x_i)| ‖Dh(x_i)‖` for `Y = D_w`. -/
lemma norm_fderiv_commonField_self_le {ξ : ℝ} {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : ContDiff ℝ 2 h) (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) (b : Bool)
    (X : ParticleConfig (n + 1) N) :
    ‖fderiv ℝ (commonField (N := N) (envField n ξ h k m b)) X
        (commonField (envField n ξ h k m b) X)‖ ≤
      4 * amp n ξ k ^ 2 * ∑ i, |h (ParticlePosition X i)| *
        ‖fderiv ℝ h (ParticlePosition X i)‖ := by
  have hv : Differentiable ℝ (envField n ξ h k m b) :=
    (contDiff_envField hh k m b).differentiable two_ne_zero
  rw [fderiv_commonField_apply hv]
  refine (norm_configEquiv_le _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [particlePosition_commonField']
  exact norm_fderiv_envField_self_le ((hh.differentiable two_ne_zero) _) k m b

/-- `|D_Y div Y(X)| ≤ 4a² ∑_i |h(x_i)| ‖D²h(x_i)‖` for `Y = D_w`. -/
lemma abs_dD_cdiv_commonField_le {ξ : ℝ} {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : ContDiff ℝ 2 h) (k : EuclideanSpace ℝ (Fin (n + 1))) (m : Fin (n + 1)) (b : Bool)
    (X : ParticleConfig (n + 1) N) :
    |dD (cdiv (commonField (N := N) (envField n ξ h k m b)))
        (commonField (envField n ξ h k m b)) X| ≤
      4 * amp n ξ k ^ 2 * ∑ i, |h (ParticlePosition X i)| *
        ‖fderiv ℝ (fderiv ℝ h) (ParticlePosition X i)‖ := by
  rw [dD_cdiv_commonField hh k m b X]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => abs_fderiv_odiv_envField_self_le hh k m b _

/-! ### Generic second directional derivative -/

section Generic

variable {ι : Type*} [Fintype ι]

/-- `D_Y(D_Y σ) = D²σ[Y,Y] + Dσ[DY·Y]`. -/
lemma dD_dD_eq {σ : EuclideanSpace ℝ ι → ℝ} {Y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hσ : ContDiff ℝ 2 σ) {X : EuclideanSpace ℝ ι} (hY : DifferentiableAt ℝ Y X) :
    dD (dD σ Y) Y X = fderiv ℝ (fderiv ℝ σ) X (Y X) (Y X) +
      fderiv ℝ σ X (fderiv ℝ Y X (Y X)) := by
  have hc : HasFDerivAt (fderiv ℝ σ) (fderiv ℝ (fderiv ℝ σ) X) X :=
    ((hσ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero X).hasFDerivAt
  have hd := hc.clm_apply hY.hasFDerivAt
  have e : dD σ Y = fun X => fderiv ℝ σ X (Y X) := rfl
  show fderiv ℝ (dD σ Y) X (Y X) = _
  rw [e, hd.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

lemma abs_dD_le {f : EuclideanSpace ℝ ι → ℝ} {Y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (X : EuclideanSpace ℝ ι) : |dD f Y X| ≤ ‖fderiv ℝ f X‖ * ‖Y X‖ := by
  have := (fderiv ℝ f X).le_opNorm (Y X)
  rwa [Real.norm_eq_abs] at this

lemma abs_dD_dD_le {σ : EuclideanSpace ℝ ι → ℝ} {Y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hσ : ContDiff ℝ 2 σ) {X : EuclideanSpace ℝ ι} (hY : DifferentiableAt ℝ Y X) :
    |dD (dD σ Y) Y X| ≤ ‖fderiv ℝ (fderiv ℝ σ) X‖ * ‖Y X‖ ^ 2 +
      ‖fderiv ℝ σ X‖ * ‖fderiv ℝ Y X (Y X)‖ := by
  rw [dD_dD_eq hσ hY]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have := (fderiv ℝ (fderiv ℝ σ) X).le_opNorm₂ (Y X) (Y X)
    rw [Real.norm_eq_abs] at this
    nlinarith
  · have := (fderiv ℝ σ X).le_opNorm (fderiv ℝ Y X (Y X))
    rwa [Real.norm_eq_abs] at this

end Generic

end RieszPoincare.Providers.WholeRmesoFreq
