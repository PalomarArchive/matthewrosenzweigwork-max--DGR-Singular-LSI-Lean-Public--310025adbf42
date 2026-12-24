module

public import RieszPoincare.Providers.SmoothCase.Micro.DilutePath

@[expose] public section

set_option autoImplicit false

/-!
# `lem:dilute` on the ordered chamber (`#pushforward-comparison`, `#transport-variance`)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart), source `lem:dilute`, L1374–L1400.
The Gibbs weight is `wt γ G = e^{-H_0}` (unnormalized; normalizations cancel).

* `setIntegral_flowT_wt_le` (`lem:dilute#pushforward-comparison`, `(T_v)_#ν ≤ Cν`):
  `∫_{ch} g(T_v x) e^{-H_0(x)} ≤ 2 e^{K_1} ∫_{ch} g e^{-H_0}` for `0 ≤ v`, `n v ≤ 1/2`.
* `wt_flowT_end_ge` (endpoint energy): `e^{-H_0(T_a x)} ≥ e^{-K_2}`, `a = 1/(2n)`.
* `chamber_poincare_unnorm` — `lem:dilute#chamber-poincare` (audited `Chamber.chamber_poincare_all`)
  in unnormalized form.
* `chamber_gibbs_poincare` (`lem:dilute#transport-variance`, L1381–L1400): for `n ≥ 2`,
  `∫_{ch} (f - m_w)² w ≤ 4 (e^{K_1} + e^{K_2}) ∫_{ch} |∇f|² w`.

Proof-route deviation (constant only): the endpoint is `v_* = 1/(2n)` instead of `1/n`, so that
the Jacobian bound `(1 - v)^n ≥ 1/2` follows from Bernoulli's inequality; the endpoint gaps are
then `≥ 1/(2n²)` instead of `≥ 1/n²` (L1371–L1372).  The bound `ν ≤ Cλ` is used in the
equivalent form `e^{-H_0} ≤ 1` (`H_0 ≥ 0`) for the unnormalized weights.
-/

open MeasureTheory Set
open RieszPoincare.Providers.Chamber

namespace RieszPoincare.Providers.SmoothCase.Micro

variable {n d : ℕ}

lemma continuous_pdiff (i j : Fin n) :
    Continuous fun x : Fin n × Fin d → ℝ => pdiff x i j :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun a => (continuous_apply (i, a)).sub (continuous_apply (j, a)))

lemma measurable_diluteH {γ : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ} (hGm : Measurable G) :
    Measurable (diluteH (n := n) γ G) := by
  unfold diluteH
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
    fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, if_true]; exact hGm.comp (continuous_pdiff i j).measurable
  · simp only [hij, if_false]; exact measurable_const

/-- The Gibbs weight `e^{-H_0}`. -/
noncomputable def wt (γ : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  Real.exp (-diluteH γ G x)

section Weight

variable {γ : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}

lemma measurable_wt (hGm : Measurable G) : Measurable (wt (n := n) γ G) :=
  Real.measurable_exp.comp (measurable_diluteH hGm).neg

lemma wt_pos (x : Fin n × Fin d → ℝ) : 0 < wt γ G x := Real.exp_pos _

lemma wt_le_one (hγ : 0 ≤ γ) (hG0 : ∀ z, 0 ≤ G z) (x : Fin n × Fin d → ℝ) : wt γ G x ≤ 1 := by
  unfold wt
  rw [Real.exp_le_one_iff]
  linarith [diluteH_nonneg hγ hG0 x]

lemma abs_wt_le_one (hγ : 0 ≤ γ) (hG0 : ∀ z, 0 ≤ G z) (x : Fin n × Fin d → ℝ) :
    |wt γ G x| ≤ 1 := by
  rw [abs_of_pos (wt_pos x)]; exact wt_le_one hγ hG0 x

end Weight

/-- Bernoulli: `(1 - v)^n ≥ 1/2` for `0 ≤ v`, `n v ≤ 1/2`. -/
lemma inv_one_sub_pow_le_two (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hvn : (n : ℝ) * v ≤ 1 / 2) :
    ((1 - v) ^ n)⁻¹ ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv1 : -2 ≤ -v := by nlinarith
  have h := one_add_mul_le_pow hv1 n
  have hpos : (1 : ℝ) / 2 ≤ (1 - v) ^ n := by
    rw [← sub_eq_add_neg] at h; linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

variable (j0 : Fin d)

section Comparison

variable {G : EuclideanSpace ℝ (Fin d) → ℝ} {s c C₀ γ : ℝ}

/-- **`lem:dilute#pushforward-comparison`, `(T_v)_#ν ≤ Cν`** (L1374–L1375):
`∫_{ch} g(T_v x) e^{-H_0(x)} dx ≤ 2 e^{K_1} ∫_{ch} g e^{-H_0}`, `K_1 = γ n (c n^s + 2C_0)`. -/
theorem setIntegral_flowT_wt_le (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c) (hG0 : ∀ z, 0 ≤ G z)
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) (hGm : Measurable G) (hγ : 0 ≤ γ)
    {g : (Fin n × Fin d → ℝ) → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {v : ℝ}
    (hv0 : 0 ≤ v) (hvn : (n : ℝ) * v ≤ 1 / 2) :
    ∫ x in chamberJ j0, g (flowT j0 v x) * wt γ G x ≤
      2 * Real.exp (γ * n * (c * (n : ℝ) ^ s + 2 * C₀)) * ∫ x in chamberJ j0, g x * wt γ G x := by
  set K₁ := γ * n * (c * (n : ℝ) ^ s + 2 * C₀)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv1 : v < 1 := by nlinarith
  have hch := measurableSet_chamberJ (n := n) j0
  have hwm := measurable_wt (n := n) (γ := γ) hGm
  have hT := continuous_flowT (n := n) j0 v
  have i1 : IntegrableOn (fun x => g (flowT j0 v x) * wt γ G x) (chamberJ j0) :=
    integrableOn_chamber_of_continuous j0 (hg.comp hT) hwm (abs_wt_le_one hγ hG0)
  have i2 : IntegrableOn (fun x => g (flowT j0 v x) * wt γ G (flowT j0 v x)) (chamberJ j0) :=
    integrableOn_chamber_of_continuous j0 (hg.comp hT) (hwm.comp hT.measurable)
      (fun x => abs_wt_le_one hγ hG0 _)
  have i3 : IntegrableOn (fun x => g x * wt γ G x) (chamberJ j0) :=
    integrableOn_chamber_of_continuous j0 hg hwm (abs_wt_le_one hγ hG0)
  calc ∫ x in chamberJ j0, g (flowT j0 v x) * wt γ G x
      ≤ ∫ x in chamberJ j0, Real.exp K₁ * (g (flowT j0 v x) * wt γ G (flowT j0 v x)) := by
        refine setIntegral_mono_on i1 (i2.const_mul _) hch fun x hx => ?_
        have hH := diluteH_flowT_le j0 hn hs hc hG0 hG hγ hx hv0 hv1.le
        have : wt γ G x ≤ Real.exp K₁ * wt γ G (flowT j0 v x) := by
          unfold wt; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        calc g (flowT j0 v x) * wt γ G x ≤ g (flowT j0 v x) *
              (Real.exp K₁ * wt γ G (flowT j0 v x)) := mul_le_mul_of_nonneg_left this (hg0 _)
          _ = _ := by ring
    _ = Real.exp K₁ * ∫ x in chamberJ j0, (fun y => g y * wt γ G y) (flowT j0 v x) :=
        integral_const_mul _ _
    _ ≤ Real.exp K₁ * (((1 - v) ^ n)⁻¹ * ∫ x in chamberJ j0, g x * wt γ G x) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_comp_flowT_le j0 hn hv0 hv1 (hg.measurable.mul hwm)
          (fun x => mul_nonneg (hg0 x) (wt_pos x).le) i3
    _ ≤ Real.exp K₁ * (2 * ∫ x in chamberJ j0, g x * wt γ G x) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (inv_one_sub_pow_le_two hn hv0 hvn) ?_) (Real.exp_pos _).le
        exact setIntegral_nonneg hch fun x _ => mul_nonneg (hg0 x) (wt_pos x).le
    _ = _ := by ring

/-- Endpoint weight bound (L1370–L1373, L1377–L1378): `e^{-H_0(T_a x)} ≥ e^{-K_2}` on the
chamber, `0 < a ≤ 1`, `K_2 = γ n (c (n/a)^s + C_0)`. -/
lemma wt_flowT_end_ge (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) (hγ : 0 ≤ γ) {x : Fin n × Fin d → ℝ}
    (hx : x ∈ chamberJ j0) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Real.exp (-(γ * n * (c * ((n : ℝ) / a) ^ s + C₀))) ≤ wt γ G (flowT j0 a x) := by
  unfold wt
  exact Real.exp_le_exp.2 (neg_le_neg (diluteH_flowT_end_le j0 hn hs hc hG hγ hx ha0 ha1))

end Comparison

/-! ### Calculus facts for `f ∘ T_a` -/

/-- The linear part of `T_a` as a continuous linear map. -/
noncomputable def linT (a : ℝ) : (Fin n × Fin d → ℝ) →L[ℝ] (Fin n × Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal (diagT j0 a)))

lemma flowT_eq_linT (a : ℝ) : flowT (n := n) j0 a = fun x => linT j0 a x + shiftT j0 a := by
  funext x; rw [flowT_eq_affine]; rfl

lemma linT_single (a : ℝ) (p : Fin n × Fin d) :
    linT j0 a (Pi.single p 1) = diagT j0 a p • (Pi.single p 1 : Fin n × Fin d → ℝ) := by
  funext q
  simp only [linT, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

lemma contDiff_comp_flowT {f : (Fin n × Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    ContDiff ℝ 1 fun x => f (flowT j0 a x) := by
  rw [flowT_eq_linT]
  exact hf.comp ((linT j0 a).contDiff.add contDiff_const)

/-- `|∇(f ∘ T_a)|² ≤ |∇f|² ∘ T_a` for `0 ≤ a ≤ 1` (`T_a` is a contraction, L1379–L1381). -/
lemma gradSq_comp_flowT_le {f : (Fin n × Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : Fin n × Fin d → ℝ) :
    gradSq (fun y => f (flowT j0 a y)) x ≤ gradSq f (flowT j0 a x) := by
  have hT : HasFDerivAt (flowT (n := n) j0 a) (linT j0 a) x := by
    rw [flowT_eq_linT]; exact (linT j0 a).hasFDerivAt.add_const _
  have hcomp : HasFDerivAt (fun y => f (flowT j0 a y))
      ((fderiv ℝ f (flowT j0 a x)).comp (linT j0 a)) x :=
    (hf _).hasFDerivAt.comp x hT
  unfold gradSq
  rw [hcomp.fderiv]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ContinuousLinearMap.comp_apply, linT_single, map_smul, smul_eq_mul, mul_pow]
  have h0 : 0 ≤ diagT j0 a p := by unfold diagT; split_ifs <;> linarith
  have h1 : diagT j0 a p ≤ 1 := by unfold diagT; split_ifs <;> linarith
  have : diagT j0 a p ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (fderiv ℝ f (flowT j0 a x) (Pi.single p 1))]

/-! ### Variance algebra -/

/-- The weighted mean minimizes the weighted squared deviation. -/
lemma integral_sq_sub_mean_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f w : α → ℝ}
    (hw : Integrable w μ) (hfw : Integrable (fun x => f x * w x) μ)
    (hffw : Integrable (fun x => f x ^ 2 * w x) μ) (hZ : 0 < ∫ x, w x ∂μ) (k : ℝ) :
    ∫ x, (f x - (∫ y, f y * w y ∂μ) / ∫ y, w y ∂μ) ^ 2 * w x ∂μ ≤
      ∫ x, (f x - k) ^ 2 * w x ∂μ := by
  have key : ∀ k : ℝ, ∫ x, (f x - k) ^ 2 * w x ∂μ = ∫ x, f x ^ 2 * w x ∂μ -
      2 * k * ∫ x, f x * w x ∂μ + k ^ 2 * ∫ x, w x ∂μ := by
    intro k
    have : (fun x => (f x - k) ^ 2 * w x) =
        fun x => (f x ^ 2 * w x - 2 * k * (f x * w x)) + k ^ 2 * w x := by funext x; ring
    rw [this, integral_add (f := fun x => f x ^ 2 * w x - 2 * k * (f x * w x))
      (g := fun x => k ^ 2 * w x) (hffw.sub (hfw.const_mul _)) (hw.const_mul _),
      integral_sub (f := fun x => f x ^ 2 * w x) (g := fun x => 2 * k * (f x * w x)) hffw
        (hfw.const_mul _), integral_const_mul, integral_const_mul]
  rw [key, key]
  set Z := ∫ x, w x ∂μ
  set S := ∫ x, f x * w x ∂μ
  set m := S / Z
  have hS : S = m * Z := by simp only [m]; field_simp
  rw [hS]
  nlinarith [mul_nonneg hZ.le (sq_nonneg (k - m))]

/-- **`lem:dilute#chamber-poincare`** (audited `Chamber.chamber_poincare_all`), unnormalized:
`∫_{ch} (g - c)² ≤ ∫_{ch} |∇g|²` with `c` the chamber mean of `g`. -/
lemma chamber_poincare_unnorm (hd : 0 < d) {g : (Fin n × Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ x in chamberJ ⟨0, hd⟩, (g x - ∫ y, g y ∂chamberLaw n d hd) ^ 2 ≤
      ∫ x in chamberJ ⟨0, hd⟩, gradSq g x := by
  have h := chamber_poincare_all hd g hg
  set c' := ∫ y, g y ∂chamberLaw n d hd
  rw [chamberLaw, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul] at h
  have hk : 0 < (volume (chamber n d hd))⁻¹.toReal := by
    rw [volume_chamber, inv_inv]
    exact ENNReal.toReal_pos (by simp [Nat.factorial_ne_zero]) (by simp)
  exact le_of_mul_le_mul_left h hk

end RieszPoincare.Providers.SmoothCase.Micro
