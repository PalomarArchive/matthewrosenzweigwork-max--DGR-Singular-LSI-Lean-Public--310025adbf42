import RieszPoincare.Providers.WholeTail.Kraichnan.FieldCovariance
import RieszPoincare.Providers.EuclidIBP.IBP
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# `prop:whole-tail#field-covariance-identities`: the acceleration and divergence parts

For the fields `w = w_{k,m,c}` of `eq:whole-tail-fields` (source L2059–L2066), with `φ = h²`:

* `div w(x) = |k|^{-(d+ξ)/2} trig_c(k·x) ∇h(x)·P_k e_m` (the phase term drops: `k ⊥ P_k e_m`);
* `h(x) · ∑_w (w·∇)w(x)·v = c_M h(x)² ∇h(x)·v`, i.e. `B_w = c_M h ∇h` where `h ≠ 0`;
* `h(x) · ∑_w w(x)·∇ div w(x) = c_M h(x)² Δh(x)`, i.e. `∑_w w·∇div w = c_M h Δh` where `h ≠ 0`.

Both reduce, pointwise in `k`, to bilinear expressions `∑_{ij} B_{ij}(w·e_i)(w·e_j)`, summed by
`fieldCovarianceA` (`∑_w (w·u)(w·v) = c_M h² u·v`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Derivative of `trig c`. -/
noncomputable def trigD : Bool → ℝ → ℝ
  | true => fun t => -Real.sin t
  | false => Real.cos

lemma hasDerivAt_trig (c : Bool) (t : ℝ) : HasDerivAt (trig c) (trigD c t) t := by
  cases c
  · exact Real.hasDerivAt_sin t
  · exact Real.hasDerivAt_cos t

lemma inner_k_transv (k : E n) (m : Fin (n + 1)) : ⟪k, transv k m⟫ = 0 := by
  rw [real_inner_comm, inner_transv, real_inner_self_eq_norm_sq]
  rcases eq_or_ne k 0 with h | h
  · subst h; simp
  · have : ‖k‖ ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-- Amplitude `|k|^{-(d+ξ)/2}`. -/
noncomputable def amp (n : ℕ) (ξ : ℝ) (k : E n) : ℝ := ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2)

lemma envField_eq (ξ : ℝ) (h : (E n) → ℝ) (k : E n) (m : Fin (n + 1)) (c : Bool) (x : E n) :
    envField n ξ h k m c x = (amp n ξ k * h x * trig c ⟪k, x⟫) • transv k m := rfl

lemma hasFDerivAt_envField {ξ : ℝ} {h : (E n) → ℝ} {x : E n} (hh : DifferentiableAt ℝ h x)
    (k : E n) (m : Fin (n + 1)) (c : Bool) :
    HasFDerivAt (envField n ξ h k m c)
      ((amp n ξ k • (trig c ⟪k, x⟫ • fderiv ℝ h x +
        h x • (trigD c ⟪k, x⟫ • innerSL ℝ k))).smulRight (transv k m)) x := by
  have hin : HasFDerivAt (fun y : E n => ⟪k, y⟫) (innerSL ℝ k) x := (innerSL ℝ k).hasFDerivAt
  have ht := (hasDerivAt_trig c ⟪k, x⟫).comp_hasFDerivAt x hin
  have hg := ((hh.hasFDerivAt.const_mul (amp n ξ k)).mul ht).smul_const (transv k m)
  refine hg.congr_fderiv ?_
  congr 1
  ext u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, Function.comp_apply]
  ring

lemma fderiv_envField {ξ : ℝ} {h : (E n) → ℝ} {x : E n} (hh : DifferentiableAt ℝ h x)
    (k : E n) (m : Fin (n + 1)) (c : Bool) (u : E n) :
    fderiv ℝ (envField n ξ h k m c) x u = (amp n ξ k * (fderiv ℝ h x u * trig c ⟪k, x⟫ +
      h x * (trigD c ⟪k, x⟫ * ⟪k, u⟫))) • transv k m := by
  rw [(hasFDerivAt_envField hh k m c).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
  congr 1; ring

/-- One-particle divergence `div w(x) = ∑_j ∂_j w_j(x)`. -/
noncomputable def odiv (w : (E n) → E n) (x : E n) : ℝ :=
  ∑ j, (fderiv ℝ w x (EuclideanSpace.single j 1)) j

lemma inner_single_right' (u : E n) (j : Fin (n + 1)) :
    ⟪u, EuclideanSpace.single j (1 : ℝ)⟫ = u j := by
  simp [EuclideanSpace.inner_single_right]

/-- `div w = |k|^{-(d+ξ)/2} trig_c(k·x) ∇h·P_k e_m`. -/
lemma odiv_envField {ξ : ℝ} {h : (E n) → ℝ} (hh : Differentiable ℝ h) (k : E n)
    (m : Fin (n + 1)) (c : Bool) :
    odiv (envField n ξ h k m c) = fun x =>
      amp n ξ k * trig c ⟪k, x⟫ * fderiv ℝ h x (transv k m) := by
  funext x
  unfold odiv
  simp_rw [fderiv_envField (hh x), PiLp.smul_apply, smul_eq_mul]
  have h0 : ∑ j, k j * (transv k m) j = 0 := by rw [← inner_eq_sum]; exact inner_k_transv k m
  have hk : ∀ j, ⟪k, EuclideanSpace.single j (1 : ℝ)⟫ = k j := fun j => inner_single_right' k j
  simp_rw [hk]
  rw [clm_apply_eq_sum (fderiv ℝ h x) (transv k m)]
  calc ∑ j, amp n ξ k * (fderiv ℝ h x (EuclideanSpace.single j 1) * trig c ⟪k, x⟫ +
        h x * (trigD c ⟪k, x⟫ * k j)) * (transv k m) j
      = amp n ξ k * trig c ⟪k, x⟫ * ∑ j, (transv k m) j * fderiv ℝ h x (EuclideanSpace.single j 1)
        + amp n ξ k * h x * trigD c ⟪k, x⟫ * ∑ j, k j * (transv k m) j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h0]; ring

lemma hasFDerivAt_odiv_envField {ξ : ℝ} {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h) (k : E n)
    (m : Fin (n + 1)) (c : Bool) (x : E n) :
    HasFDerivAt (odiv (envField n ξ h k m c))
      ((amp n ξ k * fderiv ℝ h x (transv k m) * trigD c ⟪k, x⟫) • innerSL ℝ k +
        (amp n ξ k * trig c ⟪k, x⟫) • (fderiv ℝ (fderiv ℝ h) x).flip (transv k m)) x := by
  rw [odiv_envField (hh.differentiable two_ne_zero)]
  have hin : HasFDerivAt (fun y : E n => ⟪k, y⟫) (innerSL ℝ k) x := (innerSL ℝ k).hasFDerivAt
  have ht := (hasDerivAt_trig c ⟪k, x⟫).comp_hasFDerivAt x hin
  have hD : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) x :=
    ((hh.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hDt := hD.clm_apply (hasFDerivAt_const (transv k m) x)
  have hg := (ht.const_mul (amp n ξ k)).mul hDt
  refine hg.congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero,
    zero_add, Function.comp_apply]
  ring

/-- Bilinear expansion `B u v = ∑_{ij} u_i v_j B e_i e_j`. -/
lemma bilin_expand (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (u v : E n) :
    B u v = ∑ i, ∑ j, B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * (u i * v j) := by
  rw [clm_apply_eq_sum (B u) v]
  have : ∀ j, B u (EuclideanSpace.single j 1) =
      ∑ i, u i * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro j
    have := clm_apply_eq_sum (B.flip (EuclideanSpace.single j 1)) u
    simpa only [ContinuousLinearMap.flip_apply] using this
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma inner_envField_single (ξ : ℝ) (h : (E n) → ℝ) (k : E n) (m : Fin (n + 1)) (c : Bool)
    (x : E n) (i : Fin (n + 1)) :
    ⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ =
      (amp n ξ k * h x * trig c ⟪k, x⟫) * (transv k m) i := by
  rw [envField_eq, inner_single_right']; rfl

/-- Pointwise: `h · (w·∇ div w) = ∑_{ij} ∂_i∂_j h (w·e_i)(w·e_j)`. -/
lemma h_mul_fderiv_odiv {ξ : ℝ} {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h) (k : E n)
    (m : Fin (n + 1)) (c : Bool) (x : E n) :
    h x * fderiv ℝ (odiv (envField n ξ h k m c)) x (envField n ξ h k m c x) =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
          ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫) := by
  rw [(hasFDerivAt_odiv_envField hh k m c x).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, ContinuousLinearMap.flip_apply, inner_envField_single]
  rw [envField_eq, inner_smul_right, inner_k_transv, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, bilin_expand (fderiv ℝ (fderiv ℝ h) x) (transv k m) (transv k m)]
  rw [mul_zero, mul_zero, zero_add]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Pointwise: `h · ((w·∇)w)·v = ∑_{ij} ∂_i h v_j (w·e_i)(w·e_j)`. -/
lemma h_mul_accel {ξ : ℝ} {h : (E n) → ℝ} {x : E n} (hh : DifferentiableAt ℝ h x) (k : E n)
    (m : Fin (n + 1)) (c : Bool) (v : E n) :
    h x * ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), v⟫ =
      ∑ i, ∑ j, (fderiv ℝ h x (EuclideanSpace.single i 1) * v j) *
        (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
          ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫) := by
  simp only [inner_envField_single]
  rw [fderiv_envField hh, envField_eq, map_smul, smul_eq_mul, inner_smul_right, inner_k_transv,
    inner_smul_left, conj_trivial, clm_apply_eq_sum (fderiv ℝ h x) (transv k m),
    inner_eq_sum (transv k m) v]
  set g := amp n ξ k * h x * trig c ⟪k, x⟫
  calc h x * (amp n ξ k * ((g * ∑ i, (transv k m) i * fderiv ℝ h x (EuclideanSpace.single i 1)) *
        trig c ⟪k, x⟫ + h x * (trigD c ⟪k, x⟫ * (g * 0))) *
        ∑ j, (transv k m) j * v j)
      = g * g * ((∑ i, (transv k m) i * fderiv ℝ h x (EuclideanSpace.single i 1)) *
        ∑ j, (transv k m) j * v j) := by ring
    _ = _ := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

lemma wSum_const_mul (M C : ℝ) (F : (E n) → Fin (n + 1) → Bool → ℝ) :
    C * wSum n M F = wSum n M fun k m c => C * F k m c := by
  unfold wSum
  rw [← integral_const_mul]
  congr 1; funext k
  simp only [← Finset.mul_sum]; ring

lemma integrable_covTerm {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) (h : (E n) → ℝ) (x u v : E n) :
    Integrable fun k : E n => annInd M ‖k‖ *
      ∑ m, ∑ c, ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫ := by
  simp_rw [covA_pointwise]
  have hI := integrable_annW (n := n) hξ M
  exact ((hI.const_mul _).sub (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_radMom hI i j).const_mul _)).const_mul _

/-- `∑_w ∑_{ij} B_{ij}(w·e_i)(w·e_j) = c_M h² ∑_i B_{ii}`. -/
theorem wSum_bilin {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) (h : (E n) → ℝ) (x : E n)
    (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    wSum n M (fun k m c => ∑ i, ∑ j, B i j * (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
      ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫)) = cM n ξ M * h x ^ 2 * ∑ i, B i i := by
  set Q : Fin (n + 1) → Fin (n + 1) → (E n) → ℝ := fun i j k => annInd M ‖k‖ *
    ∑ m, ∑ c, ⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
      ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫
  have hQ : ∀ i j, Integrable (Q i j) := fun i j => integrable_covTerm hξ M h x _ _
  have hQv : ∀ i j, ∫ k, Q i j k = cM n ξ M * h x ^ 2 *
      ⟪(EuclideanSpace.single i 1 : E n), EuclideanSpace.single j 1⟫ :=
    fun i j => fieldCovarianceA hξ M h x _ _
  unfold wSum
  have hpt : ∀ k : E n, annInd M ‖k‖ * ∑ m, ∑ c, ∑ i, ∑ j, B i j *
      (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
        ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫) = ∑ i, ∑ j, B i j * Q i j k := by
    intro k
    have s1 : ∀ f : Fin (n + 1) → Bool → Fin (n + 1) → Fin (n + 1) → ℝ,
        ∑ m, ∑ c, ∑ i, ∑ j, f m c i j = ∑ i, ∑ j, ∑ m, ∑ c, f m c i j := by
      intro f
      calc ∑ m, ∑ c, ∑ i, ∑ j, f m c i j = ∑ m, ∑ i, ∑ c, ∑ j, f m c i j :=
            Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = ∑ m, ∑ i, ∑ j, ∑ c, f m c i j :=
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i, ∑ m, ∑ j, ∑ c, f m c i j := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ m, ∑ c, f m c i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    simp only [Q, Finset.mul_sum]
    rw [s1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hQ i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hQ _ j).const_mul _, integral_const_mul, hQv]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.inner_single_left]; ring
  · intro j _ hj
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, Ne.symm hj]
  · intro h'; exact absurd (Finset.mem_univ i) h'

/-- **Divergence part of `prop:whole-tail#field-covariance-identities`**:
`h(x) ∑_w w(x)·∇ div w(x) = c_M h(x)² Δh(x)`. -/
theorem wSum_field_div {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h)
    (x : E n) :
    h x * wSum n M (fun k m c => fderiv ℝ (odiv (envField n ξ h k m c)) x
        (envField n ξ h k m c x)) =
      cM n ξ M * h x ^ 2 * ∑ i, fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  rw [wSum_const_mul]
  simp_rw [h_mul_fderiv_odiv hh]
  exact wSum_bilin hξ M h x _

/-- **Acceleration part of `prop:whole-tail#field-covariance-identities`**:
`h(x) ∑_w ((w·∇)w)(x)·v = c_M h(x)² ∇h(x)·v`. -/
theorem wSum_field_accel {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} {x : E n}
    (hh : DifferentiableAt ℝ h x) (v : E n) :
    h x * wSum n M (fun k m c => ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), v⟫) =
      cM n ξ M * h x ^ 2 * fderiv ℝ h x v := by
  rw [wSum_const_mul]
  simp_rw [h_mul_accel hh]
  rw [wSum_bilin hξ M h x, clm_apply_eq_sum (fderiv ℝ h x) v]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `B_w = c_M h ∇h` where `h ≠ 0`. -/
theorem wSum_field_accel' {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} {x : E n}
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (v : E n) :
    wSum n M (fun k m c => ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), v⟫) =
      cM n ξ M * h x * fderiv ℝ h x v := by
  have := wSum_field_accel hξ M hh v
  apply mul_left_cancel₀ hx
  rw [this]; ring

/-- `∑_w w·∇div w = c_M h Δh` where `h ≠ 0`. -/
theorem wSum_field_div' {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h)
    {x : E n} (hx : h x ≠ 0) :
    wSum n M (fun k m c => fderiv ℝ (odiv (envField n ξ h k m c)) x (envField n ξ h k m c x)) =
      cM n ξ M * h x * ∑ i, fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  have := wSum_field_div hξ M hh x
  apply mul_left_cancel₀ hx
  rw [this]; ring

end RieszPoincare.WholeTail.Kraichnan
