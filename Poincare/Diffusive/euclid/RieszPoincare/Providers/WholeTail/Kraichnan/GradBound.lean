import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigSecond

/-!
# `prop:whole-tail#normalization-derivative`: `∑_w (D_w F)² ≤ (n+1) c_M (2|∇f|² + (a²/2) f²)`

For `F = f W^{-1/2}`, `W = ∑_i e^{aR(x_i)}` and the envelope fields with `h = e^{aR/2}`
(source L2121–L2151).  Pointwise per field, with `v_i = w(x_i)`:

  `(D_wF)² ≤ 2W^{-1}|∇f|²∑_i|v_i|² + (a²/2) f² W^{-2} ∑_i φ_i|v_i|²`

(Cauchy–Schwarz across particles, `|D_vW| ≤ a∑_iφ_i|v_i|`, and `(∑φ_i|v_i|)² ≤ W∑φ_i|v_i|²`);
summing over the fields with `∑_w|w(x)|² = (n+1)c_Mφ(x)` and `∑φ_i² ≤ W²` gives the bound.
Proof-route deviation (recorded): the source bounds `∑_w|D_w log W|²` via `A = c_Mφ I` in the
form `a²W^{-1}∑p_i tr A`; here the same Cauchy–Schwarz is applied field by field.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The softmax normalization `W(X) = ∑_i e^{aR(x_i)}`. -/
noncomputable def normW (n N : ℕ) (a : ℝ) (X : ParticleConfig (n + 1) N) : ℝ :=
  softmaxNorm a (radii X)

/-- The test `F = f W^{-1/2}`. -/
noncomputable def testF (n N : ℕ) (a : ℝ) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) : ℝ :=
  f X / Real.sqrt (normW n N a X)

lemma normW_eq (a : ℝ) (X : ParticleConfig (n + 1) N) :
    normW n N a X = ∑ i, envH n a (ParticlePosition X i) ^ 2 := by
  simp [normW, softmaxNorm, radii, envH_sq]

lemma normW_pos (hN : 0 < N) (a : ℝ) (X : ParticleConfig (n + 1) N) : 0 < normW n N a X :=
  softmaxNorm_pos hN a _

lemma contDiff_normW (a : ℝ) : ContDiff ℝ 2 (normW n N a) := by
  have : normW n N a = fun X => ∑ i, envH n a (ParticlePosition X i) ^ 2 :=
    funext (normW_eq a)
  rw [this]
  exact ContDiff.sum fun i _ =>
    (((contDiff_envH a).of_le (by norm_cast)).pow 2).comp (posCLM (n + 1) N i).contDiff

lemma contDiff_testF (hN : 0 < N) (a : ℝ) {f : ParticleConfig (n + 1) N → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (testF n N a f) := by
  unfold testF
  exact hf.div (((contDiff_normW a).of_le one_le_two).sqrt fun X => (normW_pos hN a X).ne')
    fun X => (Real.sqrt_pos.mpr (normW_pos hN a X)).ne'

lemma hasCompactSupport_testF (a : ℝ) {f : ParticleConfig (n + 1) N → ℝ}
    (hfc : HasCompactSupport f) : HasCompactSupport (testF n N a f) := by
  have : testF n N a f = f * fun X => (Real.sqrt (normW n N a X))⁻¹ := by
    funext X; simp [testF, div_eq_mul_inv]
  rw [this]; exact hfc.mul_right

lemma testF_sq (hN : 0 < N) (a : ℝ) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) : testF n N a f X ^ 2 = f X ^ 2 / normW n N a X := by
  unfold testF; rw [div_pow, Real.sq_sqrt (normW_pos hN a X).le]

/-- `D_vW = ∑_i 2h(x_i)∇h(x_i)·v_i`. -/
lemma fderiv_normW_apply (a : ℝ) (X v : ParticleConfig (n + 1) N) :
    fderiv ℝ (normW n N a) X v = ∑ i, 2 * envH n a (ParticlePosition X i) *
      fderiv ℝ (envH n a) (ParticlePosition X i) (ParticlePosition v i) := by
  have : normW n N a = fun X => ∑ i, envH n a (ParticlePosition X i) ^ 2 :=
    funext (normW_eq a)
  rw [this]
  have hd : Differentiable ℝ (fun x : E n => envH n a x ^ 2) :=
    (((contDiff_envH a).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ _)).differentiable
      one_ne_zero).pow 2
  have := dD_sum_comp hd (fun _ => (0 : E n)) X
  have hs : HasFDerivAt (fun X : ParticleConfig (n + 1) N =>
      ∑ i, envH n a (ParticlePosition X i) ^ 2)
      (∑ i, (fderiv ℝ (fun x : E n => envH n a x ^ 2) (ParticlePosition X i)).comp
        (posCLM (n + 1) N i)) X :=
    HasFDerivAt.fun_sum fun i _ => (hd _).hasFDerivAt.comp X (posCLM (n + 1) N i).hasFDerivAt
  rw [hs.fderiv, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : DifferentiableAt ℝ (envH n a) (ParticlePosition X i) :=
    ((contDiff_envH a).differentiable (by simp)) _
  rw [ContinuousLinearMap.comp_apply, posCLM_apply, (hh.hasFDerivAt.pow 2).fderiv]
  simp

/-- `|D_vW| ≤ a ∑_i φ_i |v_i|` for `a ≥ 0`. -/
lemma abs_fderiv_normW_le {a : ℝ} (ha : 0 ≤ a) (X v : ParticleConfig (n + 1) N) :
    |fderiv ℝ (normW n N a) X v| ≤
      a * ∑ i, envH n a (ParticlePosition X i) ^ 2 * ‖ParticlePosition v i‖ := by
  rw [fderiv_normW_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := abs_envH_mul_fderiv_le (n := n) ha (ParticlePosition X i) (ParticlePosition v i)
  rw [envH_sq]
  calc |2 * envH n a (ParticlePosition X i) * fderiv ℝ (envH n a) (ParticlePosition X i)
        (ParticlePosition v i)|
      = 2 * |envH n a (ParticlePosition X i) * fderiv ℝ (envH n a) (ParticlePosition X i)
          (ParticlePosition v i)| := by rw [mul_assoc, abs_mul, abs_two]
    _ ≤ 2 * (a / 2 * Real.exp (a * bracket (ParticlePosition X i)) * ‖ParticlePosition v i‖) := by
        gcongr
    _ = _ := by ring

/-- `D_v F = W^{-1/2} D_v f − f W^{-3/2} D_vW / 2`. -/
lemma fderiv_testF_apply (hN : 0 < N) (a : ℝ) {f : ParticleConfig (n + 1) N → ℝ}
    (hf : Differentiable ℝ f) (X v : ParticleConfig (n + 1) N) :
    fderiv ℝ (testF n N a f) X v =
      fderiv ℝ f X v / Real.sqrt (normW n N a X) -
        f X * fderiv ℝ (normW n N a) X v /
          (2 * normW n N a X * Real.sqrt (normW n N a X)) := by
  have hW := normW_pos hN a X
  have hsq := Real.sqrt_pos.mpr hW
  have hWd : HasFDerivAt (normW n N a) (fderiv ℝ (normW n N a) X) X :=
    (((contDiff_normW a).differentiable (by norm_num)) X).hasFDerivAt
  have hS := hWd.sqrt hW.ne'
  have hInv := (hasDerivAt_inv hsq.ne').comp_hasFDerivAt X hS
  have hH : HasFDerivAt (fun X => f X * (Real.sqrt (normW n N a X))⁻¹) _ X :=
    (hf X).hasFDerivAt.mul hInv
  have hT : testF n N a f = fun X => f X * (Real.sqrt (normW n N a X))⁻¹ := by
    funext X; simp [testF, div_eq_mul_inv]
  rw [hT, hH.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Function.comp_apply]
  have : Real.sqrt (normW n N a X) ^ 2 = normW n N a X := Real.sq_sqrt hW.le
  rw [this]
  field_simp
  ring

lemma norm_sq_config' (X : ParticleConfig (n + 1) N) :
    ‖X‖ ^ 2 = ∑ i, ‖ParticlePosition X i‖ ^ 2 := norm_sq_config X

/-- **Per field**: `(D_vF)² ≤ 2W^{-1}|∇f|²∑|v_i|² + (a²/2) f² W^{-2}∑φ_i|v_i|²`. -/
lemma sq_fderiv_testF_le (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a) {f : ParticleConfig (n + 1) N → ℝ}
    (hf : Differentiable ℝ f) (X v : ParticleConfig (n + 1) N) :
    fderiv ℝ (testF n N a f) X v ^ 2 ≤
      2 / normW n N a X * ‖gradient f X‖ ^ 2 * ∑ i, ‖ParticlePosition v i‖ ^ 2 +
        a ^ 2 / 2 * f X ^ 2 / normW n N a X ^ 2 *
          ∑ i, envH n a (ParticlePosition X i) ^ 2 * ‖ParticlePosition v i‖ ^ 2 := by
  set W := normW n N a X
  have hW : 0 < W := normW_pos hN a X
  have hsq := Real.sqrt_pos.mpr hW
  have hsq2 : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW.le
  set φ := fun i => envH n a (ParticlePosition X i) ^ 2
  have hφ0 : ∀ i, 0 ≤ φ i := fun i => sq_nonneg _
  have hWφ : W = ∑ i, φ i := normW_eq a X
  set p := ∑ i, φ i * ‖ParticlePosition v i‖
  set q := ∑ i, φ i * ‖ParticlePosition v i‖ ^ 2
  -- Cauchy–Schwarz with weights
  have hCS : p ^ 2 ≤ W * q := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (φ i))
      (fun i => Real.sqrt (φ i) * ‖ParticlePosition v i‖)
    have e1 : ∀ i, Real.sqrt (φ i) * (Real.sqrt (φ i) * ‖ParticlePosition v i‖) =
        φ i * ‖ParticlePosition v i‖ := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (hφ0 i)]
    have e2 : ∀ i, Real.sqrt (φ i) ^ 2 = φ i := fun i => Real.sq_sqrt (hφ0 i)
    have e3 : ∀ i, (Real.sqrt (φ i) * ‖ParticlePosition v i‖) ^ 2 =
        φ i * ‖ParticlePosition v i‖ ^ 2 := fun i => by rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    rw [hWφ]; exact this
  have hDW := abs_fderiv_normW_le (n := n) (N := N) ha X v
  have hDW2 : fderiv ℝ (normW n N a) X v ^ 2 ≤ a ^ 2 * (W * q) := by
    have h0 : 0 ≤ p := Finset.sum_nonneg fun i _ => mul_nonneg (hφ0 i) (norm_nonneg _)
    calc fderiv ℝ (normW n N a) X v ^ 2 = |fderiv ℝ (normW n N a) X v| ^ 2 := (sq_abs _).symm
      _ ≤ (a * p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDW 2
      _ = a ^ 2 * p ^ 2 := by ring
      _ ≤ a ^ 2 * (W * q) := mul_le_mul_of_nonneg_left hCS (sq_nonneg a)
  have hDf : fderiv ℝ f X v ^ 2 ≤ ‖gradient f X‖ ^ 2 * ∑ i, ‖ParticlePosition v i‖ ^ 2 := by
    rw [← inner_gradient_eq_fderiv, ← norm_sq_config', ← mul_pow]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rw [fderiv_testF_apply hN a hf X v]
  set A := fderiv ℝ f X v / Real.sqrt W
  set B := f X * fderiv ℝ (normW n N a) X v / (2 * W * Real.sqrt W)
  have hAB : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A + B)]
  have hA : A ^ 2 = fderiv ℝ f X v ^ 2 / W := by simp only [A]; rw [div_pow, hsq2]
  have hB : B ^ 2 = f X ^ 2 * fderiv ℝ (normW n N a) X v ^ 2 / (4 * W ^ 3) := by
    simp only [B]; rw [div_pow, mul_pow, mul_pow, mul_pow, hsq2]; ring
  refine hAB.trans ?_
  rw [hA, hB]
  have t1 : 2 * (fderiv ℝ f X v ^ 2 / W) ≤
      2 / W * ‖gradient f X‖ ^ 2 * ∑ i, ‖ParticlePosition v i‖ ^ 2 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDf two_pos.le) hW.le
  have t2 : 2 * (f X ^ 2 * fderiv ℝ (normW n N a) X v ^ 2 / (4 * W ^ 3)) ≤
      a ^ 2 / 2 * f X ^ 2 / W ^ 2 * q := by
    have hW3 : 0 < 4 * W ^ 3 := by positivity
    calc 2 * (f X ^ 2 * fderiv ℝ (normW n N a) X v ^ 2 / (4 * W ^ 3))
        ≤ 2 * (f X ^ 2 * (a ^ 2 * (W * q)) / (4 * W ^ 3)) := by gcongr
      _ = a ^ 2 / 2 * f X ^ 2 / W ^ 2 * q := by field_simp; ring
  linarith

/-- `∑_w |w(x)|² = (n+1) c_M h(x)²`, with integrability. -/
lemma wSum_norm_sq_field {ξ : ℝ} (hξ0 : 0 < ξ) (M : ℝ) (h : (E n) → ℝ) (x : E n) :
    WInt n M (fun k m c => ‖envField n ξ h k m c x‖ ^ 2) ∧
    wSum n M (fun k m c => ‖envField n ξ h k m c x‖ ^ 2) = (n + 1) * cM n ξ M * h x ^ 2 := by
  have e : ∀ k m c, ‖envField n ξ h k m c x‖ ^ 2 = ∑ b, ⟪envField n ξ h k m c x,
      (EuclideanSpace.single b (1 : ℝ) : E n)⟫ * ⟪envField n ξ h k m c x,
      EuclideanSpace.single b 1⟫ := fun k m c => by
    rw [← sum_sq_inner_single]; simp only [sq]
  have hI : ∀ b : Fin (n + 1), WInt n M (fun k m c => ⟪envField n ξ h k m c x,
      (EuclideanSpace.single b (1 : ℝ) : E n)⟫ * ⟪envField n ξ h k m c x,
      EuclideanSpace.single b 1⟫) := fun b => integrable_covTerm hξ0.le M h x _ _
  refine ⟨(WInt.finsetSum _ fun b _ => hI b).congr fun k m c => (e k m c).symm, ?_⟩
  rw [wSum_congr e, wSum_finsetSum _ fun b _ => hI b]
  simp_rw [fieldCovarianceA hξ0.le M h x, inner_single_single, if_true]
  simp; ring

/-- **`∑_w (D_wF)² ≤ (n+1) c_M (2|∇f|² + (a²/2) f²)`** (via `integral_mono_of_nonneg`, no
integrability of the left integrand is needed). -/
theorem wSum_sq_dD_testF_le (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a) {ξ : ℝ} (hξ0 : 0 < ξ) (M : ℝ)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : Differentiable ℝ f) (X : ParticleConfig (n + 1) N) :
    wSum n M (fun k m c => dD (testF n N a f) (commonField (envField n ξ (envH n a) k m c)) X ^ 2)
      ≤ (n + 1) * cM n ξ M * (2 * ‖gradient f X‖ ^ 2 + a ^ 2 / 2 * f X ^ 2) := by
  set W := normW n N a X
  have hW : 0 < W := normW_pos hN a X
  set G : (E n) → Fin (n + 1) → Bool → ℝ := fun k m c =>
    ∑ i, (2 / W * ‖gradient f X‖ ^ 2 + a ^ 2 / 2 * f X ^ 2 / W ^ 2 *
      envH n a (ParticlePosition X i) ^ 2) *
        ‖envField n ξ (envH n a) k m c (ParticlePosition X i)‖ ^ 2
  have hG : WInt n M G := WInt.finsetSum _ fun i _ =>
    (wSum_norm_sq_field hξ0 M (envH n a) (ParticlePosition X i)).1.const_mul _
  have hle : ∀ k m c, dD (testF n N a f) (commonField (envField n ξ (envH n a) k m c)) X ^ 2 ≤
      G k m c := by
    intro k m c
    refine (sq_fderiv_testF_le hN ha hf X _).trans (le_of_eq ?_)
    simp only [particlePosition_commonField, G]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmono : wSum n M (fun k m c => dD (testF n N a f)
      (commonField (envField n ξ (envH n a) k m c)) X ^ 2) ≤ wSum n M G := by
    unfold wSum
    refine integral_mono_of_nonneg (Eventually.of_forall fun k => ?_) hG
      (Eventually.of_forall fun k => ?_)
    · refine mul_nonneg ?_ (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun c _ => sq_nonneg _)
      unfold annInd; exact indicator_nonneg (fun _ _ => zero_le_one) _
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
        Finset.sum_le_sum fun c _ => hle k m c) ?_
      unfold annInd; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hval : wSum n M G = (n + 1) * cM n ξ M * (2 / W * ‖gradient f X‖ ^ 2 *
      ∑ i, envH n a (ParticlePosition X i) ^ 2 +
      a ^ 2 / 2 * f X ^ 2 / W ^ 2 *
        ∑ i, envH n a (ParticlePosition X i) ^ 2 * envH n a (ParticlePosition X i) ^ 2) := by
    rw [wSum_finsetSum _ fun i _ =>
      (wSum_norm_sq_field hξ0 M (envH n a) (ParticlePosition X i)).1.const_mul _]
    simp_rw [← wSum_const_mul, (wSum_norm_sq_field hξ0 M (envH n a) _).2]
    rw [mul_add]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcM := cM_nonneg (n := n) ξ M
  have hsum : ∑ i, envH n a (ParticlePosition X i) ^ 2 * envH n a (ParticlePosition X i) ^ 2 ≤
      W ^ 2 := by
    rw [show W = ∑ i, envH n a (ParticlePosition X i) ^ 2 from normW_eq a X, sq,
      Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j => envH n a (ParticlePosition X i) ^ 2 *
      envH n a (ParticlePosition X j) ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h2 : a ^ 2 / 2 * f X ^ 2 / W ^ 2 *
      ∑ i, envH n a (ParticlePosition X i) ^ 2 * envH n a (ParticlePosition X i) ^ 2 ≤
      a ^ 2 / 2 * f X ^ 2 := by
    calc a ^ 2 / 2 * f X ^ 2 / W ^ 2 *
          ∑ i, envH n a (ParticlePosition X i) ^ 2 * envH n a (ParticlePosition X i) ^ 2
        ≤ a ^ 2 / 2 * f X ^ 2 / W ^ 2 * W ^ 2 := by gcongr
      _ = a ^ 2 / 2 * f X ^ 2 := by field_simp
  have h1 : 2 / W * ‖gradient f X‖ ^ 2 * ∑ i, envH n a (ParticlePosition X i) ^ 2 =
      2 * ‖gradient f X‖ ^ 2 := by rw [← normW_eq a X]; field_simp; ring
  refine hmono.trans (hval.le.trans ?_)
  rw [h1]
  gcongr

end RieszPoincare.WholeTail.Kraichnan
