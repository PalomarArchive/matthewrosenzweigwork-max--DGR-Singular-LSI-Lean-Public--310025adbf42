import RieszPoincare.Providers.EuclidMacroCore.Interfaces
import RieszPoincare.Providers.EuclidMacroCore.EuMoment
import RieszPoincare.Providers.WholeTail.PairGradient
import RieszPoincare.Providers.WholeTail.OutwardDriftIbp

/-!
# Basic objects for `LimitFirstOrderStmt`

* `pairForce s b v (x,y) = ⟪v x − v y, ∇g(x−y)⟫` (the symmetrized pair force of L2758);
  explicit formula off the diagonal, vanishing on the diagonal, symmetry and the bound
  `|pairForce| ≤ b s L_v |x−y|^{-s}`.
* `loF`, `hiF`: the semiconcavity difference quotients
  `(V(x+tv)−V(x))/t − Λt|v|²/2 ≤ v·∇V ≤ (V(x)−V(x−tv))/t + Λt|v|²/2` (route deviation
  replacing the marked limit `#marked-limit` and `#gradient-mark-identification`).
* integrals against `μ_N` and `μ_N ⊗ μ_N` as normalized finite sums.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### The pair force -/

/-- `q_v(x,y) = ⟪v(x) − v(y), ∇g(x − y)⟫`. -/
noncomputable def pairForce (s b : ℝ) (v : OneParticle d → OneParticle d)
    (p : OneParticle d × OneParticle d) : ℝ :=
  ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫

lemma hasGradientAt_rieszG (s b : ℝ) {z : OneParticle d} (hz : z ≠ 0) :
    HasGradientAt (rieszG s b) ((-(b * s) * ‖z‖ ^ (-s - 2)) • z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (RieszPilot.hasFDerivAt_norm_rpow (-s) hz).const_mul b
  have he : (fun y : OneParticle d => b * ‖y‖ ^ (-s)) = rieszG s b := rfl
  rw [he] at h
  refine h.congr_fderiv ?_
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  ring

lemma gradient_rieszG (s b : ℝ) {z : OneParticle d} (hz : z ≠ 0) :
    gradient (rieszG s b) z = (-(b * s) * ‖z‖ ^ (-s - 2)) • z :=
  (hasGradientAt_rieszG s b hz).gradient

lemma pairForce_of_ne (s b : ℝ) (v : OneParticle d → OneParticle d) {x y : OneParticle d}
    (hxy : x ≠ y) :
    pairForce s b v (x, y) = -(b * s) * ‖x - y‖ ^ (-s - 2) * ⟪v x - v y, x - y⟫ := by
  rw [pairForce, gradient_rieszG s b (sub_ne_zero.2 hxy), real_inner_smul_right]

@[simp] lemma pairForce_diag (s b : ℝ) (v : OneParticle d → OneParticle d) (x : OneParticle d) :
    pairForce s b v (x, x) = 0 := by
  simp [pairForce]

lemma pairForce_symm (s b : ℝ) (v : OneParticle d → OneParticle d) (x y : OneParticle d) :
    pairForce s b v (y, x) = pairForce s b v (x, y) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  rw [pairForce_of_ne s b v hxy, pairForce_of_ne s b v (Ne.symm hxy), norm_sub_rev y x]
  congr 1
  rw [show v y - v x = -(v x - v y) by abel, show y - x = -(x - y) by abel, inner_neg_neg]

/-- `|q_v(x,y)| ≤ b s L |x−y|^{-s}` when `v` is `L`-Lipschitz. -/
lemma abs_pairForce_le {s b L : ℝ} (hs : 0 < s) (hb : 0 ≤ b) {v : OneParticle d → OneParticle d}
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (x y : OneParticle d) :
    |pairForce s b v (x, y)| ≤ b * s * L * ‖x - y‖ ^ (-s) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [pairForce_diag, abs_zero, sub_self, norm_zero]
    rw [Real.zero_rpow (by linarith)]
    simp
  have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [pairForce_of_ne s b v hxy, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.rpow_nonneg hz.le _)]
  have h1 : |⟪v x - v y, x - y⟫| ≤ L * ‖x - y‖ * ‖x - y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv x y) hz.le)
  have h2 : ‖x - y‖ ^ (-s - 2) * (‖x - y‖ * ‖x - y‖) = ‖x - y‖ ^ (-s) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_add hz]; norm_num
  calc b * s * ‖x - y‖ ^ (-s - 2) * |⟪v x - v y, x - y⟫|
      ≤ b * s * ‖x - y‖ ^ (-s - 2) * (L * ‖x - y‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = b * s * L * (‖x - y‖ ^ (-s - 2) * (‖x - y‖ * ‖x - y‖)) := by ring
    _ = b * s * L * ‖x - y‖ ^ (-s) := by rw [h2]

lemma continuousAt_pairForce (s b : ℝ) {v : OneParticle d → OneParticle d} (hv : Continuous v)
    {p : OneParticle d × OneParticle d} (hp : p.1 ≠ p.2) : ContinuousAt (pairForce s b v) p := by
  have hev : pairForce s b v =ᶠ[𝓝 p] fun q =>
      -(b * s) * ‖q.1 - q.2‖ ^ (-s - 2) * ⟪v q.1 - v q.2, q.1 - q.2⟫ := by
    have : IsOpen {q : OneParticle d × OneParticle d | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    filter_upwards [this.mem_nhds hp] with q hq
    exact pairForce_of_ne s b v hq
  refine ContinuousAt.congr ?_ hev.symm
  have hn : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
  · exact (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousAt.rpow_const
      (Or.inl hn)
  · exact ((hv.comp continuous_fst).sub (hv.comp continuous_snd)).inner
      (continuous_fst.sub continuous_snd) |>.continuousAt

/-! ### Semiconcavity difference quotients -/

/-- Lower quotient `(V(x+tv)−V(x))/t − Λt|v|²/2`. -/
noncomputable def loF (Lam : ℝ) (V : OneParticle d → ℝ) (v : OneParticle d → OneParticle d)
    (t : ℝ) (x : OneParticle d) : ℝ :=
  (V (x + t • v x) - V x) / t - Lam * t * ‖v x‖ ^ 2 / 2

/-- Upper quotient `(V(x)−V(x−tv))/t + Λt|v|²/2`. -/
noncomputable def hiF (Lam : ℝ) (V : OneParticle d → ℝ) (v : OneParticle d → OneParticle d)
    (t : ℝ) (x : OneParticle d) : ℝ :=
  (V x - V (x - t • v x)) / t + Lam * t * ‖v x‖ ^ 2 / 2

lemma loF_le_inner {V : OneParticle d → ℝ} (hV : ContDiff ℝ ∞ V) {Lam : ℝ}
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    (v : OneParticle d → OneParticle d) {t : ℝ} (ht : 0 < t) (x : OneParticle d) :
    loF Lam V v t x ≤ ⟪v x, gradient V x⟫ := by
  have h := le_add_fderiv_add_sq hV hH x (t • v x)
  rw [fderiv_apply_eq_inner_gradient, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  unfold loF
  rw [real_inner_comm]
  have : (V (x + t • v x) - V x) / t ≤ ⟪gradient V x, v x⟫ + Lam * t * ‖v x‖ ^ 2 / 2 := by
    rw [div_le_iff₀ ht]; nlinarith
  linarith

lemma inner_le_hiF {V : OneParticle d → ℝ} (hV : ContDiff ℝ ∞ V) {Lam : ℝ}
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    (v : OneParticle d → OneParticle d) {t : ℝ} (ht : 0 < t) (x : OneParticle d) :
    ⟪v x, gradient V x⟫ ≤ hiF Lam V v t x := by
  have h := le_add_fderiv_add_sq hV hH x ((-t) • v x)
  rw [fderiv_apply_eq_inner_gradient, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, neg_smul, ← sub_eq_add_neg] at h
  unfold hiF
  rw [real_inner_comm]
  have : ⟪gradient V x, v x⟫ - Lam * t * ‖v x‖ ^ 2 / 2 ≤ (V x - V (x - t • v x)) / t := by
    rw [le_div_iff₀ ht]; nlinarith
  linarith

lemma loF_eq_zero {Lam : ℝ} {V : OneParticle d → ℝ} {v : OneParticle d → OneParticle d}
    {t : ℝ} {x : OneParticle d} (hx : v x = 0) : loF Lam V v t x = 0 := by
  simp [loF, hx]

lemma hiF_eq_zero {Lam : ℝ} {V : OneParticle d → ℝ} {v : OneParticle d → OneParticle d}
    {t : ℝ} {x : OneParticle d} (hx : v x = 0) : hiF Lam V v t x = 0 := by
  simp [hiF, hx]

lemma continuous_loF {Lam : ℝ} {V : OneParticle d → ℝ} (hV : Continuous V)
    {v : OneParticle d → OneParticle d} (hv : Continuous v) (t : ℝ) :
    Continuous (loF Lam V v t) := by
  unfold loF; fun_prop

lemma continuous_hiF {Lam : ℝ} {V : OneParticle d → ℝ} (hV : Continuous V)
    {v : OneParticle d → OneParticle d} (hv : Continuous v) (t : ℝ) :
    Continuous (hiF Lam V v t) := by
  unfold hiF; fun_prop

/-! ### Integrals against empirical measures -/

lemma empiricalProb_coe {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    (empiricalProb X : Measure (OneParticle d)) =
      ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (ParticlePosition X i)) := by
  simp [empiricalProb, hN, empiricalMeasure, Finset.smul_sum]

lemma integral_empirical {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N)
    (φ : OneParticle d → ℝ) :
    ∫ x, φ x ∂(empiricalProb X : Measure (OneParticle d)) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ParticlePosition X i) := by
  have hNt : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne')
  rw [empiricalProb_coe hN, integral_finsetSum_measure
    (fun i _ => (integrable_dirac (by simp)).smul_measure hNt)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, Finset.mul_sum]

lemma prod_empiricalProb {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    (empiricalProb X : Measure (OneParticle d)).prod (empiricalProb X : Measure (OneParticle d))
      = ∑ i : Fin N, ∑ j : Fin N, (((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) •
          Measure.dirac (ParticlePosition X i, ParticlePosition X j)) := by
  rw [empiricalProb_coe hN, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_smul]

lemma integral_prod_empirical {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N)
    (F : OneParticle d × OneParticle d → ℝ) :
    ∫ p, F p ∂((empiricalProb X : Measure (OneParticle d)).prod
        (empiricalProb X : Measure (OneParticle d))) =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        F (ParticlePosition X i, ParticlePosition X j) := by
  have hNt : (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne'))
      (ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne'))
  have hint : ∀ (i j : Fin N), Integrable F (((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) •
      Measure.dirac (ParticlePosition X i, ParticlePosition X j)) :=
    fun i j => (integrable_dirac (by simp)).smul_measure hNt
  rw [prod_empiricalProb hN, integral_finsetSum_measure (fun i _ =>
    integrable_finsetSum_measure.2 fun j _ => hint i j)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hint i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  ring

end RieszPoincare.EuclidLimFirst
