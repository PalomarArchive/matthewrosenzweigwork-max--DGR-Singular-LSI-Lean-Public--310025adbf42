import RieszPoincare.Providers.WholeTail.SoftmaxField
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# `prop:whole-tail#outward-drift-ibp` — pointwise bounds on the softmax field

Source L2184–L2215.  With `R(x) = ⟨x⟩`, `∇R(x) = x/R(x)`, `Yᵢ = pᵢ∇R(xᵢ)`:
* `gradient_bracket`: `∇R(x) = R(x)⁻¹ x`;
* `norm_softmaxField_le_one`: `∑ᵢ|Yᵢ|² ≤ ∑ pᵢ² ≤ 1`, hence `|Y| ≤ 1` and `|D_Y f| ≤ |∇f|`;
* `norm_softmaxField_sub_le`: `|Yᵢ − Yⱼ| ≤ (1+a)(pᵢ+pⱼ)|xᵢ−xⱼ|` for every pair (`a ≥ 0`),
  and `|Yᵢ − Yⱼ| ≤ pᵢ + pⱼ` (source L2187–L2197; we obtain the close-pair bound without the
  factor `e^{a|z|}` and for all pairs);
* `wellTerm_ge`: under `∇V·∇R ≥ λR − C₀`, `∑ᵢ Yᵢ·∇V(xᵢ) ≥ λ A_N − C₀` (source L2203–L2208,
  which states the weaker `λA_N − (λ + C₀)`).
-/

namespace RieszPoincare.WholeTail

open scoped RealInnerProductSpace

variable {d N : ℕ}

lemma bracket_sq (x : OneParticle d) : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
  unfold bracket; rw [Real.sq_sqrt (by positivity)]

lemma norm_le_bracket (x : OneParticle d) : ‖x‖ ≤ bracket x := by
  unfold bracket
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma hasGradientAt_bracket (x : OneParticle d) :
    HasGradientAt (bracket (d := d)) ((bracket x)⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : OneParticle d => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have hb := bracket_pos x
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, nsmul_eq_mul]
  unfold bracket at hb ⊢
  push_cast
  field_simp

/-- `∇R(x) = R(x)⁻¹ x`. -/
lemma gradient_bracket (x : OneParticle d) : gradient (bracket (d := d)) x = (bracket x)⁻¹ • x :=
  (hasGradientAt_bracket x).gradient

lemma particlePosition_softmaxField (a : ℝ) (X : ParticleConfig d N) (i : Fin N) :
    ParticlePosition (softmaxField a X) i
      = softmaxWeight a (radii X) i • (bracket (ParticlePosition X i))⁻¹ • ParticlePosition X i := by
  ext k
  simp [ParticlePosition, softmaxField_apply, div_eq_mul_inv, mul_comm]

lemma norm_inv_bracket_smul_le (x : OneParticle d) : ‖(bracket x)⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (bracket_pos x)]
  exact inv_mul_le_one_of_le₀ (norm_le_bracket x) (bracket_pos x).le

lemma norm_particlePosition_softmaxField_le (hN : 0 < N) (a : ℝ) (X : ParticleConfig d N)
    (i : Fin N) : ‖ParticlePosition (softmaxField a X) i‖ ≤ softmaxWeight a (radii X) i := by
  rw [particlePosition_softmaxField, norm_smul, Real.norm_eq_abs,
    abs_of_pos (softmaxWeight_pos hN a _ i)]
  exact mul_le_of_le_one_right (softmaxWeight_pos hN a _ i).le (norm_inv_bracket_smul_le _)

lemma norm_sq_config (X : ParticleConfig d N) :
    ‖X‖ ^ 2 = ∑ i, ‖ParticlePosition X i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- `|Y|² = ∑ᵢ |Yᵢ|² ≤ ∑ pᵢ² ≤ 1`. -/
theorem norm_softmaxField_le_one (hN : 0 < N) (a : ℝ) (X : ParticleConfig d N) :
    ‖softmaxField a X‖ ≤ 1 := by
  have hsq : ‖softmaxField a X‖ ^ 2 ≤ 1 := by
    rw [norm_sq_config]
    calc ∑ i, ‖ParticlePosition (softmaxField a X) i‖ ^ 2
        ≤ ∑ i, softmaxWeight a (radii X) i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := norm_particlePosition_softmaxField_le hN a X i
          have h2 : softmaxWeight a (radii X) i ≤ 1 := by
            rw [← sum_softmaxWeight hN a (radii X)]
            exact Finset.single_le_sum (fun j _ => (softmaxWeight_pos hN a _ j).le)
              (Finset.mem_univ i)
          have h0 := norm_nonneg (ParticlePosition (softmaxField a X) i)
          nlinarith
      _ = 1 := sum_softmaxWeight hN a _
  nlinarith [norm_nonneg (softmaxField a X)]

/-- `|D_Y f| = |⟨∇f, Y⟩| ≤ |∇f|` (source L2209–L2211). -/
theorem abs_inner_softmaxField_le (hN : 0 < N) (a : ℝ) (X G : ParticleConfig d N) :
    |⟪G, softmaxField a X⟫| ≤ ‖G‖ := by
  calc |⟪G, softmaxField a X⟫| ≤ ‖G‖ * ‖softmaxField a X‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖G‖ * 1 := mul_le_mul_of_nonneg_left (norm_softmaxField_le_one hN a X) (norm_nonneg _)
    _ = ‖G‖ := mul_one _

/-- `|∇R(x) − ∇R(y)| ≤ |x − y|`. -/
lemma norm_gradBracket_sub_le (x y : OneParticle d) :
    ‖(bracket x)⁻¹ • x - (bracket y)⁻¹ • y‖ ≤ ‖x - y‖ := by
  have hA : 0 < bracket x := bracket_pos x
  have hB : 0 < bracket y := bracket_pos y
  have hA1 := one_le_bracket x
  have hB1 := one_le_bracket y
  have hA2 : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := bracket_sq x
  have hB2 : bracket y ^ 2 = 1 + ‖y‖ ^ 2 := bracket_sq y
  have hc : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hL0 := norm_sub_sq_real ((bracket x)⁻¹ • x) ((bracket y)⁻¹ • y)
  rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hA, abs_of_pos hB] at hL0
  have hR := norm_sub_sq_real x y
  have hLn := norm_nonneg ((bracket x)⁻¹ • x - (bracket y)⁻¹ • y)
  have hDn := norm_nonneg (x - y)
  generalize bracket x = A at *
  generalize bracket y = B at *
  generalize ⟪x, y⟫ = c at *
  generalize ‖(A⁻¹ • x - B⁻¹ • y)‖ = L at *
  generalize ‖x - y‖ = D at *
  have hcAB : c + 1 ≤ A * B := by
    have h : (‖x‖ * ‖y‖ + 1) ^ 2 ≤ (A * B) ^ 2 := by
      rw [mul_pow, hA2, hB2]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h
    linarith
  have hL : L ^ 2 = 2 - 2 * (c + 1) / (A * B) - (A⁻¹ - B⁻¹) ^ 2 := by
    rw [hL0, mul_pow, mul_pow, show ‖x‖ ^ 2 = A ^ 2 - 1 by linarith,
      show ‖y‖ ^ 2 = B ^ 2 - 1 by linarith]
    field_simp
    ring
  have hR' : D ^ 2 = A ^ 2 + B ^ 2 - 2 - 2 * c := by rw [hR]; linarith
  set q := (c + 1) / (A * B) with hq
  have hAB : 0 < A * B := mul_pos hA hB
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hAB]; exact hcAB
  have hcq : c + 1 = q * (A * B) := by rw [hq]; field_simp
  have hAB1 : 1 ≤ A * B := by nlinarith
  have hkey : 2 - 2 * q ≤ A ^ 2 + B ^ 2 - 2 - 2 * c := by
    nlinarith [mul_le_mul_of_nonneg_right hAB1 (by linarith : (0:ℝ) ≤ 1 - q), sq_nonneg (A - B)]
  have hsq : L ^ 2 ≤ D ^ 2 := by
    rw [hL, hR', mul_div_assoc, ← hq]; nlinarith [sq_nonneg (A⁻¹ - B⁻¹)]
  exact (pow_le_pow_iff_left₀ hLn hDn two_ne_zero).mp hsq

/-- `|R(x) − R(y)| ≤ |x − y|`. -/
lemma abs_bracket_sub_le (x y : OneParticle d) : |bracket x - bracket y| ≤ ‖x - y‖ := by
  have hA2 := bracket_sq x
  have hB2 := bracket_sq y
  have hA := bracket_pos x
  have hB := bracket_pos y
  have hc : (‖x‖ * ‖y‖ + 1) ^ 2 ≤ (bracket x * bracket y) ^ 2 := by
    rw [mul_pow, hA2, hB2]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hc' : ‖x‖ * ‖y‖ + 1 ≤ bracket x * bracket y :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hc
  have h1 : (bracket x - bracket y) ^ 2 ≤ (‖x‖ - ‖y‖) ^ 2 := by nlinarith
  have h2 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have h3 : |bracket x - bracket y| ≤ |‖x‖ - ‖y‖| := sq_le_sq.mp h1
  linarith

/-- `|e^u − e^v| ≤ |u − v| (e^u + e^v)`. -/
lemma abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ |u - v| * (Real.exp u + Real.exp v) := by
  wlog huv : v ≤ u generalizing u v
  · have := this v u (le_of_not_ge huv)
    rw [abs_sub_comm, abs_sub_comm v u, add_comm] at this
    exact this
  have hle : Real.exp v ≤ Real.exp u := Real.exp_le_exp.mpr huv
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr huv)]
  have h := Real.add_one_le_exp (v - u)
  have : Real.exp u * Real.exp (v - u) = Real.exp v := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos u, Real.exp_pos v]

/-- `|pᵢ − pⱼ| ≤ a |xᵢ − xⱼ| (pᵢ + pⱼ)` for `a ≥ 0`. -/
lemma abs_softmaxWeight_sub_le (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a) (X : ParticleConfig d N)
    (i j : Fin N) :
    |softmaxWeight a (radii X) i - softmaxWeight a (radii X) j|
      ≤ a * ‖ParticlePosition X i - ParticlePosition X j‖ *
        (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) := by
  have hW := softmaxNorm_pos hN a (radii X)
  unfold softmaxWeight
  rw [← sub_div, abs_div, abs_of_pos hW, ← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hW]
  refine (abs_exp_sub_exp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (abs_bracket_sub_le _ _) ha

/-- `|Yᵢ − Yⱼ| ≤ (1 + a)(pᵢ + pⱼ)|xᵢ − xⱼ|` (source L2187–L2197). -/
theorem norm_softmaxField_sub_le (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a) (X : ParticleConfig d N)
    (i j : Fin N) :
    ‖ParticlePosition (softmaxField a X) i - ParticlePosition (softmaxField a X) j‖
      ≤ (1 + a) * (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) *
        ‖ParticlePosition X i - ParticlePosition X j‖ := by
  set pi := softmaxWeight a (radii X) i
  set pj := softmaxWeight a (radii X) j
  set gi := (bracket (ParticlePosition X i))⁻¹ • ParticlePosition X i
  set gj := (bracket (ParticlePosition X j))⁻¹ • ParticlePosition X j
  set z := ‖ParticlePosition X i - ParticlePosition X j‖
  have hpi := softmaxWeight_pos hN a (radii X) i
  have hpj := softmaxWeight_pos hN a (radii X) j
  rw [particlePosition_softmaxField, particlePosition_softmaxField]
  have hdecomp : pi • gi - pj • gj = pi • (gi - gj) + (pi - pj) • gj := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  calc ‖pi • (gi - gj) + (pi - pj) • gj‖ ≤ ‖pi • (gi - gj)‖ + ‖(pi - pj) • gj‖ := norm_add_le _ _
    _ = pi * ‖gi - gj‖ + |pi - pj| * ‖gj‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi]
    _ ≤ pi * z + (a * z * (pi + pj)) * 1 := by
        gcongr
        · exact norm_gradBracket_sub_le _ _
        · exact abs_softmaxWeight_sub_le hN ha X i j
        · exact norm_inv_bracket_smul_le _
    _ ≤ (1 + a) * (pi + pj) * z := by
        have hz : 0 ≤ z := norm_nonneg _
        nlinarith [mul_nonneg hpj.le hz]

/-- Far-pair bound `|Yᵢ − Yⱼ| ≤ pᵢ + pⱼ`. -/
theorem norm_softmaxField_sub_le_add (hN : 0 < N) (a : ℝ) (X : ParticleConfig d N)
    (i j : Fin N) :
    ‖ParticlePosition (softmaxField a X) i - ParticlePosition (softmaxField a X) j‖
      ≤ softmaxWeight a (radii X) i + softmaxWeight a (radii X) j :=
  (norm_sub_le _ _).trans (add_le_add (norm_particlePosition_softmaxField_le hN a X i)
    (norm_particlePosition_softmaxField_le hN a X j))

/-- Radial confinement bounds the well term: if `∇V·∇R ≥ λR − C₀` pointwise, then
`∑ᵢ Yᵢ·∇V(xᵢ) ≥ λ A_N − C₀` (source L2203–L2208). -/
theorem wellTerm_ge (hN : 0 < N) (a : ℝ) {V : OneParticle d → ℝ} {lam C₀ : ℝ}
    (hconf : ∀ x, lam * bracket x - C₀ ≤ ⟪gradient V x, gradient (bracket (d := d)) x⟫)
    (X : ParticleConfig d N) :
    lam * softmaxMean a (radii X) - C₀
      ≤ ∑ i, ⟪ParticlePosition (softmaxField a X) i, gradient V (ParticlePosition X i)⟫ := by
  have hterm : ∀ i, ⟪ParticlePosition (softmaxField a X) i, gradient V (ParticlePosition X i)⟫
      = softmaxWeight a (radii X) i *
        ⟪gradient V (ParticlePosition X i), gradient (bracket (d := d)) (ParticlePosition X i)⟫ := by
    intro i
    rw [particlePosition_softmaxField, real_inner_smul_left, gradient_bracket, real_inner_comm]
  simp_rw [hterm]
  calc lam * softmaxMean a (radii X) - C₀
      = ∑ i, softmaxWeight a (radii X) i * (lam * radii X i - C₀) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmaxWeight hN, one_mul,
          softmaxMean, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hconf _) (softmaxWeight_pos hN a _ i).le

end RieszPoincare.WholeTail
