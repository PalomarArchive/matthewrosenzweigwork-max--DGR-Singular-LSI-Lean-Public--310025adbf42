module

public import Mathlib
public import UniformLSI.Lib.Sparse.Curv
public import UniformLSI.Lib.Sparse.Fiber
public import UniformLSI.Lib.CondPI.Approx
public import UniformLSI.Lib.Poincare.Config

/-!
# The two-label IBP matrix

`B = diag(M / q_k) + (q₀ q₁)⁻¹ E_{4ℓ}` on `Config d 2`: measurable, symmetric, `0 ≤ B ≤ C`, and
`div(q₀ q₁ B) = 0` weakly.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState
open UniformLSI.Lib.ReplGap

noncomputable section

variable {d : ℕ}

/-- `q_k(u_k)`. -/
def qsel (q0 q1 : Torus d → ℝ) (u : Config d 2) (k : Fin 2) : ℝ :=
  if k = 0 then q0 (u 0) else q1 (u 1)

/-- The reference of the other label. -/
def qoth (q0 q1 : Torus d → ℝ) (u : Config d 2) (k : Fin 2) : ℝ :=
  if k = 0 then q1 (u 1) else q0 (u 0)

/-- `q₀(u₀) q₁(u₁)`. -/
def qprod (q0 q1 : Torus d → ℝ) (u : Config d 2) : ℝ := q0 (u 0) * q1 (u 1)

theorem qprod_eq (q0 q1 : Torus d → ℝ) (u : Config d 2) (k : Fin 2) :
    qprod q0 q1 u = qsel q0 q1 u k * qoth q0 q1 u k := by
  fin_cases k <;> simp [qsel, qoth, qprod, mul_comm]

/-- The two-label matrix. -/
def Bmat (b : Torus d → ℝ) (ℓ L M : ℝ) (q0 q1 : Torus d → ℝ) (u : Config d 2) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.diagonal (fun c => M / qsel q0 q1 u c.1) +
    (qprod q0 q1 u)⁻¹ • Eell d 2 b (4 * ℓ) L (coverRep u)

theorem Bmat_apply (b : Torus d → ℝ) (ℓ L M : ℝ) (q0 q1 : Torus d → ℝ) (u : Config d 2)
    (c c' : Fin 2 × Fin d) :
    Bmat b ℓ L M q0 q1 u c c' = (if c = c' then M / qsel q0 q1 u c.1 else 0) +
      (qprod q0 q1 u)⁻¹ * Eell d 2 b (4 * ℓ) L (coverRep u) c c' := by
  simp [Bmat, Matrix.diagonal_apply]

theorem measurable_vec2 :
    Measurable fun p : Torus d × Torus d => (![p.1, p.2] : Config d 2) := by
  refine measurable_pi_iff.mpr fun k => ?_
  fin_cases k
  · exact measurable_fst
  · exact measurable_snd

theorem bm_gradEntry {m : ℕ} {φ : Config d m → ℝ} (hφ : IsSmoothTest φ) (c : Fin m × Fin d) :
    BM fun u => gradEntry φ u c :=
  ⟨measurable_of_isSmoothTest (isSmoothTest_gradEntry hφ c),
    exists_bound_of_isSmoothTest (isSmoothTest_gradEntry hφ c)⟩

theorem integral_gradEntry_slice0 {φ : Config d 2 → ℝ} (hφ : IsSmoothTest φ) (b' : Torus d)
    (p : Fin d) : ∫ a, gradEntry φ ![a, b'] (0, p) ∂torusHaar d = 0 := by
  set σ : Fin 2 → Option (Fin 1) := ![some 0, none] with hσ
  have hsub : ∀ Y : Config d 1, subst ![b', b'] σ Y = ![Y 0, b'] := by
    intro Y; funext k; fin_cases k <;> rfl
  have hψ := isSmoothTest_comp_subst hφ ![b', b'] σ
  have h0 := integral_fderiv_comp_coverProj_eq_zero (fun Y => φ (subst ![b', b'] σ Y))
    (hψ.of_le (by simp)) (0, p)
  have h1 : ∀ Y : Config d 1, fderiv ℝ ((fun Y => φ (subst ![b', b'] σ Y)) ∘ coverProj)
      (coverRep Y) (EuclideanSpace.single (0, p) 1) = gradEntry φ ![Y 0, b'] (0, p) := by
    intro Y
    rw [← hsub Y]
    refine gradEntry_comp_subst_of_unique hφ _ σ Y (k := 0) (l := 0) rfl ?_ p
    intro k' hk'
    fin_cases k'
    · rfl
    · simp [hσ] at hk'
  simp_rw [h1] at h0
  rwa [CondPI.integral_config_one (fun a => gradEntry φ ![a, b'] (0, p))] at h0

theorem integral_gradEntry_slice1 {φ : Config d 2 → ℝ} (hφ : IsSmoothTest φ) (a' : Torus d)
    (p : Fin d) : ∫ b, gradEntry φ ![a', b] (1, p) ∂torusHaar d = 0 := by
  set σ : Fin 2 → Option (Fin 1) := ![none, some 0] with hσ
  have hsub : ∀ Y : Config d 1, subst ![a', a'] σ Y = ![a', Y 0] := by
    intro Y; funext k; fin_cases k <;> rfl
  have hψ := isSmoothTest_comp_subst hφ ![a', a'] σ
  have h0 := integral_fderiv_comp_coverProj_eq_zero (fun Y => φ (subst ![a', a'] σ Y))
    (hψ.of_le (by simp)) (0, p)
  have h1 : ∀ Y : Config d 1, fderiv ℝ ((fun Y => φ (subst ![a', a'] σ Y)) ∘ coverProj)
      (coverRep Y) (EuclideanSpace.single (0, p) 1) = gradEntry φ ![a', Y 0] (1, p) := by
    intro Y
    rw [← hsub Y]
    refine gradEntry_comp_subst_of_unique hφ _ σ Y (k := 1) (l := 0) rfl ?_ p
    intro k' hk'
    fin_cases k'
    · simp [hσ] at hk'
    · rfl
  simp_rw [h1] at h0
  rwa [CondPI.integral_config_one (fun b => gradEntry φ ![a', b] (1, p))] at h0

section Props

variable {b : Torus d → ℝ} {Cb : ℝ} {ℓ L M : ℝ} {q0 q1 : Torus d → ℝ} {qlo qhi : ℝ}

theorem measurable_qsel (h0 : Measurable q0) (h1 : Measurable q1) (k : Fin 2) :
    Measurable fun u : Config d 2 => qsel q0 q1 u k := by
  unfold qsel
  split_ifs
  · exact h0.comp (measurable_pi_apply 0)
  · exact h1.comp (measurable_pi_apply 1)

theorem Bmat_quad (u : Config d 2) (ξ : Fin 2 × Fin d → ℝ) :
    ξ ⬝ᵥ Bmat b ℓ L M q0 q1 u *ᵥ ξ = ∑ c, M / qsel q0 q1 u c.1 * ξ c ^ 2 +
      (qprod q0 q1 u)⁻¹ * (ξ ⬝ᵥ Eell d 2 b (4 * ℓ) L (coverRep u) *ᵥ ξ) := by
  unfold Bmat
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem Bmat_bounds (hqlo : 0 < qlo)
    (hq0 : ∀ x, qlo ≤ q0 x ∧ q0 x ≤ qhi) (hq1 : ∀ x, qlo ≤ q1 x ∧ q1 x ≤ qhi) {CEn : ℝ}
    (hCEn : ∀ (y : Cover d 2) (ξ : Fin 2 × Fin d → ℝ),
      |ξ ⬝ᵥ Eell d 2 b (4 * ℓ) L y *ᵥ ξ| ≤ CEn * (ξ ⬝ᵥ ξ))
    (hM : CEn * qhi ≤ M * qlo ^ 2) (hM0 : 0 ≤ M) (u : Config d 2) (ξ : Fin 2 × Fin d → ℝ) :
    0 ≤ ξ ⬝ᵥ Bmat b ℓ L M q0 q1 u *ᵥ ξ ∧
      ξ ⬝ᵥ Bmat b ℓ L M q0 q1 u *ᵥ ξ ≤ (M / qlo + CEn / qlo ^ 2) * (ξ ⬝ᵥ ξ) := by
  have hqhi : 0 < qhi := (hqlo.trans_le (hq0 (u 0)).1).trans_le (hq0 (u 0)).2
  have hsel : ∀ k, qlo ≤ qsel q0 q1 u k ∧ qsel q0 q1 u k ≤ qhi := fun k => by
    unfold qsel; split_ifs
    · exact hq0 _
    · exact hq1 _
  have hξ : ξ ⬝ᵥ ξ = ∑ c, ξ c ^ 2 := by simp [dotProduct, sq]
  have hξ0 : 0 ≤ ξ ⬝ᵥ ξ := by rw [hξ]; positivity
  set Q := ξ ⬝ᵥ Eell d 2 b (4 * ℓ) L (coverRep u) *ᵥ ξ with hQ
  have hQb := hCEn (coverRep u) ξ
  set κ := (qprod q0 q1 u)⁻¹ with hκ
  have hqp : qlo ^ 2 ≤ qprod q0 q1 u ∧ qprod q0 q1 u ≤ qhi ^ 2 := by
    unfold qprod
    constructor
    · rw [sq]; exact mul_le_mul (hq0 _).1 (hq1 _).1 hqlo.le (hqlo.trans_le (hq0 _).1).le
    · rw [sq]; exact mul_le_mul (hq0 _).2 (hq1 _).2 (hqlo.trans_le (hq1 _).1).le hqhi.le
  have hκ0 : 0 ≤ κ := inv_nonneg.2 ((sq_nonneg qlo).trans hqp.1)
  have hκ1 : κ ≤ 1 / qlo ^ 2 := by
    rw [hκ, one_div]; exact inv_anti₀ (by positivity) hqp.1
  have hκQ : |κ * Q| ≤ CEn / qlo ^ 2 * (ξ ⬝ᵥ ξ) := by
    rw [abs_mul, abs_of_nonneg hκ0]
    calc κ * |Q| ≤ 1 / qlo ^ 2 * (CEn * (ξ ⬝ᵥ ξ)) :=
          mul_le_mul hκ1 hQb (abs_nonneg _) (by positivity)
      _ = CEn / qlo ^ 2 * (ξ ⬝ᵥ ξ) := by ring
  have hD1 : M / qhi * (ξ ⬝ᵥ ξ) ≤ ∑ c, M / qsel q0 q1 u c.1 * ξ c ^ 2 := by
    rw [hξ, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left hM0 (hqlo.trans_le (hsel c.1).1) (hsel c.1).2
  have hD2 : ∑ c, M / qsel q0 q1 u c.1 * ξ c ^ 2 ≤ M / qlo * (ξ ⬝ᵥ ξ) := by
    rw [hξ, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left hM0 hqlo (hsel c.1).1
  have hMC : CEn / qlo ^ 2 ≤ M / qhi := by
    rw [div_le_div_iff₀ (by positivity) hqhi]; linarith
  rw [Bmat_quad]
  have := abs_le.1 hκQ
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hMC hξ0]
  · nlinarith


theorem integral_qoth_grad (h0 : Measurable q0) (h1 : Measurable q1)
    (hq0 : ∀ x, |q0 x| ≤ qhi) (hq1 : ∀ x, |q1 x| ≤ qhi) {φ : Config d 2 → ℝ}
    (hφ : IsSmoothTest φ) (c' : Fin 2 × Fin d) :
    ∫ u, qoth q0 q1 u c'.1 * gradEntry φ u c' ∂configHaar d 2 = 0 := by
  obtain ⟨k, p⟩ := c'
  have hg := bm_gradEntry hφ (k, p)
  have hqo : BM fun u : Config d 2 => qoth q0 q1 u k := by
    refine ⟨?_, qhi, fun u => ?_⟩
    · unfold qoth; split_ifs
      · exact h1.comp (measurable_pi_apply 1)
      · exact h0.comp (measurable_pi_apply 0)
    · unfold qoth; split_ifs
      · exact hq1 _
      · exact hq0 _
  rw [integral_fin_two (hqo.mul hg).integrable]
  fin_cases k
  · simp only [qoth, Fin.zero_eta, ite_true, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hint : Integrable (Function.uncurry fun a b => q1 b * gradEntry φ ![a, b] (0, p))
        ((torusHaar d).prod (torusHaar d)) := by
      have hb2 : BM (Function.uncurry fun a b => q1 b * gradEntry φ ![a, b] (0, p)) := by
        obtain ⟨Cg, hCg⟩ := hg.2
        refine ⟨(h1.comp measurable_snd).mul (hg.1.comp measurable_vec2), qhi * Cg, fun x => ?_⟩
        simp only [Function.uncurry, abs_mul]
        exact mul_le_mul (hq1 _) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hq1 x.2))
      exact hb2.integrable
    rw [integral_integral_swap hint]
    simp_rw [integral_const_mul, integral_gradEntry_slice0 hφ, mul_zero, integral_zero]
  · simp only [qoth, Fin.mk_one, one_ne_zero, ite_false, Matrix.cons_val_zero]
    simp_rw [integral_const_mul, integral_gradEntry_slice1 hφ, mul_zero, integral_zero]

variable (hb : ChartQuad d b Cb)
include hb

theorem measurable_Bmat (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 16) (hL : 1 ≤ L) (h0 : Measurable q0)
    (h1 : Measurable q1) (c c' : Fin 2 × Fin d) :
    Measurable fun u => Bmat b ℓ L M q0 q1 u c c' := by
  simp only [Bmat_apply]
  refine Measurable.add ?_ ?_
  · split_ifs
    · exact measurable_const.div (measurable_qsel h0 h1 c.1)
    · exact measurable_const
  · refine Measurable.mul ?_ ?_
    · exact ((h0.comp (measurable_pi_apply 0)).mul (h1.comp (measurable_pi_apply 1))).inv
    · have hc : Continuous fun y : Cover d 2 => Eell d 2 b (4 * ℓ) L y c c' :=
        (continuous_apply c').comp ((continuous_apply c).comp
          (Eell_continuous hb 2 (by positivity) (by linarith) hL))
      exact hc.measurable.comp measurable_coverRep

theorem Bmat_symm (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 16) (hL : 1 ≤ L) (u : Config d 2) :
    (Bmat b ℓ L M q0 q1 u).transpose = Bmat b ℓ L M q0 q1 u := by
  unfold Bmat
  rw [Matrix.transpose_add, Matrix.diagonal_transpose, Matrix.transpose_smul,
    Eell_symm hb 2 (by positivity) (by linarith) hL]

theorem contDiff_Eell_entry (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 16) (c c' : Fin 2 × Fin d) :
    ContDiff ℝ 1 fun y : Cover d 2 => Eell d 2 b (4 * ℓ) L y c c' := by
  unfold Eell
  by_cases h : c.1 = c'.1
  · simp only [h, ite_true]; exact contDiff_const
  · simp only [h, ite_false]
    exact Eblock_contDiff hb 2 (by positivity) (by linarith) L c.1 c'.1 c.2 c'.2

theorem Eell_div_sum (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 16) (hL : 1 ≤ L) (y : Cover d 2)
    (c' : Fin 2 × Fin d) :
    ∑ c, fderiv ℝ (fun y => Eell d 2 b (4 * ℓ) L y c c') y (EuclideanSpace.single c 1) = 0 := by
  have hsym : ∀ c, (fun y => Eell d 2 b (4 * ℓ) L y c c') = fun y => Eell d 2 b (4 * ℓ) L y c' c := by
    intro c; funext y
    conv_lhs => rw [← Eell_symm hb 2 (by positivity : 0 < 4 * ℓ) (by linarith) hL y]
    rfl
  simp_rw [hsym]
  obtain ⟨k', p'⟩ := c'
  have hzero : ∀ q : Fin d, (fun y => Eell d 2 b (4 * ℓ) L y (k', p') (k', q)) = fun _ => 0 := by
    intro q; funext y; simp [Eell]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hz : ∑ q : Fin d, fderiv ℝ (fun y => Eell d 2 b (4 * ℓ) L y (k', p') (k', q)) y
      (EuclideanSpace.single (k', q) 1) = 0 :=
    Finset.sum_eq_zero fun q _ => by rw [hzero q]; simp
  rcases (show k' = 0 ∨ k' = 1 by fin_cases k' <;> simp) with rfl | rfl
  · rw [hz, zero_add]
    exact Eell_div_free hb 2 (by positivity) (by linarith) hL y 0 1 (by decide) p'
  · rw [hz, add_zero]
    exact Eell_div_free hb 2 (by positivity) (by linarith) hL y 1 0 (by decide) p'

theorem integral_Eell_grad (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 16) {φ : Config d 2 → ℝ}
    (hφ : IsSmoothTest φ) (c c' : Fin 2 × Fin d) :
    ∫ u, Eell d 2 b (4 * ℓ) L (coverRep u) c c' * gradEntry φ u c ∂configHaar d 2 =
      -∫ u, φ u * fderiv ℝ (fun y => Eell d 2 b (4 * ℓ) L y c c') (coverRep u)
        (EuclideanSpace.single c 1) ∂configHaar d 2 := by
  set E : Cover d 2 → ℝ := fun y => Eell d 2 b (4 * ℓ) L y c c' with hE
  have hEc : ContDiff ℝ 1 E := contDiff_Eell_entry hb hℓ hℓ1 c c'
  have hφ1 : ContDiff ℝ 1 (φ ∘ coverProj) := hφ.of_le (by simp)
  set H : Config d 2 → ℝ := fun u => φ u * E (coverRep u) with hH
  have hHc : H ∘ coverProj = fun y => (φ ∘ coverProj) y * E y := by
    funext y
    simp only [hH, hE, Function.comp]
    rw [Eell_periodic b (4 * ℓ) L (coverProj_coverRep (coverProj y))]
  have h0 := integral_fderiv_comp_coverProj_eq_zero H (by rw [hHc]; exact hφ1.mul hEc) c
  have hder : ∀ u : Config d 2, fderiv ℝ (H ∘ coverProj) (coverRep u) (EuclideanSpace.single c 1) =
      φ u * fderiv ℝ E (coverRep u) (EuclideanSpace.single c 1) +
        E (coverRep u) * gradEntry φ u c := by
    intro u
    rw [hHc]
    have hf := (hφ1.differentiable one_ne_zero (coverRep u)).hasFDerivAt
    have hg := (hEc.differentiable one_ne_zero (coverRep u)).hasFDerivAt
    have hm : HasFDerivAt (fun y => (φ ∘ coverProj) y * E y)
        ((φ ∘ coverProj) (coverRep u) • fderiv ℝ E (coverRep u) +
          E (coverRep u) • fderiv ℝ (φ ∘ coverProj) (coverRep u)) (coverRep u) := hf.mul hg
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Function.comp, coverProj_coverRep]
    unfold gradEntry
    ring
  simp_rw [hder] at h0
  have hcE : Continuous fun y => fderiv ℝ E y (EuclideanSpace.single c 1) :=
    (hEc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C1, hC1⟩ := Poincare.exists_bound_comp_coverRep _ hcE
  obtain ⟨C2, hC2⟩ := Poincare.exists_bound_comp_coverRep _ hEc.continuous
  have hbE' : BM fun u : Config d 2 => fderiv ℝ E (coverRep u) (EuclideanSpace.single c 1) :=
    ⟨hcE.measurable.comp measurable_coverRep, C1, fun u => by simpa using hC1 u⟩
  have hbE : BM fun u : Config d 2 => E (coverRep u) :=
    ⟨hEc.continuous.measurable.comp measurable_coverRep, C2, fun u => by simpa using hC2 u⟩
  have hbφ : BM φ := ⟨measurable_of_isSmoothTest hφ, exists_bound_of_isSmoothTest hφ⟩
  rw [integral_add (hbφ.mul hbE').integrable (hbE.mul (bm_gradEntry hφ c)).integrable] at h0
  linarith

/-- **Weak divergence-free**: `∑_c ∫ q₀q₁ B_{cc'} ∂_c φ = 0`. -/
theorem Bmat_div (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 16) (hL : 1 ≤ L) (hqlo : 0 < qlo)
    (h0 : Measurable q0) (h1 : Measurable q1)
    (hq0 : ∀ x, qlo ≤ q0 x ∧ q0 x ≤ qhi) (hq1 : ∀ x, qlo ≤ q1 x ∧ q1 x ≤ qhi)
    (φ : Config d 2 → ℝ) (hφ : IsSmoothTest φ) (c' : Fin 2 × Fin d) :
    ∑ c, ∫ u, qprod q0 q1 u * Bmat b ℓ L M q0 q1 u c c' * gradEntry φ u c ∂configHaar d 2 = 0 := by
  have hsel : ∀ u k, qsel q0 q1 u k ≠ 0 := fun u k => by
    unfold qsel; split_ifs
    · exact (hqlo.trans_le (hq0 _).1).ne'
    · exact (hqlo.trans_le (hq1 _).1).ne'
  have hpr : ∀ u, qprod q0 q1 u ≠ 0 := fun u =>
    mul_ne_zero (hqlo.trans_le (hq0 _).1).ne' (hqlo.trans_le (hq1 _).1).ne'
  have hpt : ∀ u c, qprod q0 q1 u * Bmat b ℓ L M q0 q1 u c c' * gradEntry φ u c =
      (if c = c' then M * qoth q0 q1 u c.1 * gradEntry φ u c else 0) +
        Eell d 2 b (4 * ℓ) L (coverRep u) c c' * gradEntry φ u c := by
    intro u c
    rw [Bmat_apply, mul_add, add_mul]
    congr 1
    · split_ifs
      · rw [qprod_eq q0 q1 u c.1]
        field_simp [hsel u c.1]
      · simp
    · field_simp [hpr u]
  simp_rw [hpt]
  have hqb0 : ∀ x, |q0 x| ≤ qhi := fun x => by
    rw [abs_of_nonneg (hqlo.le.trans (hq0 x).1)]; exact (hq0 x).2
  have hqb1 : ∀ x, |q1 x| ≤ qhi := fun x => by
    rw [abs_of_nonneg (hqlo.le.trans (hq1 x).1)]; exact (hq1 x).2
  have hqo : ∀ k, BM fun u : Config d 2 => qoth q0 q1 u k := fun k => by
    refine ⟨?_, qhi, fun u => ?_⟩
    · unfold qoth; split_ifs
      · exact h1.comp (measurable_pi_apply 1)
      · exact h0.comp (measurable_pi_apply 0)
    · unfold qoth; split_ifs
      · exact hqb1 _
      · exact hqb0 _
  have hEm : ∀ c, BM fun u : Config d 2 => Eell d 2 b (4 * ℓ) L (coverRep u) c c' := fun c => by
    have hc := (contDiff_Eell_entry hb (L := L) hℓ hℓ1 c c').continuous
    obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep _ hc
    exact ⟨hc.measurable.comp measurable_coverRep, C, fun u => by simpa using hC u⟩
  have hI1 : ∀ c, Integrable (fun u => if c = c' then M * qoth q0 q1 u c.1 * gradEntry φ u c
      else 0) (configHaar d 2) := fun c => by
    split_ifs
    · exact (((BM.const M).mul (hqo c.1)).mul (bm_gradEntry hφ c)).integrable
    · exact integrable_const 0
  have hI2 : ∀ c, Integrable (fun u => Eell d 2 b (4 * ℓ) L (coverRep u) c c' * gradEntry φ u c)
      (configHaar d 2) := fun c => ((hEm c).mul (bm_gradEntry hφ c)).integrable
  simp_rw [integral_add (hI1 _) (hI2 _), Finset.sum_add_distrib]
  have hA : ∑ c, ∫ u, (if c = c' then M * qoth q0 q1 u c.1 * gradEntry φ u c else 0)
      ∂configHaar d 2 = 0 := by
    have : ∀ c, ∫ u, (if c = c' then M * qoth q0 q1 u c.1 * gradEntry φ u c else 0)
        ∂configHaar d 2 = if c = c' then ∫ u, M * qoth q0 q1 u c.1 * gradEntry φ u c
          ∂configHaar d 2 else 0 := fun c => by split_ifs <;> simp
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_qoth_grad h0 h1 hqb0 hqb1 hφ c', mul_zero]
  rw [hA, zero_add]
  simp_rw [integral_Eell_grad hb hℓ hℓ1 hφ]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  have hI3 : ∀ c, Integrable (fun u => φ u * fderiv ℝ (fun y => Eell d 2 b (4 * ℓ) L y c c')
      (coverRep u) (EuclideanSpace.single c 1)) (configHaar d 2) := fun c => by
    have hcE : Continuous fun y => fderiv ℝ (fun y => Eell d 2 b (4 * ℓ) L y c c') y
        (EuclideanSpace.single c 1) :=
      ((contDiff_Eell_entry hb hℓ hℓ1 c c').continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    obtain ⟨C1, hC1⟩ := Poincare.exists_bound_comp_coverRep _ hcE
    have hbφ : BM φ := ⟨measurable_of_isSmoothTest hφ, exists_bound_of_isSmoothTest hφ⟩
    exact (hbφ.mul ⟨hcE.measurable.comp measurable_coverRep, C1, fun u => by simpa using hC1 u⟩).integrable
  rw [← integral_finsetSum _ fun c _ => hI3 c]
  simp_rw [← Finset.mul_sum, Eell_div_sum hb hℓ hℓ1 hL, mul_zero, integral_zero]

end Props

end

end UniformLSI.Lib.Sparse
