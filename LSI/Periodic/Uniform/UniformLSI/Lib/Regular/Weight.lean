module

public import Mathlib
public import UniformLSI.Lib.Regular.Defs
public import UniformLSI.Lib.CondPI.Main
public import UniformLSI.Lib.GroundState.Identity
public import UniformLSI.Lib.UpperLap.Grad

/-!
# The periodic distance `S` and weighted form bounds

`sDist x = Σ_j sin²(π x_j)/π²` is a smooth periodic substitute for `|x|²`. A ground-state
(vector field) argument with the field `b ∇S (S + δ)^{-p}` gives, for `0 < p ≤ 1` and `2p < d`,
`∫ u² S^{-p} ≤ A ∫ |∇u|² + C ∫ u²`; with `p = 1`, `d ≥ 3` this is the compact Hardy inequality.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap

variable {d : ℕ}

/-! ### The circle profile -/

/-- `sin²(πθ)/π² = (1 - cos 2πθ)/(2π²)` on the unit circle. -/
noncomputable def sinSq (y : UnitAddCircle) : ℝ := (1 - (fourier 1 y).re) / (2 * Real.pi ^ 2)

theorem sinSq_coe (r : ℝ) :
    sinSq (r : UnitAddCircle) = (1 - Real.cos (2 * Real.pi * r)) / (2 * Real.pi ^ 2) := by
  rw [sinSq, fourier_coe_apply]
  congr 2
  have : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / (((1 : ℝ)) : ℂ)) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem one_sub_cos_two_mul (θ : ℝ) : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul, Real.sin_sq]; ring

theorem sinSq_nonneg (y : UnitAddCircle) : 0 ≤ sinSq y := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [sinSq_coe]
  have := Real.cos_le_one (2 * Real.pi * r)
  have : 0 < 2 * Real.pi ^ 2 := by positivity
  exact div_nonneg (by linarith) this.le

theorem sinSq_le_const (y : UnitAddCircle) : sinSq y ≤ 1 / Real.pi ^ 2 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [sinSq_coe, div_le_div_iff₀ (by positivity) (by positivity)]
  have := Real.neg_one_le_cos (2 * Real.pi * r)
  nlinarith [Real.pi_pos]

theorem sinSq_le_sq (r : ℝ) : sinSq (r : UnitAddCircle) ≤ r ^ 2 := by
  rw [sinSq_coe, div_le_iff₀ (by positivity)]
  have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * r)
  nlinarith

theorem sinSq_ge {r : ℝ} (hr : |r| ≤ 1 / 2) : 4 * r ^ 2 / Real.pi ^ 2 ≤ sinSq (r : UnitAddCircle) := by
  rw [sinSq_coe, show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, one_sub_cos_two_mul]
  have h := abs_sin_pi_ge hr
  have h2 : (2 * |r|) ^ 2 ≤ |Real.sin (Real.pi * r)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos, sq_nonneg Real.pi]

/-! ### The periodic distance on the torus -/

/-- `S(x) = Σ_j sin²(π x_j)/π²`. -/
noncomputable def sDist (x : Torus d) : ℝ := ∑ j, sinSq (x j)

theorem sDist_nonneg (x : Torus d) : 0 ≤ sDist x :=
  Finset.sum_nonneg fun _ _ => sinSq_nonneg _

theorem sDist_le_const (x : Torus d) : sDist x ≤ d / Real.pi ^ 2 := by
  unfold sDist
  calc ∑ j, sinSq (x j) ≤ ∑ _j : Fin d, 1 / Real.pi ^ 2 :=
        Finset.sum_le_sum fun _ _ => sinSq_le_const _
    _ = d / Real.pi ^ 2 := by simp [div_eq_mul_inv]

theorem sDist_pos {x : Torus d} (hx : x ≠ 0) : 0 < sDist x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨r, hr, hr2⟩ := Kernel.exists_lift (x i)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hi (by rw [← hr, AddCircle.coe_zero])
  have hpos : 0 < sinSq (x i) := by
    rw [← hr]
    refine lt_of_lt_of_le ?_ (sinSq_ge hr2)
    have : 0 < r ^ 2 := by positivity
    positivity
  unfold sDist
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun j _ => sinSq_nonneg (x j)) (Finset.mem_univ i))

theorem sinSq_le_norm_sq (y : UnitAddCircle) : sinSq y ≤ ‖y‖ ^ 2 := by
  obtain ⟨r, rfl, hr⟩ := Kernel.exists_lift y
  have hn : ‖(r : UnitAddCircle)‖ = |r| :=
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by rw [abs_one]; exact hr)
  rw [hn, sq_abs]
  exact sinSq_le_sq r

theorem sDist_le_norm_sq (x : Torus d) : sDist x ≤ d * ‖x‖ ^ 2 := by
  unfold sDist
  calc ∑ j, sinSq (x j) ≤ ∑ _j : Fin d, ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => (sinSq_le_norm_sq (x j)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) 2)
    _ = d * ‖x‖ ^ 2 := by simp

/-- Sum of squares of lifts dominates `S`. -/
theorem sDist_le_sum_sq (x : Torus d) (r : Fin d → ℝ) (hr : ∀ j, (r j : UnitAddCircle) = x j) :
    sDist x ≤ ∑ j, r j ^ 2 := by
  unfold sDist
  exact Finset.sum_le_sum fun j _ => by rw [← hr j]; exact sinSq_le_sq _

/-! ### The cover profile and its derivatives -/

/-- `σ(r) = (1 - cos 2πr)/(2π²)`. -/
noncomputable def sig (r : ℝ) : ℝ := (1 - Real.cos (2 * Real.pi * r)) / (2 * Real.pi ^ 2)

/-- `σ'(r) = sin(2πr)/π`. -/
noncomputable def sigD (r : ℝ) : ℝ := Real.sin (2 * Real.pi * r) / Real.pi

theorem hasDerivAt_sig (r : ℝ) : HasDerivAt sig (sigD r) r := by
  have h := (((hasDerivAt_id r).const_mul (2 * Real.pi)).cos.const_sub 1).div_const
    (2 * Real.pi ^ 2)
  convert h using 1
  · funext x; simp [sig]
  · simp only [sigD, id, mul_one]
    field_simp

theorem hasDerivAt_sigD (r : ℝ) : HasDerivAt sigD (2 * Real.cos (2 * Real.pi * r)) r := by
  have h := (((hasDerivAt_id r).const_mul (2 * Real.pi)).sin).div_const Real.pi
  convert h using 1
  · funext x; simp [sigD]
  · simp only [id, mul_one]
    field_simp

theorem contDiff_sig : ContDiff ℝ ∞ sig := by
  unfold sig; fun_prop

theorem sig_nonneg (r : ℝ) : 0 ≤ sig r := by
  rw [sig, ← sinSq_coe]; exact sinSq_nonneg _

theorem sigD_sq_le (r : ℝ) : sigD r ^ 2 ≤ 4 * sig r := by
  rw [sigD, sig, div_pow, div_le_iff₀ (by positivity)]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * r)
  have h2 := Real.neg_one_le_cos (2 * Real.pi * r)
  have h3 := Real.cos_le_one (2 * Real.pi * r)
  have hπ : 0 < Real.pi := Real.pi_pos
  have e : 4 * ((1 - Real.cos (2 * Real.pi * r)) / (2 * Real.pi ^ 2)) * Real.pi ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * r)) := by field_simp; ring
  rw [e]
  nlinarith

/-- `S` read on the one-particle cover. -/
noncomputable def sCov (y : Cover d 1) : ℝ := ∑ j, sig (y (0, j))

theorem sDist_coverProj (y : Cover d 1) : sDist (coverProj y 0) = sCov y := by
  unfold sDist sCov
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sinSq_coe _

theorem sCov_nonneg (y : Cover d 1) : 0 ≤ sCov y := Finset.sum_nonneg fun _ _ => sig_nonneg _

theorem comp_sDist_coverProj :
    (fun X : Config d 1 => sDist (X 0)) ∘ coverProj = sCov := funext sDist_coverProj

theorem sDist_eq_sCov (X : Config d 1) : sDist (X 0) = sCov (coverRep X) := by
  rw [← sDist_coverProj, Calculus.coverProj_coverRep]

theorem hasFDerivAt_sCov (y : Cover d 1) :
    HasFDerivAt sCov (∑ j, sigD (y (0, j)) •
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ)) y := by
  have h := HasFDerivAt.sum (u := Finset.univ) (A := fun j (y : Cover d 1) => sig (y (0, j)))
    (A' := fun j => sigD (y (0, j)) •
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ)) (x := y)
    fun j _ => (hasDerivAt_sig _).comp_hasFDerivAt y
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ).hasFDerivAt
  convert h using 1
  funext y
  simp [sCov]

theorem contDiff_sCov : ContDiff ℝ ∞ (sCov (d := d)) := by
  unfold sCov
  exact ContDiff.sum fun j _ => contDiff_sig.comp
    (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ).contDiff

theorem isSmoothTest_sDist : IsSmoothTest (fun X : Config d 1 => sDist (X 0)) := by
  unfold IsSmoothTest
  rw [comp_sDist_coverProj]
  exact contDiff_sCov

theorem single_apply_zero (c : Fin 1 × Fin d) (j : Fin d) :
    (EuclideanSpace.single c (1 : ℝ) : Cover d 1) (0, j) = if c.2 = j then 1 else 0 := by
  obtain ⟨i, k⟩ := c
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp only [PiLp.single_apply, Prod.ext_iff, true_and, eq_comm]

theorem fderiv_sCov_single (y : Cover d 1) (c : Fin 1 × Fin d) :
    fderiv ℝ sCov y (EuclideanSpace.single c 1) = sigD (y c) := by
  rw [(hasFDerivAt_sCov y).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, single_apply_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨i, k⟩ := c
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rfl

theorem sum_sq_fderiv_sCov_le (y : Cover d 1) :
    ∑ c, (fderiv ℝ sCov y (EuclideanSpace.single c 1)) ^ 2 ≤ 4 * sCov y := by
  simp only [fderiv_sCov_single, sCov, Finset.mul_sum, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton]
  exact Finset.sum_le_sum fun j _ => sigD_sq_le _

theorem laplacian_sCov (y : Cover d 1) :
    Laplacian.laplacian sCov y = 2 * d - 4 * Real.pi ^ 2 * sCov y := by
  rw [laplacian_eq_sum_fderiv]
  have hf : fderiv ℝ (sCov (d := d)) = fun y => ∑ j, sigD (y (0, j)) •
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ) :=
    funext fun y => (hasFDerivAt_sCov y).fderiv
  have h := HasFDerivAt.sum (u := Finset.univ)
    (A := fun j (y : Cover d 1) => sigD (y (0, j)) •
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ))
    (A' := fun j => ((2 * Real.cos (2 * Real.pi * y (0, j))) •
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ)) (x := y)
    fun j _ => ((hasDerivAt_sigD _).comp_hasFDerivAt y
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ).hasFDerivAt).smul_const
        (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ)
  have hf' : fderiv ℝ (fderiv ℝ (sCov (d := d))) y = ∑ j, ((2 * Real.cos (2 * Real.pi * y (0, j))) •
      (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ) := by
    rw [hf]
    convert h.fderiv using 2
    funext y
    simp
  rw [hf']
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    single_apply_zero, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp only [sCov, sig, Finset.mul_sum]
  rw [show (2 * (d : ℝ)) = ∑ _j : Fin d, (2 : ℝ) by simp; ring, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-! ### The ground-state bound with the field `b ∇S (S + δ)^{-p}` -/

theorem gs_alg {ι : Type*} [Fintype ι] (a g : ι → ℝ) {U w v s K b p : ℝ} (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv0 : 0 ≤ v) (hg : ∑ c, g c ^ 2 ≤ 4 * s) (hvs : v * s ≤ w)
    (hws : w * s ≤ K) :
    -b * ∑ c, (2 * U * a c * w + U ^ 2 * (-p * v * g c)) * g c ≤
      ∑ c, a c ^ 2 + (4 * b * p + 4 * b ^ 2 * K) * (U ^ 2 * w) := by
  set A := ∑ c, a c ^ 2
  set P := ∑ c, a c * g c
  set Gs := ∑ c, g c ^ 2
  have h0 : 0 ≤ ∑ c, (a c + b * U * w * g c) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have e1 : ∑ c, (a c + b * U * w * g c) ^ 2 = A + 2 * (b * U * w) * P + (b * U * w) ^ 2 * Gs := by
    simp only [A, P, Gs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∑ c, (2 * U * a c * w + U ^ 2 * (-p * v * g c)) * g c =
      2 * U * w * P - p * U ^ 2 * v * Gs := by
    simp only [P, Gs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e2]
  rw [e1] at h0
  have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
  have h1 : b * p * U ^ 2 * v * Gs ≤ b * p * U ^ 2 * v * (4 * s) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have h2 : b * p * U ^ 2 * (v * s) ≤ b * p * U ^ 2 * w :=
    mul_le_mul_of_nonneg_left hvs (by positivity)
  have h3 : (b * U * w) ^ 2 * Gs ≤ (b * U * w) ^ 2 * (4 * s) :=
    mul_le_mul_of_nonneg_left hg (sq_nonneg _)
  have h4 : b ^ 2 * U ^ 2 * w * (w * s) ≤ b ^ 2 * U ^ 2 * w * K :=
    mul_le_mul_of_nonneg_left hws (by positivity)
  nlinarith

theorem weight_form_delta {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hpd : 2 * p < d) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (u : Config d 1 → ℝ) (hu : IsSmoothTest u),
        ∫ X, u X ^ 2 * (sDist (X 0) + δ) ^ (-p) ∂configHaar d 1 ≤
          A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
            C * ∫ X, u X ^ 2 ∂configHaar d 1 := by
  set K : ℝ := ((d : ℝ) / Real.pi ^ 2 + 1) ^ (1 - p) with hKdef
  have hdπ : 0 ≤ (d : ℝ) / Real.pi ^ 2 := by positivity
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith) (by linarith)
  have hK0 : 0 < K := by linarith
  have hdp : 0 < (d : ℝ) - 2 * p := by linarith
  set b : ℝ := ((d : ℝ) - 2 * p) / (4 * K) with hbdef
  have hb : 0 < b := by positivity
  have hbK : 4 * b * K = (d : ℝ) - 2 * p := by rw [hbdef]; field_simp
  refine ⟨1 / (b * ((d : ℝ) - 2 * p)), 4 * Real.pi ^ 2 * K / ((d : ℝ) - 2 * p),
    by positivity, by positivity, ?_⟩
  intro δ hδ hδ1 u hu
  set u' := u ∘ coverProj with hu'
  have hus : ContDiff ℝ ∞ u' := hu
  have hpos : ∀ y : Cover d 1, 0 < sCov y + δ := fun y => by linarith [sCov_nonneg y]
  set w : Cover d 1 → ℝ := fun y => (sCov y + δ) ^ (-p) with hwdef
  have hws : ContDiff ℝ ∞ w :=
    (contDiff_sCov.add contDiff_const).rpow_const_of_ne fun y => (hpos y).ne'
  set Wc : Config d 1 → ℝ := fun X => u X ^ 2 * (sDist (X 0) + δ) ^ (-p) with hWcdef
  have hWcomp : Wc ∘ coverProj = fun y => u' y ^ 2 * w y := by
    funext y
    simp only [Function.comp, hWcdef, hwdef, hu', sDist_coverProj]
  have hWc : IsSmoothTest Wc := by
    unfold IsSmoothTest
    rw [hWcomp]
    exact (hus.pow 2).mul hws
  have hWX : ∀ X, Wc X = u' (coverRep X) ^ 2 * w (coverRep X) := fun X => by
    have h := congrFun hWcomp (coverRep X)
    simp only [Function.comp_apply, Calculus.coverProj_coverRep] at h
    exact h
  -- integration by parts against `S`
  have hI := integral_mul_covLap hWc (isSmoothTest_sDist (d := d))
  rw [hWcomp, comp_sDist_coverProj] at hI
  have hL : ∀ X : Config d 1, covLap (fun X : Config d 1 => sDist (X 0)) X =
      2 * d - 4 * Real.pi ^ 2 * sDist (X 0) := by
    intro X
    unfold covLap
    rw [comp_sDist_coverProj, laplacian_sCov, ← sDist_eq_sCov]
  -- the derivative of `u² w`
  have hD : ∀ (y : Cover d 1) (c : Fin 1 × Fin d),
      fderiv ℝ (fun y => u' y ^ 2 * w y) y (EuclideanSpace.single c 1) =
        2 * u' y * fderiv ℝ u' y (EuclideanSpace.single c 1) * w y +
          u' y ^ 2 * (-p * (sCov y + δ) ^ (-p - 1) * sigD (y c)) := by
    intro y c
    have hu1 : HasFDerivAt u' (fderiv ℝ u' y) y :=
      (hus.differentiable (by simp) y).hasFDerivAt
    have hs1 : HasFDerivAt (fun y => sCov y + δ) (fderiv ℝ sCov y) y :=
      ((contDiff_sCov.differentiable (by simp) y).hasFDerivAt).add_const δ
    have hw1 := hs1.rpow_const (p := -p) (Or.inl (hpos y).ne')
    have h : HasFDerivAt (fun y => u' y ^ 2 * w y) _ y := (hu1.pow 2).mul hw1
    rw [h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      fderiv_sCov_single]
    push_cast
    ring
  -- pointwise ground-state bound
  have hpt : ∀ X : Config d 1,
      -b * ∑ c, fderiv ℝ (fun y => u' y ^ 2 * w y) (coverRep X) (EuclideanSpace.single c 1) *
          fderiv ℝ sCov (coverRep X) (EuclideanSpace.single c 1) ≤
        ‖labeledGradient u hu X‖ ^ 2 + (4 * b * p + 4 * b ^ 2 * K) * Wc X := by
    intro X
    set y := coverRep X
    simp only [hD, fderiv_sCov_single]
    rw [labeledGradient, norm_sq_gradient_eq_sum, hWX X]
    have ht := hpos y
    set t := sCov y + δ with htdef
    have hsle : sCov y ≤ t := by linarith
    have hwv : (sCov y + δ) ^ (-p - 1) * t = w y := by
      rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
    have hv0 : 0 ≤ (sCov y + δ) ^ (-p - 1) := Real.rpow_nonneg ht.le _
    have hw0 : 0 ≤ w y := Real.rpow_nonneg ht.le _
    have hvs : (sCov y + δ) ^ (-p - 1) * sCov y ≤ w y := by
      rw [← hwv]; exact mul_le_mul_of_nonneg_left hsle hv0
    have htK : t ≤ (d : ℝ) / Real.pi ^ 2 + 1 := by
      have := sDist_le_const (coverProj y 0 : Torus d)
      rw [sDist_coverProj] at this
      linarith
    have hwsK : w y * sCov y ≤ K := by
      calc w y * sCov y ≤ w y * t := mul_le_mul_of_nonneg_left hsle hw0
        _ = t ^ (1 - p) := by
            rw [hwdef]
            simp only
            rw [← htdef, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one, mul_comm]
        _ ≤ K := Real.rpow_le_rpow ht.le htK (by linarith)
    have hg : ∑ c, sigD (y c) ^ 2 ≤ 4 * sCov y := by
      have := sum_sq_fderiv_sCov_le y
      simpa only [fderiv_sCov_single] using this
    exact gs_alg (fun c => fderiv ℝ u' y (EuclideanSpace.single c 1)) (fun c => sigD (y c))
      hb.le hp0.le hw0 hv0 hg hvs hwsK
  -- integrate
  have hcd : ∀ (F : Cover d 1 → ℝ), ContDiff ℝ ∞ F → ∀ c : Fin 1 × Fin d,
      Continuous fun y => fderiv ℝ F y (EuclideanSpace.single c 1) := fun F hF c =>
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint1 : Integrable (fun X : Config d 1 => ∑ c,
      fderiv ℝ (fun y => u' y ^ 2 * w y) (coverRep X) (EuclideanSpace.single c 1) *
        fderiv ℝ sCov (coverRep X) (EuclideanSpace.single c 1)) (configHaar d 1) :=
    LiftCont.integrable ⟨fun y => ∑ c, fderiv ℝ (fun y => u' y ^ 2 * w y) y
        (EuclideanSpace.single c 1) * fderiv ℝ sCov y (EuclideanSpace.single c 1),
      continuous_finsetSum _ fun c _ =>
        (hcd _ ((hus.pow 2).mul hws) c).mul (hcd _ contDiff_sCov c), fun _ => rfl⟩
  have hint2 : Integrable (fun X => ‖labeledGradient u hu X‖ ^ 2) (configHaar d 1) :=
    ((liftCont_norm_labeledGradient hu).pow 2).integrable
  have hint3 : Integrable Wc (configHaar d 1) := (liftCont_of_isSmoothTest hWc).integrable
  have hint23 : Integrable (fun X => ‖labeledGradient u hu X‖ ^ 2 +
      (4 * b * p + 4 * b ^ 2 * K) * Wc X) (configHaar d 1) := hint2.add (hint3.const_mul _)
  have hmono := integral_mono (hint1.const_mul (-b)) hint23 hpt
  rw [integral_const_mul, integral_add hint2 (hint3.const_mul _), integral_const_mul, ← neg_neg
    (∫ X, ∑ c, fderiv ℝ (fun y => u' y ^ 2 * w y) (coverRep X) (EuclideanSpace.single c 1) *
      fderiv ℝ sCov (coverRep X) (EuclideanSpace.single c 1) ∂configHaar d 1), ← hI] at hmono
  -- the Laplacian of `S`
  have bS : BddMeas (fun X : Config d 1 => sDist (X 0)) :=
    BddMeas.of_liftCont (liftCont_of_isSmoothTest isSmoothTest_sDist)
  have bW : BddMeas Wc := BddMeas.of_liftCont (liftCont_of_isSmoothTest hWc)
  have hlap : ∫ X, Wc X * covLap (fun X : Config d 1 => sDist (X 0)) X ∂configHaar d 1 =
      2 * d * ∫ X, Wc X ∂configHaar d 1 -
        4 * Real.pi ^ 2 * ∫ X, Wc X * sDist (X 0) ∂configHaar d 1 := by
    simp_rw [hL]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hint3.const_mul _)
      ((bW.mul bS).integrable.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
  have hJ : ∫ X, Wc X * sDist (X 0) ∂configHaar d 1 ≤ K * ∫ X, u X ^ 2 ∂configHaar d 1 := by
    rw [← integral_const_mul]
    refine integral_mono (bW.mul bS).integrable
      (((BddMeas.of_liftCont (liftCont_of_isSmoothTest hu)).pow 2).integrable.const_mul K) fun X => ?_
    simp only [hWcdef]
    have ht : 0 < sDist (X 0) + δ := by linarith [sDist_nonneg (X 0)]
    have h1 : (sDist (X 0) + δ) ^ (-p) * sDist (X 0) ≤ K := by
      calc (sDist (X 0) + δ) ^ (-p) * sDist (X 0) ≤ (sDist (X 0) + δ) ^ (-p) * (sDist (X 0) + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht.le _)
        _ = (sDist (X 0) + δ) ^ (1 - p) := by
            rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one, mul_comm]
        _ ≤ K := Real.rpow_le_rpow ht.le (by linarith [sDist_le_const (X 0)]) (by linarith)
    calc u X ^ 2 * (sDist (X 0) + δ) ^ (-p) * sDist (X 0) =
        u X ^ 2 * ((sDist (X 0) + δ) ^ (-p) * sDist (X 0)) := by ring
      _ ≤ u X ^ 2 * K := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = K * u X ^ 2 := by ring
  rw [hlap] at hmono
  set I := ∫ X, Wc X ∂configHaar d 1
  set J := ∫ X, Wc X * sDist (X 0) ∂configHaar d 1
  set E := ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1
  set Q := ∫ X, u X ^ 2 ∂configHaar d 1
  have hbd : 0 < b * ((d : ℝ) - 2 * p) := mul_pos hb hdp
  have key : b * ((d : ℝ) - 2 * p) * I ≤ E + 4 * Real.pi ^ 2 * b * K * Q := by
    have e : b * ((d : ℝ) - 2 * p) = 2 * d * b - (4 * b * p + 4 * b ^ 2 * K) := by
      rw [show 4 * b ^ 2 * K = b * (4 * b * K) by ring, hbK]; ring
    rw [e]
    have hJ' := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2 * b)
    nlinarith
  rw [show 1 / (b * ((d : ℝ) - 2 * p)) * E + 4 * Real.pi ^ 2 * K / ((d : ℝ) - 2 * p) * Q =
    (E + 4 * Real.pi ^ 2 * b * K * Q) / (b * ((d : ℝ) - 2 * p)) by field_simp,
    le_div_iff₀ hbd]
  linarith

theorem continuous_sinSq : Continuous sinSq := by
  unfold sinSq
  exact (continuous_const.sub (Complex.continuous_re.comp (fourier 1).continuous)).div_const _

theorem continuous_sDist : Continuous (sDist (d := d)) := by
  unfold sDist
  exact continuous_finsetSum _ fun j _ => continuous_sinSq.comp (continuous_apply j)

/-- **Weighted form bound** `∫ u² S^{-p} ≤ A ∫ |∇u|² + C ∫ u²` for `0 < p ≤ 1`, `2p < d`. -/
theorem weight_form {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hpd : 2 * p < d) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (u : Config d 1 → ℝ) (hu : IsSmoothTest u),
      Integrable (fun X => u X ^ 2 * sDist (X 0) ^ (-p)) (configHaar d 1) ∧
      ∫ X, u X ^ 2 * sDist (X 0) ^ (-p) ∂configHaar d 1 ≤
        A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
          C * ∫ X, u X ^ 2 ∂configHaar d 1 := by
  obtain ⟨A, C, hA, hC, h⟩ := weight_form_delta hp0 hp1 hpd
  refine ⟨A, C, hA, hC, fun u hu => ?_⟩
  set B := A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
    C * ∫ X, u X ^ 2 ∂configHaar d 1 with hB
  have hB0 : 0 ≤ B := add_nonneg
    (mul_nonneg hA (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _))
  have hum := measurable_of_isSmoothTest hu
  have hSm : Measurable fun X : Config d 1 => sDist (X 0) :=
    continuous_sDist.measurable.comp (measurable_pi_apply 0)
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδ1 : ∀ n, δ n ≤ 1 := fun n => by
    rw [hδ]; simp only
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set F : ℕ → Config d 1 → ℝ≥0∞ := fun n X =>
    ENNReal.ofReal (u X ^ 2 * (sDist (X 0) + δ n) ^ (-p)) with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ENNReal.measurable_ofReal.comp ((hum.pow_const 2).mul ((hSm.add_const _).pow_const _))
  have hFn : ∀ n, ∫⁻ X, F n X ∂configHaar d 1 ≤ ENNReal.ofReal B := by
    intro n
    have hint : Integrable (fun X => u X ^ 2 * (sDist (X 0) + δ n) ^ (-p)) (configHaar d 1) := by
      refine LiftCont.integrable ⟨fun y => (u ∘ coverProj) y ^ 2 * (sCov y + δ n) ^ (-p),
        (hu.continuous.pow 2).mul ((contDiff_sCov.continuous.add continuous_const).rpow_const
          fun y => Or.inl (ne_of_gt (by
            show 0 < sCov y + δ n
            linarith [sCov_nonneg y, hδ0 n]))), fun X => ?_⟩
      simp only [Function.comp_apply, Calculus.coverProj_coverRep, sDist_eq_sCov]
    rw [hF, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun X => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (by linarith [sDist_nonneg (X 0), hδ0 n]) _))]
    exact ENNReal.ofReal_le_ofReal (h (δ n) (hδ0 n) (hδ1 n) u hu)
  have hlim : ∀ X, ENNReal.ofReal (u X ^ 2 * sDist (X 0) ^ (-p)) ≤
      Filter.liminf (fun n => F n X) atTop := by
    intro X
    rcases (sDist_nonneg (X 0)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (neg_ne_zero.2 hp0.ne'), mul_zero, ENNReal.ofReal_zero]
      exact zero_le
    · have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n => u X ^ 2 * (sDist (X 0) + δ n) ^ (-p)) atTop
          (𝓝 (u X ^ 2 * sDist (X 0) ^ (-p))) := by
        have := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => sDist (X 0)) atTop
          (𝓝 (sDist (X 0)))).add ht).rpow_const
          (p := -p) (Or.inl (by rw [add_zero]; exact hpos.ne'))
        rw [add_zero] at this
        exact this.const_mul _
      exact ((ENNReal.tendsto_ofReal h1).liminf_eq).ge
  have hlin : ∫⁻ X, ENNReal.ofReal (u X ^ 2 * sDist (X 0) ^ (-p)) ∂configHaar d 1 ≤
      ENNReal.ofReal B :=
    calc ∫⁻ X, ENNReal.ofReal (u X ^ 2 * sDist (X 0) ^ (-p)) ∂configHaar d 1
        ≤ ∫⁻ X, Filter.liminf (fun n => F n X) atTop ∂configHaar d 1 := lintegral_mono hlim
      _ ≤ Filter.liminf (fun n => ∫⁻ X, F n X ∂configHaar d 1) atTop := lintegral_liminf_le hFm
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall hFn)
  have hnn : ∀ X, 0 ≤ u X ^ 2 * sDist (X 0) ^ (-p) := fun X =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sDist_nonneg _) _)
  have hgm : Measurable fun X => u X ^ 2 * sDist (X 0) ^ (-p) :=
    (hum.pow_const 2).mul (hSm.pow_const _)
  have hI : Integrable (fun X => u X ^ 2 * sDist (X 0) ^ (-p)) (configHaar d 1) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have e : ∀ X, ‖u X ^ 2 * sDist (X 0) ^ (-p)‖ₑ =
        ENNReal.ofReal (u X ^ 2 * sDist (X 0) ^ (-p)) := fun X => Real.enorm_eq_ofReal (hnn X)
    simp_rw [e]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hgm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hlin

/-! ### The compact Hardy inequality -/

theorem hardy (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Config d 1 → ℝ) (hu : IsSmoothTest u),
      Integrable (fun X => u X ^ 2 / ‖X 0‖ ^ 2) (configHaar d 1) ∧
      ∫ X, u X ^ 2 / ‖X 0‖ ^ 2 ∂configHaar d 1 ≤
        C * (∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
          ∫ X, u X ^ 2 ∂configHaar d 1) := by
  have hd' : (2 : ℝ) * 1 < d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨A, C, hA, hC, h⟩ := weight_form (d := d) one_pos le_rfl hd'
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨d * max A C, mul_nonneg hd0 (le_max_of_le_left hA), fun u hu => ?_⟩
  obtain ⟨hI, hle⟩ := h u hu
  have hpt : ∀ X : Config d 1, u X ^ 2 / ‖X 0‖ ^ 2 ≤ d * (u X ^ 2 * sDist (X 0) ^ (-1 : ℝ)) := by
    intro X
    by_cases hx : X 0 = 0
    · rw [hx, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      exact mul_nonneg hd0 (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sDist_nonneg _) _))
    · have hS := sDist_pos hx
      have hn : 0 < ‖X 0‖ := norm_pos_iff.2 hx
      rw [Real.rpow_neg_one, div_eq_mul_inv]
      have hle' : sDist (X 0) ≤ d * ‖X 0‖ ^ 2 := sDist_le_norm_sq (X 0)
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have : (‖X 0‖ ^ 2)⁻¹ ≤ d * (sDist (X 0))⁻¹ := by
        have h1 : sDist (X 0) / d ≤ ‖X 0‖ ^ 2 := by
          rw [div_le_iff₀ hdpos]; linarith
        have h2 := inv_anti₀ (div_pos hS hdpos) h1
        rwa [inv_div, div_eq_mul_inv] at h2
      calc u X ^ 2 * (‖X 0‖ ^ 2)⁻¹ ≤ u X ^ 2 * (d * (sDist (X 0))⁻¹) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = d * (u X ^ 2 * (sDist (X 0))⁻¹) := by ring
  have hum := measurable_of_isSmoothTest hu
  have hm : Measurable fun X : Config d 1 => u X ^ 2 / ‖X 0‖ ^ 2 :=
    (hum.pow_const 2).div ((measurable_pi_apply 0).norm.pow_const 2)
  have hInt : Integrable (fun X => u X ^ 2 / ‖X 0‖ ^ 2) (configHaar d 1) :=
    (hI.const_mul (d : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hpt X)
  refine ⟨hInt, ?_⟩
  have hE : 0 ≤ ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 :=
    integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ ∫ X, u X ^ 2 ∂configHaar d 1 := integral_nonneg fun _ => sq_nonneg _
  calc ∫ X, u X ^ 2 / ‖X 0‖ ^ 2 ∂configHaar d 1
      ≤ ∫ X, d * (u X ^ 2 * sDist (X 0) ^ (-1 : ℝ)) ∂configHaar d 1 :=
        integral_mono hInt (hI.const_mul _) hpt
    _ = d * ∫ X, u X ^ 2 * sDist (X 0) ^ (-1 : ℝ) ∂configHaar d 1 := integral_const_mul _ _
    _ ≤ d * (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
          C * ∫ X, u X ^ 2 ∂configHaar d 1) := mul_le_mul_of_nonneg_left hle hd0
    _ ≤ d * (max A C * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
          max A C * ∫ X, u X ^ 2 ∂configHaar d 1) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = d * max A C * (∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
          ∫ X, u X ^ 2 ∂configHaar d 1) := by ring

end UniformLSI.Lib.Regular

end
