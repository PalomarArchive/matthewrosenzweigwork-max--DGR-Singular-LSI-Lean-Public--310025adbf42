import RieszPoincare.Providers.WholeFTR.Relabel
import RieszPoincare.Providers.WholeFTR.Steps
import RieszPoincare.Providers.CubePoincare.Euclidean

set_option autoImplicit false

/-!
# `eq:bad#square-symmetrization`, regularized root, cutoff and normalization

Source L314–L330 (square symmetrization), L3341–L3343 and L85 (`eq:PI#core-closure`: spatial
cutoff, closed-form approximation by symmetric smooth compact tests, normalization).

For a smooth bounded `v` with bounded gradient and `E v² = 1`:
* `A(X) = (N!)⁻¹ ∑_π v(πX)²`, `W = √(ε + A)` (smooth, symmetric, `E W² = 1 + ε`,
  `|∇W|² ≤ (N!)⁻¹∑_π |∇(v∘π)|²`, so `ℰ(W) ≤ ℰ(v)` by permutation invariance);
* `χ_R(X) = φ(2 − |X|²/R²)` with `φ` the smooth transition: symmetric, `0 ≤ χ_R ≤ 1`, `χ_R = 1`
  on `|X| ≤ R`, compactly supported, `|∇χ_R| ≤ C` uniformly for `R ≥ 1`;
* `g_R = χ_R W / ‖χ_R W‖`; dominated convergence as `R → ∞` gives `E[(χ_R W)²] → 1 + ε` and
  `ℰ(χ_R W) → ℰ(W)`, whence the bounds of `SymmetrizedCutoffStmt`.

The square-symmetrization calculation follows the audited torus provider
`frozen/torus/.../SmoothCase/Symmetrize.lean`, re-proved here on the Euclidean carrier.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain

variable {d N : ℕ}

theorem continuous_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradient f) := by
  have h := hf.continuous_fderiv (by simp)
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp h

theorem norm_gradient_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

/-! ### The symmetrized square and its regularized root -/

/-- `N!` as a real number. -/
noncomputable def nPerm (N : ℕ) : ℝ := (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

theorem nPerm_pos : 0 < nPerm N := by
  unfold nPerm; exact_mod_cast Fintype.card_pos

/-- `A(X) = (N!)⁻¹ ∑_π v(πX)²`. -/
noncomputable def symSq (v : ParticleConfig d N → ℝ) (X : ParticleConfig d N) : ℝ :=
  (nPerm N)⁻¹ * ∑ σ : Equiv.Perm (Fin N), v (relabel σ X) ^ 2

theorem symSq_nonneg (v : ParticleConfig d N → ℝ) (X : ParticleConfig d N) : 0 ≤ symSq v X :=
  mul_nonneg (inv_nonneg.mpr nPerm_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem symSq_relabel (v : ParticleConfig d N → ℝ) (τ : Equiv.Perm (Fin N))
    (X : ParticleConfig d N) : symSq v (relabel τ X) = symSq v X := by
  unfold symSq
  congr 1
  simp_rw [relabel_relabel]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => v (relabel σ X) ^ 2)

theorem symSq_le {v : ParticleConfig d N → ℝ} {Bv : ℝ} (hBv : ∀ X, |v X| ≤ Bv)
    (X : ParticleConfig d N) : symSq v X ≤ Bv ^ 2 := by
  unfold symSq
  have h : ∀ σ : Equiv.Perm (Fin N), v (relabel σ X) ^ 2 ≤ Bv ^ 2 := fun σ =>
    sq_le_sq' (neg_le_of_abs_le (hBv _)) (le_of_abs_le (hBv _))
  calc (nPerm N)⁻¹ * ∑ σ : Equiv.Perm (Fin N), v (relabel σ X) ^ 2
      ≤ (nPerm N)⁻¹ * ∑ _σ : Equiv.Perm (Fin N), Bv ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h σ)
          (inv_nonneg.mpr nPerm_pos.le)
    _ = Bv ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        unfold nPerm
        rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne'), one_mul]

theorem contDiff_symSq {v : ParticleConfig d N → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (symSq v) :=
  contDiff_const.mul (ContDiff.sum fun σ _ => (contDiff_comp_relabel hv σ).pow 2)

/-- `W(X) = √(ε + A(X))`. -/
noncomputable def rootSq (ε : ℝ) (v : ParticleConfig d N → ℝ) (X : ParticleConfig d N) : ℝ :=
  Real.sqrt (ε + symSq v X)

theorem contDiff_rootSq {ε : ℝ} (hε : 0 < ε) {v : ParticleConfig d N → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (rootSq ε v) :=
  (contDiff_const.add (contDiff_symSq hv)).sqrt fun X =>
    (add_pos_of_pos_of_nonneg hε (symSq_nonneg v X)).ne'

theorem rootSq_sq {ε : ℝ} (hε : 0 ≤ ε) (v : ParticleConfig d N → ℝ) (X : ParticleConfig d N) :
    rootSq ε v X ^ 2 = ε + symSq v X :=
  Real.sq_sqrt (add_nonneg hε (symSq_nonneg v X))

theorem rootSq_relabel (ε : ℝ) (v : ParticleConfig d N → ℝ) (τ : Equiv.Perm (Fin N))
    (X : ParticleConfig d N) : rootSq ε v (relabel τ X) = rootSq ε v X := by
  rw [rootSq, rootSq, symSq_relabel]

/-- Cauchy–Schwarz step of L322–L326, for one direction. -/
theorem root_dir_bound {ι : Type*} [Fintype ι] [Nonempty ι] (a g : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ((1 / (2 * Real.sqrt (ε + (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i ^ 2))) *
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (2 * a i) * g i)) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, g i ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := by simp [n, Fintype.card_pos]
  set Q := ∑ i, a i ^ 2
  set G := ∑ i, g i ^ 2
  set S := ∑ i, a i * g i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hCS : S ^ 2 ≤ Q * G := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2S : ∑ i, (2 * a i) * g i = 2 * S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2S]
  set A := n⁻¹ * Q
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hn.le) hQ
  have hεA : 0 < ε + A := by linarith
  have hsq : Real.sqrt (ε + A) ^ 2 = ε + A := Real.sq_sqrt hεA.le
  have hs0 : 0 < Real.sqrt (ε + A) := Real.sqrt_pos.mpr hεA
  have lhs : ((1 / (2 * Real.sqrt (ε + A))) * (n⁻¹ * (2 * S))) ^ 2 =
      n⁻¹ ^ 2 * S ^ 2 / (ε + A) := by
    simp only [mul_pow, div_pow, hsq]
    field_simp
  rw [lhs, div_le_iff₀ hεA]
  have hk : n⁻¹ ^ 2 * S ^ 2 ≤ n⁻¹ * A * G := by
    have : n⁻¹ ^ 2 * S ^ 2 ≤ n⁻¹ ^ 2 * (Q * G) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    calc _ ≤ n⁻¹ ^ 2 * (Q * G) := this
      _ = n⁻¹ * A * G := by simp only [A]; ring
  have hk2 : n⁻¹ * A * G ≤ n⁻¹ * (ε + A) * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (inv_nonneg.mpr hn.le)) hG
  calc n⁻¹ ^ 2 * S ^ 2 ≤ n⁻¹ * (ε + A) * G := hk.trans hk2
    _ = n⁻¹ * G * (ε + A) := by ring

/-- **Gradient bound** (L322–L326): `|∇W|² ≤ (N!)⁻¹ ∑_π |∇v(πX)|²`. -/
theorem norm_gradient_rootSq_sq_le {ε : ℝ} (hε : 0 < ε) {v : ParticleConfig d N → ℝ}
    (hv : ContDiff ℝ ∞ v) (X : ParticleConfig d N) :
    ‖gradient (rootSq ε v) X‖ ^ 2 ≤
      (nPerm N)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ‖gradient v (relabel σ X)‖ ^ 2 := by
  classical
  set n : ℝ := nPerm N
  set Vσ : Equiv.Perm (Fin N) → ParticleConfig d N → ℝ := fun σ Y => v (relabel σ Y)
  have hV : ∀ σ, ContDiff ℝ ∞ (Vσ σ) := fun σ => contDiff_comp_relabel hv σ
  have hVd : ∀ σ, HasFDerivAt (Vσ σ) (fderiv ℝ (Vσ σ) X) X :=
    fun σ => ((hV σ).differentiable (by simp) X).hasFDerivAt
  set H : ParticleConfig d N → ℝ := fun Y => ε + n⁻¹ * ∑ σ, Vσ σ Y ^ 2
  have hHpos : 0 < H X := add_pos_of_pos_of_nonneg hε
    (mul_nonneg (inv_nonneg.mpr nPerm_pos.le) (Finset.sum_nonneg fun σ _ => sq_nonneg _))
  have hsq : ∀ σ, HasFDerivAt (fun Y => Vσ σ Y ^ 2)
      ((2 * Vσ σ X) • fderiv ℝ (Vσ σ) X) X := fun σ => by
    have h := (hVd σ).mul (hVd σ)
    have e1 : (fun Y => Vσ σ Y ^ 2) = fun Y => Vσ σ Y * Vσ σ Y := by funext Y; ring
    rw [e1]
    refine h.congr_fderiv ?_
    rw [two_mul, add_smul]
  have hH : HasFDerivAt H (n⁻¹ • ∑ σ, (2 * Vσ σ X) • fderiv ℝ (Vσ σ) X) X := by
    have h1 := ((HasFDerivAt.sum (u := Finset.univ) fun σ _ => hsq σ).const_mul n⁻¹).const_add ε
    simp only [Finset.sum_apply] at h1
    exact h1
  have hF : HasFDerivAt (fun Y => Real.sqrt (H Y))
      ((1 / (2 * Real.sqrt (H X))) • (n⁻¹ • ∑ σ, (2 * Vσ σ X) • fderiv ℝ (Vσ σ) X)) X :=
    hH.sqrt hHpos.ne'
  have hFeq : rootSq ε v = fun Y => Real.sqrt (H Y) := rfl
  have hdir : ∀ e, (fderiv ℝ (rootSq ε v) X e) ^ 2 ≤
      n⁻¹ * ∑ σ, (fderiv ℝ (Vσ σ) X e) ^ 2 := by
    intro e
    rw [hFeq, hF.fderiv]
    have hb := root_dir_bound (ι := Equiv.Perm (Fin N)) (fun σ => Vσ σ X)
      (fun σ => fderiv ℝ (Vσ σ) X e) hε
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      smul_eq_mul]
    convert hb using 2 <;> simp only [H, n, nPerm]
  rw [CubePoincare.norm_gradient_sq]
  have hR : ∀ σ, ‖gradient v (relabel σ X)‖ ^ 2 = ‖gradient (Vσ σ) X‖ ^ 2 := fun σ => by
    rw [norm_gradient_comp_relabel hv σ X]
  simp_rw [hR, CubePoincare.norm_gradient_sq]
  calc ∑ ij : Fin N × Fin d, (fderiv ℝ (rootSq ε v) X (EuclideanSpace.single ij 1)) ^ 2
      ≤ ∑ ij : Fin N × Fin d, n⁻¹ * ∑ σ, (fderiv ℝ (Vσ σ) X
          (EuclideanSpace.single ij 1)) ^ 2 := Finset.sum_le_sum fun ij _ => hdir _
    _ = n⁻¹ * ∑ σ, ∑ ij : Fin N × Fin d, (fderiv ℝ (Vσ σ) X
          (EuclideanSpace.single ij 1)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-! ### The spatial cutoff -/

/-- `χ_R(X) = φ(2 − |X|²/R²)`, `φ` the smooth transition. -/
noncomputable def cutoff (R : ℝ) (X : ParticleConfig d N) : ℝ :=
  Real.smoothTransition (2 - ‖X‖ ^ 2 * (R ^ 2)⁻¹)

theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ ∞ (cutoff (d := d) (N := N) R) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).mul contDiff_const))

theorem cutoff_nonneg (R : ℝ) (X : ParticleConfig d N) : 0 ≤ cutoff R X :=
  Real.smoothTransition.nonneg _

theorem cutoff_le_one (R : ℝ) (X : ParticleConfig d N) : cutoff R X ≤ 1 :=
  Real.smoothTransition.le_one _

theorem cutoff_relabel (R : ℝ) (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N) :
    cutoff R (relabel σ X) = cutoff R X := by
  rw [cutoff, cutoff, norm_relabel]

theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {X : ParticleConfig d N} (h : ‖X‖ ≤ R) :
    cutoff R X = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖X‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have : ‖X‖ ^ 2 * (R ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  linarith

theorem cutoff_eq_zero {R : ℝ} (hR : 0 < R) {X : ParticleConfig d N} (h : 2 * R ≤ ‖X‖) :
    cutoff R X = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h4 : (2 * R) ^ 2 ≤ ‖X‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have : 2 ≤ ‖X‖ ^ 2 * (R ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith
  linarith

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoff (d := d) (N := N) R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ParticleConfig d N) (2 * R)) fun X hX => by
    refine cutoff_eq_zero hR ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hX
    exact hX.le

/-- Uniform gradient bound for the cutoffs, `R ≥ 1`. -/
theorem exists_norm_gradient_cutoff_le :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ R : ℝ, 1 ≤ R → ∀ X : ParticleConfig d N,
      ‖gradient (cutoff R) X‖ ≤ Cc := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨4 * max D 0, by positivity, fun R hR X => ?_⟩
  have hR0 : 0 < R := by linarith
  rw [norm_gradient_eq_norm_fderiv]
  by_cases hX : 2 * R < ‖X‖
  · have hev : cutoff (d := d) (N := N) R =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hX] with Y hY
      exact cutoff_eq_zero hR0 (le_of_lt hY)
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  · push Not at hX
    set t : ℝ := 2 - ‖X‖ ^ 2 * (R ^ 2)⁻¹
    have hin : HasFDerivAt (fun Y : ParticleConfig d N => 2 - ‖Y‖ ^ 2 * (R ^ 2)⁻¹)
        (-((R ^ 2)⁻¹ • (2 • innerSL ℝ X))) X :=
      (((hasStrictFDerivAt_norm_sq X).hasFDerivAt).mul_const (R ^ 2)⁻¹).const_sub 2
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) t).hasDerivAt
    have hc := hst.comp_hasFDerivAt X hin
    have he : cutoff (d := d) (N := N) R =
        Real.smoothTransition ∘ fun Y : ParticleConfig d N => 2 - ‖Y‖ ^ 2 * (R ^ 2)⁻¹ := rfl
    rw [he, hc.fderiv, norm_smul, norm_neg, norm_smul, RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul,
      innerSL_apply_norm]
    have ht : t ∈ Set.Icc (-2 : ℝ) 2 := by
      have h0 : 0 ≤ ‖X‖ ^ 2 * (R ^ 2)⁻¹ := by positivity
      have h4 : ‖X‖ ^ 2 * (R ^ 2)⁻¹ ≤ 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg X]
      constructor <;> linarith
    have hDt := (hD t ht).trans (le_max_left D 0)
    have hR2 : ‖(R ^ 2)⁻¹‖ = (R ^ 2)⁻¹ := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hR2, Nat.cast_ofNat]
    have hb : (R ^ 2)⁻¹ * (2 * ‖X‖) ≤ 4 := by
      rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖deriv Real.smoothTransition t‖ * ((R ^ 2)⁻¹ * (2 * ‖X‖))
        ≤ max D 0 * 4 :=
          mul_le_mul hDt hb (by positivity) (le_max_right _ _)
      _ = 4 * max D 0 := by ring

/-! ### The cut-off root -/

/-- `χ_R W`. -/
noncomputable def cutRoot (R ε : ℝ) (v : ParticleConfig d N → ℝ) (X : ParticleConfig d N) : ℝ :=
  cutoff R X * rootSq ε v X

theorem contDiff_cutRoot (R : ℝ) {ε : ℝ} (hε : 0 < ε) {v : ParticleConfig d N → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (cutRoot R ε v) :=
  (contDiff_cutoff R).mul (contDiff_rootSq hε hv)

theorem hasCompactSupport_cutRoot {R : ℝ} (hR : 0 < R) (ε : ℝ) (v : ParticleConfig d N → ℝ) :
    HasCompactSupport (cutRoot R ε v) :=
  (hasCompactSupport_cutoff hR).mul_right

theorem cutRoot_eventuallyEq {R : ℝ} (hR : 0 < R) (ε : ℝ) (v : ParticleConfig d N → ℝ)
    {X : ParticleConfig d N} (hX : ‖X‖ < R) : cutRoot R ε v =ᶠ[𝓝 X] rootSq ε v := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hX] with Y hY
  simp only [cutRoot, cutoff_eq_one hR (le_of_lt hY), one_mul]

theorem norm_gradient_cutRoot_le {R : ℝ} {ε : ℝ} (hε : 0 < ε) {v : ParticleConfig d N → ℝ}
    (hv : ContDiff ℝ ∞ v) (X : ParticleConfig d N) :
    ‖gradient (cutRoot R ε v) X‖ ≤
      ‖gradient (rootSq ε v) X‖ + rootSq ε v X * ‖gradient (cutoff R) X‖ := by
  have hc := ((contDiff_cutoff (d := d) (N := N) R).differentiable (by simp) X)
  have hw := ((contDiff_rootSq hε hv).differentiable (by simp) X)
  rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv,
    norm_gradient_eq_norm_fderiv]
  have e : cutRoot R ε v = fun Y => cutoff R Y * rootSq ε v Y := rfl
  rw [e, show (fun Y => cutoff R Y * rootSq ε v Y) = cutoff R * rootSq ε v from rfl,
    fderiv_mul hc hw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (cutoff_nonneg R X),
    abs_of_nonneg (show 0 ≤ rootSq ε v X from Real.sqrt_nonneg _)]
  have h1 : cutoff R X * ‖fderiv ℝ (rootSq ε v) X‖ ≤ ‖fderiv ℝ (rootSq ε v) X‖ := by
    have := cutoff_le_one R X
    nlinarith [norm_nonneg (fderiv ℝ (rootSq ε v) X), cutoff_nonneg R X]
  linarith

end RieszPoincare.Providers.WholeFTR
