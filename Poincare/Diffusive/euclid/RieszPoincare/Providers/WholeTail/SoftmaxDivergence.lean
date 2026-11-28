import RieszPoincare.Providers.WholeTail.OutwardDriftBounds
import RieszPoincare.Providers.EuclidIBP.Corollaries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# `prop:whole-tail#outward-drift-ibp` — the divergence of the softmax field

Source L2184–L2186: `div Y = ∑ᵢ [pᵢ ΔRᵢ + a pᵢ(1−pᵢ)|∇Rᵢ|²] ≤ d + a`.
We compute each diagonal partial derivative exactly,
`∂_{ik} Y_{ik} = a pᵢ(1−pᵢ)(x_{ik}/Rᵢ)² + pᵢ(1/Rᵢ − x_{ik}²/Rᵢ³)`,
and deduce `div Y ≤ d + a` for `a ≥ 0`.
-/

open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail

variable {d N : ℕ}

lemma particlePosition_add_smul (X e : ParticleConfig d N) (t : ℝ) (j : Fin N) :
    ParticlePosition (X + t • e) j = ParticlePosition X j + t • ParticlePosition e j := by
  ext k; simp [ParticlePosition]

lemma hasDerivAt_radius_line (X e : ParticleConfig d N) (j : Fin N) :
    HasDerivAt (fun t : ℝ => radii (X + t • e) j)
      ⟪(bracket (ParticlePosition X j))⁻¹ • ParticlePosition X j, ParticlePosition e j⟫ 0 := by
  have hl : HasDerivAt (fun t : ℝ => ParticlePosition X j + t • ParticlePosition e j)
      (ParticlePosition e j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ParticlePosition e j)).const_add
      (ParticlePosition X j)
  have hg := (hasGradientAt_bracket (ParticlePosition X j)).hasFDerivAt
  have h := hg.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  simp only [InnerProductSpace.toDual_apply_apply] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [radii, particlePosition_add_smul]

/-- Directional derivative along a line. -/
lemma hasDerivAt_line_of_differentiableAt {F : ParticleConfig d N → ℝ} {X : ParticleConfig d N}
    (hF : DifferentiableAt ℝ F X) (e : ParticleConfig d N) :
    HasDerivAt (fun t : ℝ => F (X + t • e)) (fderiv ℝ F X e) 0 := by
  have hl : HasDerivAt (fun t : ℝ => X + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add X
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- Exact diagonal partial derivative of the softmax field. -/
theorem partial_softmaxField (hN : 0 < N) (a : ℝ) (X : ParticleConfig d N) (i : Fin N)
    (k : Fin d) :
    (fderiv ℝ (softmaxField (d := d) (N := N) a) X (EuclideanSpace.single (i, k) 1)) (i, k)
      = a * softmaxWeight a (radii X) i * (1 - softmaxWeight a (radii X) i) *
          (X (i, k) / radii X i) ^ 2
        + softmaxWeight a (radii X) i * (1 / radii X i - X (i, k) ^ 2 / radii X i ^ 3) := by
  set e : ParticleConfig d N := EuclideanSpace.single (i, k) 1 with he
  have hY : DifferentiableAt ℝ (softmaxField (d := d) (N := N) a) X :=
    ((contDiff_softmaxField hN a).differentiable (by simp)) X
  -- component
  have hcomp : (fderiv ℝ (softmaxField (d := d) (N := N) a) X e) (i, k)
      = fderiv ℝ (fun X => softmaxField (d := d) (N := N) a X (i, k)) X e := by
    have h : HasFDerivAt (fun X => softmaxField (d := d) (N := N) a X (i, k)) _ X :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (softmaxField a X) (i, k)).comp X hY.hasFDerivAt
    rw [h.fderiv]; rfl
  have hFd : DifferentiableAt ℝ (fun X => softmaxField (d := d) (N := N) a X (i, k)) X :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (softmaxField a X) (i, k)).comp X
      hY.hasFDerivAt).differentiableAt
  rw [hcomp]
  have hline := hasDerivAt_line_of_differentiableAt hFd e
  -- explicit 1D derivative
  have hej : ∀ j, ParticlePosition e j = if j = i then EuclideanSpace.single k 1 else 0 :=
    fun j => RieszPoincare.EuclidIBP.particlePosition_single i k j
  set ρ : Fin N → ℝ := fun j =>
    ⟪(bracket (ParticlePosition X j))⁻¹ • ParticlePosition X j, ParticlePosition e j⟫ with hρ
  have hρj : ∀ j, ρ j = if j = i then X (i, k) / radii X i else 0 := by
    intro j
    simp only [hρ, hej]
    split_ifs with h
    · subst h
      simp [EuclideanSpace.inner_single_right, ParticlePosition, radii, div_eq_inv_mul]
    · simp
  have hR : ∀ j, HasDerivAt (fun t : ℝ => radii (X + t • e) j) (ρ j) 0 :=
    fun j => hasDerivAt_radius_line X e j
  have hE : ∀ j, HasDerivAt (fun t : ℝ => Real.exp (a * radii (X + t • e) j))
      (Real.exp (a * radii X j) * (a * ρ j)) 0 := by
    intro j
    have := ((hR j).const_mul a).exp
    simpa using this
  have hW : HasDerivAt (fun t : ℝ => softmaxNorm a (radii (X + t • e)))
      (∑ j, Real.exp (a * radii X j) * (a * ρ j)) 0 := by
    unfold softmaxNorm
    exact HasDerivAt.fun_sum fun j _ => hE j
  have hWpos := softmaxNorm_pos hN a (radii X)
  have hp : HasDerivAt (fun t : ℝ => softmaxWeight a (radii (X + t • e)) i)
      ((Real.exp (a * radii X i) * (a * ρ i) * softmaxNorm a (radii X)
        - Real.exp (a * radii X i) * ∑ j, Real.exp (a * radii X j) * (a * ρ j))
        / softmaxNorm a (radii X) ^ 2) 0 := by
    have := (hE i).fun_div hW (by simpa using hWpos.ne')
    simp only [zero_smul, add_zero] at this
    exact this
  have hx : HasDerivAt (fun t : ℝ => (X + t • e) (i, k)) 1 0 := by
    have : (fun t : ℝ => (X + t • e) (i, k)) = fun t => X (i, k) + t := by
      funext t; simp [he]
    rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (X (i, k))
  have hRi := hR i
  have hRpos := bracket_pos (ParticlePosition X i)
  have hq : HasDerivAt (fun t : ℝ => (X + t • e) (i, k) / radii (X + t • e) i)
      ((1 * radii X i - X (i, k) * ρ i) / radii X i ^ 2) 0 := by
    have := hx.fun_div hRi (by simpa [radii] using hRpos.ne')
    simp only [zero_smul, add_zero] at this
    exact this
  have hF := hp.fun_mul hq
  simp only [zero_smul, add_zero] at hF
  have hFeq : (fun t : ℝ => softmaxField (d := d) (N := N) a (X + t • e) (i, k))
      = fun t => softmaxWeight a (radii (X + t • e)) i *
          ((X + t • e) (i, k) / radii (X + t • e) i) := by
    funext t; rw [softmaxField_apply]; rfl
  rw [← hFeq] at hF
  rw [hline.unique hF]
  -- simplify
  have hsum : ∑ j, Real.exp (a * radii X j) * (a * ρ j)
      = Real.exp (a * radii X i) * (a * (X (i, k) / radii X i)) := by
    simp_rw [hρj]
    simp
  rw [hsum, hρj i, if_pos rfl]
  have hpi : softmaxWeight a (radii X) i = Real.exp (a * radii X i) / softmaxNorm a (radii X) := rfl
  rw [hpi]
  have hRne : radii X i ≠ 0 := hRpos.ne'
  field_simp

/-- **`div Y ≤ d + a`** for `a ≥ 0` (source L2184–L2186). -/
theorem div_softmaxField_le (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a) (X : ParticleConfig d N) :
    ∑ ik, (fderiv ℝ (softmaxField (d := d) (N := N) a) X (EuclideanSpace.single ik 1)) ik
      ≤ d + a := by
  rw [Fintype.sum_prod_type]
  simp_rw [partial_softmaxField hN a X]
  have hterm : ∀ i : Fin N,
      ∑ k : Fin d, (a * softmaxWeight a (radii X) i * (1 - softmaxWeight a (radii X) i) *
          (X (i, k) / radii X i) ^ 2
        + softmaxWeight a (radii X) i * (1 / radii X i - X (i, k) ^ 2 / radii X i ^ 3))
      ≤ (d + a) * softmaxWeight a (radii X) i := by
    intro i
    set p := softmaxWeight a (radii X) i
    set R := radii X i
    have hp := softmaxWeight_pos hN a (radii X) i
    have hp1 : p ≤ 1 := by
      rw [← sum_softmaxWeight hN a (radii X)]
      exact Finset.single_le_sum (fun j _ => (softmaxWeight_pos hN a _ j).le) (Finset.mem_univ i)
    have hR1 : 1 ≤ R := one_le_bracket _
    have hR0 : 0 < R := by linarith
    have hxs : ∑ k : Fin d, X (i, k) ^ 2 = ‖ParticlePosition X i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [ParticlePosition]
    have hxR : ‖ParticlePosition X i‖ ^ 2 ≤ R ^ 2 := by
      have := bracket_sq (ParticlePosition X i)
      simp only [R, radii]; linarith
    calc ∑ k : Fin d, (a * p * (1 - p) * (X (i, k) / R) ^ 2 + p * (1 / R - X (i, k) ^ 2 / R ^ 3))
        ≤ ∑ k : Fin d, (a * p * (X (i, k) ^ 2 / R ^ 2) + p * 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : a * p * (1 - p) * (X (i, k) / R) ^ 2 ≤ a * p * (X (i, k) ^ 2 / R ^ 2) := by
            rw [div_pow]
            have : 0 ≤ a * p * (X (i, k) ^ 2 / R ^ 2) := by positivity
            nlinarith
          have h2 : 1 / R - X (i, k) ^ 2 / R ^ 3 ≤ 1 := by
            have : 0 ≤ X (i, k) ^ 2 / R ^ 3 := by positivity
            have : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR1
            linarith
          nlinarith
      _ = a * p * (‖ParticlePosition X i‖ ^ 2 / R ^ 2) + d * p := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hxs]
          simp [mul_comm]
      _ ≤ a * p * 1 + d * p := by
          gcongr
          rw [div_le_one (by positivity)]; exact hxR
      _ = (d + a) * p := by ring
  calc ∑ i, ∑ k : Fin d, (a * softmaxWeight a (radii X) i * (1 - softmaxWeight a (radii X) i) *
          (X (i, k) / radii X i) ^ 2
        + softmaxWeight a (radii X) i * (1 / radii X i - X (i, k) ^ 2 / radii X i ^ 3))
      ≤ ∑ i, (d + a) * softmaxWeight a (radii X) i := Finset.sum_le_sum fun i _ => hterm i
    _ = d + a := by rw [← Finset.mul_sum, sum_softmaxWeight hN, mul_one]

end RieszPoincare.WholeTail
