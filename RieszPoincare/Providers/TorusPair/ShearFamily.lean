module

public import RieszPoincare.Providers.TorusPair.CommonDeformation

@[expose] public section

/-!
# Sine–cosine shear fields (`sec:pair#shear-family`, manuscript L388–L397)

For `k ∈ ℤ^d ∖ 0`, `w ≥ 0` and `e ⊥ k`, the fields
`v = √w e sin(2π k·x)` and `√w e cos(2π k·x)` on `𝕋^d` are divergence-free, satisfy
`(v·∇)v = 0`, and the pair has covariance `w e⊗e`; summing over an orthonormal basis of
`k^⊥` gives `w P_k`, `P_k = I - k̂⊗k̂` (stated as quadratic forms).
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.TorusPair

open RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel RieszPoincareDraft

variable {d : ℕ}

/-- An integer frequency as a vector of `ℝ^d`. -/
def freqVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => (k j : ℝ))

/-- The lifted shear profile `z ↦ (c F(2π k·z)) e`. -/
noncomputable def shearLift (F : ℝ → ℝ) (c : ℝ) (k e : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (c * F (2 * π * inner ℝ k z)) • e

/-- Sine shear `√w e sin(2π k·x)` on the torus. -/
noncomputable def shearSin (k : Fin d → ℤ) (e : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  shearLift Real.sin (√w) (freqVec k) e (torusRep d x)

/-- Cosine shear `√w e cos(2π k·x)` on the torus. -/
noncomputable def shearCos (k : Fin d → ℤ) (e : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  shearLift Real.cos (√w) (freqVec k) e (torusRep d x)

lemma exists_int_sub_torusRep (z : EuclideanSpace ℝ (Fin d)) :
    ∃ n : Fin d → ℤ, ∀ j, z j - torusRep d (torusProj d z) j = n j := by
  have h := torusProj_torusRep d (torusProj d z)
  have hj : ∀ j, ((z j - torusRep d (torusProj d z) j : ℝ) : UnitAddCircle) = 0 := fun j => by
    rw [AddCircle.coe_sub]
    have := congrFun h j
    simp only [torusProj] at this
    rw [this, sub_self]
  choose n hn using fun j => (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 (hj j)
  exact ⟨n, fun j => by rw [← hn j]; simp⟩

lemma inner_freqVec_int (k n : Fin d → ℤ) :
    inner ℝ (freqVec k) (WithLp.toLp 2 (fun j => (n j : ℝ)) : EuclideanSpace ℝ (Fin d)) =
      ((∑ j, k j * n j : ℤ) : ℝ) := by
  simp [freqVec, PiLp.inner_apply, mul_comm]

lemma periodic_profile {F : ℝ → ℝ} (hF : ∀ (t : ℝ) (m : ℤ), F (t - m * (2 * π)) = F t)
    (k : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    F (2 * π * inner ℝ (freqVec k) (torusRep d (torusProj d z))) =
      F (2 * π * inner ℝ (freqVec k) z) := by
  obtain ⟨n, hn⟩ := exists_int_sub_torusRep (d := d) z
  have hrep : torusRep d (torusProj d z) = z - WithLp.toLp 2 (fun j => (n j : ℝ)) := by
    ext j; simp [← hn j]
  rw [hrep, inner_sub_right, inner_freqVec_int]
  rw [show 2 * π * (inner ℝ (freqVec k) z - ((∑ j, k j * n j : ℤ) : ℝ)) =
      2 * π * inner ℝ (freqVec k) z - ((∑ j, k j * n j : ℤ) : ℝ) * (2 * π) by ring]
  exact hF _ _

lemma shearSin_lift (k : Fin d → ℤ) (e : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    shearSin k e w (torusProj d z) = shearLift Real.sin (√w) (freqVec k) e z := by
  simp only [shearSin, shearLift, periodic_profile Real.sin_sub_int_mul_two_pi]

lemma shearCos_lift (k : Fin d → ℤ) (e : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    shearCos k e w (torusProj d z) = shearLift Real.cos (√w) (freqVec k) e z := by
  simp only [shearCos, shearLift, periodic_profile Real.cos_sub_int_mul_two_pi]

lemma hasFDerivAt_shearLift {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (c : ℝ)
    (k e y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (shearLift F c k e)
      ((c • (F' (2 * π * inner ℝ k y) • ((2 * π) • innerSL ℝ k))).smulRight e) y := by
  have h1 : HasFDerivAt (fun z => 2 * π * inner ℝ k z) ((2 * π) • innerSL ℝ k) y :=
    (innerSL ℝ k).hasFDerivAt.const_mul (2 * π)
  have h2 := ((hF _).comp_hasFDerivAt y h1).const_mul c
  exact h2.smul_const e

lemma fderiv_shearLift_apply {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (c : ℝ)
    (k e y u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (shearLift F c k e) y u =
      (c * (F' (2 * π * inner ℝ k y) * (2 * π * inner ℝ k u))) • e := by
  rw [(hasFDerivAt_shearLift hF c k e y).fderiv]
  simp [smul_eq_mul, mul_assoc]

lemma contDiff_shearLift {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (c : ℝ)
    (k e : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (shearLift F c k e) := by
  unfold shearLift
  exact (contDiff_const.mul (hF.comp (contDiff_const.mul
    ((innerSL ℝ k).contDiff)))).smul contDiff_const

/-- Divergence of a lifted shear profile vanishes when `e ⊥ k`. -/
lemma shearLift_div {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (c : ℝ)
    {k e : EuclideanSpace ℝ (Fin d)} (hek : inner ℝ k e = 0) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ j, fderiv ℝ (fun z => shearLift F c k e z j) y (EuclideanSpace.single j 1) = 0 := by
  have hj : ∀ j, fderiv ℝ (fun z => shearLift F c k e z j) y (EuclideanSpace.single j 1) =
      c * (F' (2 * π * inner ℝ k y) * (2 * π)) * (k j * e j) := fun j => by
    have h : HasFDerivAt (fun z => shearLift F c k e z j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ (shearLift F c k e) y)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp _
        (hasFDerivAt_shearLift hF c k e y).differentiableAt.hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.comp_apply, fderiv_shearLift_apply hF]
    simp [EuclideanSpace.inner_single_right]
    ring
  simp only [hj, ← Finset.mul_sum]
  have : ∑ j, k j * e j = inner ℝ k e := by
    simp [PiLp.inner_apply, mul_comm]
  rw [this, hek, mul_zero]

/-- **sec:pair#shear-family** (field properties).  For `e ⊥ k` and `w ≥ 0`: both shears are
smooth on the periodic lift, divergence-free, self-transport-free (`(v·∇)v = 0`), and the
sine–cosine pair has covariance `w e⊗e` (as a quadratic form). -/
theorem shearFamily_fields (k : Fin d → ℤ) {e : EuclideanSpace ℝ (Fin d)}
    (hek : inner ℝ (freqVec k) e = 0) {w : ℝ} (hw : 0 ≤ w) :
    ContDiff ℝ ∞ (fun z => shearSin k e w (torusProj d z)) ∧
    ContDiff ℝ ∞ (fun z => shearCos k e w (torusProj d z)) ∧
    (∀ x, torusDiv (shearSin k e w) x = 0) ∧ (∀ x, torusDiv (shearCos k e w) x = 0) ∧
    (∀ x, fderiv ℝ (fun z => shearSin k e w (torusProj d z)) (torusRep d x)
        (shearSin k e w x) = 0) ∧
    (∀ x, fderiv ℝ (fun z => shearCos k e w (torusProj d z)) (torusRep d x)
        (shearCos k e w x) = 0) ∧
    (∀ x u, inner ℝ (shearSin k e w x) u ^ 2 + inner ℝ (shearCos k e w x) u ^ 2 =
        w * inner ℝ e u ^ 2) := by
  have eS : (fun z => shearSin k e w (torusProj d z)) = shearLift Real.sin (√w) (freqVec k) e :=
    funext (shearSin_lift k e w)
  have eC : (fun z => shearCos k e w (torusProj d z)) = shearLift Real.cos (√w) (freqVec k) e :=
    funext (shearCos_lift k e w)
  have hS : ∀ t, HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin
  have hC : ∀ t, HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos
  refine ⟨eS ▸ contDiff_shearLift Real.contDiff_sin _ _ _,
    eC ▸ contDiff_shearLift Real.contDiff_cos _ _ _, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x u => ?_⟩
  · unfold torusDiv
    have : ∀ j, (fun z => shearSin k e w (torusProj d z) j) =
        fun z => shearLift Real.sin (√w) (freqVec k) e z j := fun j => by rw [← eS]
    simp only [this]
    exact shearLift_div hS _ hek _
  · unfold torusDiv
    have : ∀ j, (fun z => shearCos k e w (torusProj d z) j) =
        fun z => shearLift Real.cos (√w) (freqVec k) e z j := fun j => by rw [← eC]
    simp only [this]
    exact shearLift_div hC _ hek _
  · rw [eS, fderiv_shearLift_apply hS]
    simp [shearSin, shearLift, inner_smul_right, hek]
  · rw [eC, fderiv_shearLift_apply hC]
    simp [shearCos, shearLift, inner_smul_right, hek]
  · simp only [shearSin, shearCos, shearLift, inner_smul_left, conj_trivial, mul_pow,
      Real.sq_sqrt hw]
    have := Real.sin_sq_add_cos_sq (2 * π * inner ℝ (freqVec k) (torusRep d x))
    linear_combination (w * inner ℝ e u ^ 2) * this

/-- `{k̂} ∪ E` is an orthonormal basis when `E` is an orthonormal family of `d-1` vectors
orthogonal to `k ≠ 0`. -/
theorem exists_onb_perp {ι : Type*} [Fintype ι] {E : ι → EuclideanSpace ℝ (Fin d)}
    (hE : Orthonormal ℝ E) (hcard : Fintype.card ι + 1 = d) {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ≠ 0) (hEk : ∀ i, inner ℝ (E i) k = 0) :
    ∃ b : OrthonormalBasis (Option ι) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ o, b o = o.elim (‖k‖⁻¹ • k) E := by
  classical
  have hkn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  set F : Option ι → EuclideanSpace ℝ (Fin d) := fun o => o.elim (‖k‖⁻¹ • k) E with hFdef
  have hF : Orthonormal ℝ F := by
    refine ⟨fun o => ?_, fun o o' hoo' => ?_⟩
    · cases o with
      | none => simp [hFdef, norm_smul, hkn]
      | some i => exact hE.1 i
    · cases o with
      | none =>
        cases o' with
        | none => exact absurd rfl hoo'
        | some i' =>
          have := hEk i'
          rw [real_inner_comm] at this
          simp [hFdef, inner_smul_left, this]
      | some i =>
        cases o' with
        | none => simp [hFdef, inner_smul_right, hEk]
        | some i' => exact hE.2 (fun h => hoo' (by rw [h]))
  have hcardF : Fintype.card (Option ι) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp [hcard]
  exact ⟨OrthonormalBasis.mk hF (hF.linearIndependent.span_eq_top_of_card_eq_finrank' hcardF).ge,
    fun o => by simp [hFdef]⟩

/-- **sec:pair#shear-family** (summed covariance).  If `E` is an orthonormal basis of
`k^⊥` (an orthonormal family of `d-1` vectors orthogonal to `k ≠ 0`), then
`∑_e ⟨e,u⟩² = |P_k u|² = |u|² - ⟨k̂,u⟩²`. -/
theorem sum_sq_inner_orthonormal_perp {ι : Type*} [Fintype ι] {E : ι → EuclideanSpace ℝ (Fin d)}
    (hE : Orthonormal ℝ E) (hcard : Fintype.card ι + 1 = d) {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ≠ 0) (hEk : ∀ i, inner ℝ (E i) k = 0) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i, inner ℝ (E i) u ^ 2 = ‖u‖ ^ 2 - inner ℝ (‖k‖⁻¹ • k) u ^ 2 := by
  obtain ⟨b, hb⟩ := exists_onb_perp hE hcard hk hEk
  have hP := b.sum_inner_mul_inner u u
  rw [Fintype.sum_option] at hP
  simp only [hb, Option.elim] at hP
  rw [← real_inner_self_eq_norm_sq, ← hP]
  simp only [real_inner_comm u, sq]
  ring

end RieszPoincare.Providers.TorusPair
