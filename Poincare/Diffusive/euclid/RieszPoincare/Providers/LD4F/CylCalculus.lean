import RieszPoincare.Providers.LD4F.Empirical
import RieszPoincare.Providers.BPFixed.Basic

set_option autoImplicit false

/-!
# LD4-F, part F1: configuration-side cylinder calculus (E-65)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3900–L3909.

For a cylinder weight `cylW φ Φ μ = Φ(⟨μ,φ₁⟩,…,⟨μ,φₙ⟩)` with `φₗ ≥ 0`, its pull-back to
configuration space is `cylG hN φ Φ X = Φ(N⁻¹∑ⱼφₗ(xⱼ − x₁))ₗ` (`cylW_tagMeasure`).  It is `C¹`
(`contDiff_cylG`) and, with `Yᵢ = v(xᵢ − x₁)`,

`D_Y cylG = DΦ(p)·(N⁻¹∑ⱼ Dφₗ(xⱼ−x₁)(v(xⱼ−x₁) − v(0)))ₗ` (L3903–L3906),

which is bounded independently of `N` and `X` (`exists_bound_inner_gradient_cylG`): `p` stays
in the compact box `∏ₗ[0, sup φₗ]`, on which `DΦ` is bounded.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4F

open RieszPoincare.Providers.BPFixed RieszPoincare.Providers.LD4
open RieszPoincare.EuclidIBP

variable {d N : ℕ}

/-- The pairing vector `(N⁻¹∑ⱼφₗ(xⱼ − x₁))ₗ`. -/
noncomputable def cylVec (hN : 0 < N) {n : ℕ} (φ : Fin n → OneParticle d → ℝ)
    (X : ParticleConfig d N) : Fin n → ℝ :=
  fun l => (N : ℝ)⁻¹ * ∑ j : Fin N, φ l (relCLM hN j X)

/-- The cylinder weight on configuration space, `X ↦ Φ(cylVec X)`. -/
noncomputable def cylG (hN : 0 < N) {n : ℕ} (φ : Fin n → OneParticle d → ℝ)
    (Φ : (Fin n → ℝ) → ℝ) (X : ParticleConfig d N) : ℝ :=
  Φ (cylVec hN φ X)

theorem cylW_tagMeasure (hN : 0 < N) {n : ℕ} {φ : Fin n → OneParticle d → ℝ}
    (Φ : (Fin n → ℝ) → ℝ) (hφ : ∀ l x, 0 ≤ φ l x) (X : ParticleConfig d N) :
    cylW φ Φ (tagMeasure X) = cylG hN φ Φ X := by
  unfold cylW cylG cylVec
  congr 1
  funext l
  rw [tagPairing_tagMeasure hN X (hφ l)]
  rfl

theorem contDiff_cylG (hN : 0 < N) {n : ℕ} {φ : Fin n → OneParticle d → ℝ}
    {Φ : (Fin n → ℝ) → ℝ} (hφ : ∀ l, ContDiff ℝ 1 (φ l)) (hΦ : ContDiff ℝ 1 Φ) :
    ContDiff ℝ 1 (cylG hN φ Φ : ParticleConfig d N → ℝ) := by
  refine hΦ.comp (contDiff_pi.2 fun l => ?_)
  exact contDiff_const.mul (ContDiff.sum fun j _ => (hφ l).comp (relCLM hN j).contDiff)

/-- The derivative of the pairing vector. -/
noncomputable def cylVecDeriv (hN : 0 < N) {n : ℕ} (φ : Fin n → OneParticle d → ℝ)
    (X : ParticleConfig d N) : ParticleConfig d N →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun l =>
    (N : ℝ)⁻¹ • ∑ j : Fin N, (fderiv ℝ (φ l) (relCLM hN j X)).comp (relCLM hN j)

theorem hasFDerivAt_cylVec (hN : 0 < N) {n : ℕ} {φ : Fin n → OneParticle d → ℝ}
    (hφ : ∀ l, ContDiff ℝ 1 (φ l)) (X : ParticleConfig d N) :
    HasFDerivAt (cylVec hN φ) (cylVecDeriv hN φ X) X := by
  unfold cylVec cylVecDeriv
  refine hasFDerivAt_pi.2 fun l => ?_
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun Y : ParticleConfig d N => φ l (relCLM hN j Y))
        ((fderiv ℝ (φ l) (relCLM hN j X)).comp (relCLM hN j)) X := fun j _ =>
    (((hφ l).differentiable one_ne_zero) _).hasFDerivAt.comp X (relCLM hN j).hasFDerivAt
  exact (HasFDerivAt.fun_sum hj).const_mul _

theorem cylVecDeriv_tagField (hN : 0 < N) {n : ℕ} (φ : Fin n → OneParticle d → ℝ)
    (v : OneParticle d → OneParticle d) (X : ParticleConfig d N) (l : Fin n) :
    cylVecDeriv hN φ X (tagField hN v X) l = (N : ℝ)⁻¹ * ∑ j : Fin N,
      fderiv ℝ (φ l) (relCLM hN j X) (v (relCLM hN j X) - v 0) := by
  simp only [cylVecDeriv, ContinuousLinearMap.pi_apply, smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [relCLM_apply hN j (tagField hN v X), particlePosition_tagField, particlePosition_tagField,
    sub_self]
  rfl

/-- **`D_Y G` is bounded uniformly in `N` and `X`** (source L3903–L3909). -/
theorem exists_bound_inner_gradient_cylG {n : ℕ} {φ : Fin n → OneParticle d → ℝ}
    {Φ : (Fin n → ℝ) → ℝ} (hφ : ∀ l, CcNonneg (φ l) ∧ ContDiff ℝ 1 (φ l))
    (hΦ : ContDiff ℝ 1 Φ) {v : OneParticle d → OneParticle d} {V : ℝ}
    (hV : ∀ x, ‖v x‖ ≤ V) :
    ∃ C : ℝ, ∀ (N : ℕ) (hN : 0 < N) (X : ParticleConfig d N),
      |⟪gradient (cylG hN φ Φ) X, tagField hN v X⟫| ≤ C := by
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  choose S hS using fun l => (hφ l).1.1.bounded_above_of_compact_support (hφ l).1.2.1
  choose D hD using fun l =>
    ((hφ l).2.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      ((hφ l).1.2.1.fderiv ℝ)
  set K : Set (Fin n → ℝ) := Set.univ.pi fun l => Set.Icc 0 (S l)
  obtain ⟨DΦ, hDΦ⟩ := (isCompact_univ_pi fun l => isCompact_Icc (a := (0 : ℝ)) (b := S l)
    ).exists_bound_of_continuousOn (hΦ.continuous_fderiv one_ne_zero).continuousOn
  set r : ℝ := 2 * V * ∑ l, |D l|
  refine ⟨DΦ * r, fun N hN X => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : cylVec hN φ X ∈ K := by
    intro l _
    have h0 : ∀ j : Fin N, 0 ≤ φ l (relCLM hN j X) := fun j => (hφ l).1.2.2 _
    have h1 : ∀ j : Fin N, φ l (relCLM hN j X) ≤ S l := fun j =>
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS l (relCLM hN j X))
    refine ⟨mul_nonneg (inv_nonneg.2 hNr.le) (Finset.sum_nonneg fun j _ => h0 j), ?_⟩
    calc (N : ℝ)⁻¹ * ∑ j : Fin N, φ l (relCLM hN j X) ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, S l :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h1 j) (inv_nonneg.2 hNr.le)
      _ = S l := by simp; field_simp
  have hΦd : HasFDerivAt (cylG hN φ Φ)
      ((fderiv ℝ Φ (cylVec hN φ X)).comp (cylVecDeriv hN φ X)) X :=
    ((hΦ.differentiable one_ne_zero) _).hasFDerivAt.comp X (hasFDerivAt_cylVec hN
      (fun l => (hφ l).2) X)
  rw [inner_gradient_eq_fderiv, hΦd.fderiv, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
  have hr : 0 ≤ r := by positivity
  have hu : ‖cylVecDeriv hN φ X (tagField hN v X)‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr).2 fun l => ?_
    rw [cylVecDeriv_tagField, Real.norm_eq_abs]
    have hterm : ∀ j : Fin N,
        |fderiv ℝ (φ l) (relCLM hN j X) (v (relCLM hN j X) - v 0)| ≤ D l * (2 * V) := by
      intro j
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (φ l) (relCLM hN j X)).le_opNorm _).trans ?_
      refine mul_le_mul (hD l _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hD l 0))
      calc ‖v (relCLM hN j X) - v 0‖ ≤ ‖v (relCLM hN j X)‖ + ‖v 0‖ := norm_sub_le _ _
        _ ≤ V + V := add_le_add (hV _) (hV _)
        _ = 2 * V := by ring
    have hDl : D l ≤ ∑ l, |D l| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |D l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    calc |(N : ℝ)⁻¹ * ∑ j : Fin N, fderiv ℝ (φ l) (relCLM hN j X) (v (relCLM hN j X) - v 0)|
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, D l * (2 * V) := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hNr)]
          exact mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm j))
            (inv_nonneg.2 hNr.le)
      _ = D l * (2 * V) := by simp; field_simp
      _ ≤ r := by
          change D l * (2 * V) ≤ 2 * V * ∑ l, |D l|
          nlinarith
  have hD0 : 0 ≤ DΦ := (norm_nonneg _).trans (hDΦ _ hmem)
  exact ((fderiv ℝ Φ (cylVec hN φ X)).le_opNorm _).trans
    (mul_le_mul (hDΦ _ hmem) hu (norm_nonneg _) hD0)

end RieszPoincare.Providers.LD4F
