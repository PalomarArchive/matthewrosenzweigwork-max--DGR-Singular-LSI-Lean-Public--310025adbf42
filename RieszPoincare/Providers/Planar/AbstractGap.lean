module

/-
Spectral criterion used in `app:periodicbulk#abstract-replacement-gap` and
`eq:periodic-bulk-replacement` (App. A, L4634–L4644): for a bounded symmetric nonnegative
operator `T` (here `T = -L`) with `‖T f‖² ≥ c ⟨f, T f⟩` for all `f`, one has
`⟨g, T g⟩ ≥ c ‖g‖²` on `(ker T)ᗮ`.

Proof-route deviation: the source argues with the spectral resolution; we use the
polynomial identity `x²(x - c) = x(x - c)² + c·x(x - c)` on the range of `T`, and density of
`range T` in `(ker T)ᗮ`, which avoids spectral calculus on a real Hilbert space.
-/
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On the range of `T`: `c ‖T h‖² ≤ ⟨T h, T (T h)⟩`. -/
theorem gap_on_range (T : H →L[ℝ] H) (hsym : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hpos : ∀ f, 0 ≤ ⟪f, T f⟫_ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hL2 : ∀ f, c * ⟪f, T f⟫_ℝ ≤ ‖T f‖ ^ 2) (h : H) :
    c * ‖T h‖ ^ 2 ≤ ⟪T h, T (T h)⟫_ℝ := by
  have hs : ⟪T h, T h⟫_ℝ = ⟪h, T (T h)⟫_ℝ := hsym h (T h)
  have hu := hpos (T h - c • h)
  have hexp : ⟪T h - c • h, T (T h - c • h)⟫_ℝ =
      ⟪T h, T (T h)⟫_ℝ - 2 * c * ‖T h‖ ^ 2 + c ^ 2 * ⟪h, T h⟫_ℝ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      ← hs, real_inner_self_eq_norm_sq]
    ring
  rw [hexp] at hu
  have := hL2 h
  nlinarith

/-- **Spectral-gap criterion**: `c ‖g‖² ≤ ⟨g, T g⟩` for every `g ⊥ ker T`. -/
theorem gap_on_ker_orthogonal [CompleteSpace H] (T : H →L[ℝ] H)
    (hsym : (T : H →ₗ[ℝ] H).IsSymmetric) (hpos : ∀ f, 0 ≤ ⟪f, T f⟫_ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hL2 : ∀ f, c * ⟪f, T f⟫_ℝ ≤ ‖T f‖ ^ 2) :
    ∀ g ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ, c * ‖g‖ ^ 2 ≤ ⟪g, T g⟫_ℝ := by
  intro g hg
  rw [← hsym.orthogonal_range, Submodule.orthogonal_orthogonal_eq_closure] at hg
  have hclosed : IsClosed {x : H | c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : ((LinearMap.range (T : H →ₗ[ℝ] H)) : Set H) ⊆ {x : H | c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ} := by
    rintro _ ⟨h, rfl⟩
    exact gap_on_range T hsym hpos c hc hL2 h
  have := closure_minimal hsub hclosed
  exact this hg

/-- Variance form: every `f` has a kernel element `k` with `c ‖f - k‖² ≤ ⟨f, T f⟩`
(when `ker T` is the constants, this is `c Var f ≤ J(f)`). -/
theorem gap_variance_form [CompleteSpace H] (T : H →L[ℝ] H)
    (hsym : (T : H →ₗ[ℝ] H).IsSymmetric) (hpos : ∀ f, 0 ≤ ⟪f, T f⟫_ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hL2 : ∀ f, c * ⟪f, T f⟫_ℝ ≤ ‖T f‖ ^ 2) (f : H) :
    ∃ k ∈ LinearMap.ker (T : H →ₗ[ℝ] H), c * ‖f - k‖ ^ 2 ≤ ⟪f, T f⟫_ℝ := by
  set K := LinearMap.ker (T : H →ₗ[ℝ] H)
  have hKc : IsClosed (K : Set H) := T.isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  obtain ⟨k, hk, g, hg, hfg⟩ : ∃ k ∈ K, ∃ g ∈ Kᗮ, f = k + g := by
    have : f ∈ K ⊔ Kᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨k, hk, g, hg, h⟩ := Submodule.mem_sup.1 this
    exact ⟨k, hk, g, hg, h.symm⟩
  refine ⟨k, hk, ?_⟩
  have hTk : T k = 0 := hk
  have hfTf : ⟪f, T f⟫_ℝ = ⟪g, T g⟫_ℝ := by
    rw [hfg, map_add, hTk, zero_add, inner_add_left]
    have : ⟪k, T g⟫_ℝ = 0 := by
      have h := hsym k g; simp only [ContinuousLinearMap.coe_coe] at h; rw [← h, hTk, inner_zero_left]
    rw [this, zero_add]
  rw [hfTf, hfg, add_sub_cancel_left]
  exact gap_on_ker_orthogonal T hsym hpos c hc hL2 g hg

end RieszPoincare.Providers.Planar
