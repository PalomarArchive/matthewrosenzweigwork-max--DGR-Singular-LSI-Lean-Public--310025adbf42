module

public import Mathlib

/-!
# Gap inequality `‖Af‖² ≥ c⟨f,Af⟩ ⟹ ⟨f,Af⟩ ≥ c‖f - Π_{ker A} f‖²`

Elementary proof (no functional calculus).  For `y = A w` the Cauchy-Schwarz inequality for the
positive form `⟨u, A v⟩` gives `‖y‖⁴ = ⟨y, A w⟩² ≤ ⟨y, A y⟩ ⟨w, A w⟩ ≤ ⟨y, A y⟩ ‖y‖² / c`,
so `c‖y‖² ≤ ⟨y,Ay⟩` on `range A`; this passes to its closure `= (ker A)ᗮ`.
Namespace `UniformLSI.Lib.Spectral`.  The projection used is
`Submodule.starProjection (LinearMap.ker A)`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace UniformLSI.Lib.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem inner_apply_symm {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (x y : H) :
    ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) x y

/-- Cauchy-Schwarz for the positive form `(u, v) ↦ ⟨u, A v⟩`. -/
theorem inner_apply_sq_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hpos : ∀ f, 0 ≤ ⟪f, A f⟫_ℝ)
    (u v : H) : ⟪u, A v⟫_ℝ ^ 2 ≤ ⟪u, A u⟫_ℝ * ⟪v, A v⟫_ℝ := by
  have hsym : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := by
    rw [real_inner_comm, inner_apply_symm hA]
  have key : ∀ t : ℝ, 0 ≤ ⟪v, A v⟫_ℝ * (t * t) + (2 * ⟪u, A v⟫_ℝ) * t + ⟪u, A u⟫_ℝ := by
    intro t
    have h := hpos (u + t • v)
    have : ⟪u + t • v, A (u + t • v)⟫_ℝ =
        ⟪v, A v⟫_ℝ * (t * t) + (2 * ⟪u, A v⟫_ℝ) * t + ⟪u, A u⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hsym, RCLike.conj_to_real]
      ring
    rwa [this] at h
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

theorem gap_on_range {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hpos : ∀ f, 0 ≤ ⟪f, A f⟫_ℝ)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ f, c * ⟪f, A f⟫_ℝ ≤ ‖A f‖ ^ 2) (w : H) :
    c * ‖A w‖ ^ 2 ≤ ⟪A w, A (A w)⟫_ℝ := by
  set y := A w with hy
  have h1 : ‖y‖ ^ 2 = ⟪y, A w⟫_ℝ := by rw [← hy, real_inner_self_eq_norm_sq]
  have h2 := inner_apply_sq_le hA hpos y w
  have h3 := hgap w
  have h4 : ⟪w, A w⟫_ℝ ≤ ‖y‖ ^ 2 / c := by rw [le_div_iff₀ hc]; linarith
  have h5 : (‖y‖ ^ 2) ^ 2 ≤ ⟪y, A y⟫_ℝ * (‖y‖ ^ 2 / c) := by
    rw [h1] at *
    exact h2.trans (mul_le_mul_of_nonneg_left (by rw [← h1] at h4; exact h4) (hpos y))
  rcases (norm_nonneg y).eq_or_lt with h0 | hp
  · rw [← h0]; simpa using hpos y
  · have hp2 : 0 < ‖y‖ ^ 2 := by positivity
    have : ‖y‖ ^ 2 * (c * ‖y‖ ^ 2) ≤ ‖y‖ ^ 2 * ⟪y, A y⟫_ℝ := by
      have h6 : c * (‖y‖ ^ 2) ^ 2 ≤ ⟪y, A y⟫_ℝ * ‖y‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h5 hc.le
        calc c * (‖y‖ ^ 2) ^ 2 ≤ c * (⟪y, A y⟫_ℝ * (‖y‖ ^ 2 / c)) := this
          _ = ⟪y, A y⟫_ℝ * ‖y‖ ^ 2 := by field_simp
      nlinarith
    exact le_of_mul_le_mul_left this hp2

/-- The kernel of a bounded operator on a complete space admits an orthogonal projection
(derived from closedness of the kernel, not assumed). -/
instance instHasOrthogonalProjectionKer (A : H →L[ℝ] H) :
    (LinearMap.ker (A : H →ₗ[ℝ] H)).HasOrthogonalProjection := by
  have : CompleteSpace (LinearMap.ker (A : H →ₗ[ℝ] H)) :=
    (ContinuousLinearMap.isClosed_ker A).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem inner_ge_of_sq_ge (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (hpos : ∀ f, 0 ≤ ⟪f, A f⟫_ℝ)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ f, c * ⟪f, A f⟫_ℝ ≤ ‖A f‖ ^ 2) (f : H) :
    c * ‖f - (LinearMap.ker (A : H →ₗ[ℝ] H)).starProjection f‖ ^ 2 ≤ ⟪f, A f⟫_ℝ := by
  set P := (LinearMap.ker (A : H →ₗ[ℝ] H)).starProjection with hP
  set g := f - P f with hg
  -- the good set is closed and contains `range A`
  have hclosed : IsClosed {g : H | c * ‖g‖ ^ 2 ≤ ⟪g, A g⟫_ℝ} :=
    isClosed_le (by fun_prop) (continuous_id.inner A.continuous)
  have hrange : (LinearMap.range (A : H →ₗ[ℝ] H) : Set H) ⊆ {g : H | c * ‖g‖ ^ 2 ≤ ⟪g, A g⟫_ℝ} := by
    rintro _ ⟨w, rfl⟩
    exact gap_on_range hA hpos hc hgap w
  have hKo : (LinearMap.range (A : H →ₗ[ℝ] H))ᗮ = LinearMap.ker (A : H →ₗ[ℝ] H) := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro h
      have := h (A (A x)) ⟨A x, rfl⟩
      rw [inner_apply_symm hA] at this
      exact inner_self_eq_zero.1 this
    · rintro h u ⟨w, rfl⟩
      have h' : A x = 0 := h
      show ⟪A w, x⟫_ℝ = 0
      rw [inner_apply_symm hA, h', inner_zero_right]
  have hg_mem : g ∈ (LinearMap.ker (A : H →ₗ[ℝ] H))ᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have hmem : g ∈ (LinearMap.range (A : H →ₗ[ℝ] H)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hKo]; exact hg_mem
  have hmem' : g ∈ closure (LinearMap.range (A : H →ₗ[ℝ] H) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hmem
  have hgood := closure_minimal hrange hclosed hmem'
  have hPker : A (P f) = 0 := by
    have := Submodule.starProjection_apply_mem (LinearMap.ker (A : H →ₗ[ℝ] H)) f
    exact LinearMap.mem_ker.1 this
  have hAf : A f = A g := by
    have : f = g + P f := by simp [hg]
    conv_lhs => rw [this]
    rw [map_add, hPker, add_zero]
  have hfg : ⟪f, A f⟫_ℝ = ⟪g, A g⟫_ℝ := by
    have : f = g + P f := by simp [hg]
    rw [hAf]
    conv_lhs => rw [this]
    rw [inner_add_left, real_inner_comm (A g) (P f), inner_apply_symm hA, hPker]
    simp
  rw [hfg]
  exact hgood

end UniformLSI.Lib.Spectral
