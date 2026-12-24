module

public import RieszPoincare.Providers.TorusPair.Continuum.TensorE0

@[expose] public section

/-!
# `prop:whole-tail#increment-tensor-form` and `#increment-tensor-positivity`

Source L2091–L2096 (homogeneous increment tensor, phase `k·z`): for `d = n+1 ≥ 2`, `0 < ξ < 2`,
`z ≠ 0` and all `u, v ∈ ℝ^d`,
`∫_{ℝ^d} |k|^{-d-ξ}(1−cos k·z)(u·v − (k·u)(k·v)/|k|²) dk
   = c_ξ |z|^ξ (u·v − ξ/(d+ξ−1)(ẑ·u)(ẑ·v))`,
i.e. `∫|k|^{-d-ξ}(1−cos k·z) P_k dk = c_ξ|z|^ξ(I − ξ/(d+ξ−1) ẑ⊗ẑ)` with `P_k = I − k̂⊗k̂`,
and `c_ξ = cxi n ξ > 0` (`cxi_pos`).  Route: slicing `ℝ^d = ℝ × ℝ^{d−1}` + a Beta-type radial
recursion (no spherical measure), reflections for the symmetry, a reflection `e₀ ↦ ẑ` and
scaling for general `z`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The increment-covariance integrand `|k|^{-d-ξ}(1−cos k·z)(u·v − (k·u)(k·v)/|k|²)`. -/
noncomputable def incrIntegrand (n : ℕ) (ξ : ℝ) (z u v k : E n) : ℝ :=
  ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (1 - Real.cos ⟪k, z⟫) * (⟪u, v⟫ - ⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2)

lemma norm_rpow_eq_sq (k : E n) (a : ℝ) : ‖k‖ ^ (-a) = (‖k‖ ^ 2) ^ (-(a / 2)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring

/-- **`prop:whole-tail#increment-tensor-form`.** -/
theorem incrementTensorForm (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) {z : E n}
    (hz : z ≠ 0) (u v : E n) :
    Integrable (incrIntegrand n ξ z u v) ∧
    ∫ k, incrIntegrand n ξ z u v k
      = cxi n ξ * ‖z‖ ^ ξ *
          (⟪u, v⟫ - ξ / (((n + 1 : ℕ) : ℝ) + ξ - 1) * (⟪z, u⟫ / ‖z‖) * (⟪z, v⟫ / ‖z‖)) := by
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hz
  set zh : E n := r⁻¹ • z with hzh
  have hzh1 : ‖zh‖ = 1 := by rw [hzh, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0,
    inv_mul_cancel₀ hr0.ne']
  set e0 : E n := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  set R := (ℝ ∙ (e0 - zh))ᗮ.reflection
  have hRe : R e0 = zh := Submodule.reflection_sub (by rw [he0, hzh1])
  have hRz : R zh = e0 := by rw [← hRe, Submodule.reflection_reflection]
  set p := (((n + 1 : ℕ) : ℝ) + ξ) / 2
  set G : (E n) → ℝ := fun k => Wt n p k * (⟪R u, R v⟫ - ⟪k, R u⟫ * ⟪k, R v⟫ / ‖k‖ ^ 2)
  obtain ⟨hGi, hG⟩ := tensor_e0 hn hξ0 hξ2 (R u) (R v)
  -- pointwise change of variables
  have hpt : ∀ k : E n, incrIntegrand n ξ z u v (R (r⁻¹ • k))
      = r ^ (((n + 1 : ℕ) : ℝ) + ξ) * G k := by
    intro k
    have hn1 : ‖R (r⁻¹ • k)‖ = r⁻¹ * ‖k‖ := by
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
    have hkz : ⟪R (r⁻¹ • k), z⟫ = k 0 := by
      have : z = r • zh := by rw [hzh, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      rw [this, inner_reflection_left, map_smul, hRz, inner_smul_left, inner_smul_right,
        coord_eq_inner, real_inner_comm]
      simp only [conj_trivial]
      field_simp
      rfl
    have hku : ∀ w : E n, ⟪R (r⁻¹ • k), w⟫ = r⁻¹ * ⟪k, R w⟫ := by
      intro w; rw [inner_reflection_left, inner_smul_left]; simp only [conj_trivial]; rfl
    unfold incrIntegrand
    simp only [G, Wt]
    rw [hn1, hkz, hku, hku, ← R.inner_map_map u v]
    rcases eq_or_ne k 0 with h0 | h0
    · subst h0; simp
    · have hk : 0 < ‖k‖ := norm_pos_iff.mpr h0
      have e1 : (r⁻¹ * ‖k‖) ^ (-(((n + 1 : ℕ) : ℝ) + ξ))
          = r ^ (((n + 1 : ℕ) : ℝ) + ξ) * (‖k‖ ^ 2) ^ (-p) := by
        rw [Real.mul_rpow (by positivity) hk.le, Real.inv_rpow hr0.le, Real.rpow_neg hr0.le,
          inv_inv, norm_rpow_eq_sq]
      rw [e1]
      field_simp
  -- integrability
  have hFi : Integrable (incrIntegrand n ξ z u v) := by
    have h1 : Integrable (fun k => incrIntegrand n ξ z u v (R (r⁻¹ • k))) := by
      simp_rw [hpt]; exact hGi.const_mul _
    have h2 : Integrable (fun k => (incrIntegrand n ξ z u v ∘ R) (r⁻¹ • k)) := h1
    rw [integrable_comp_smul_iff volume _ (inv_ne_zero hr0.ne')] at h2
    exact (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mp h2
  refine ⟨hFi, ?_⟩
  -- integral
  have hint : ∫ k, incrIntegrand n ξ z u v (R (r⁻¹ • k))
      = |((r⁻¹) ^ (n + 1))⁻¹| * ∫ k, incrIntegrand n ξ z u v k := by
    have := Measure.integral_comp_smul volume (fun k => incrIntegrand n ξ z u v (R k)) r⁻¹
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at this
    rw [this, integral_comp_isometry R (incrIntegrand n ξ z u v)]
  simp_rw [hpt] at hint
  rw [integral_const_mul] at hint
  have habs : |((r⁻¹) ^ (n + 1))⁻¹| = r ^ ((n + 1 : ℕ) : ℝ) := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity), Real.rpow_natCast]
  rw [habs] at hint
  have hpos : 0 < r ^ ((n + 1 : ℕ) : ℝ) := by positivity
  have hmain : ∫ k, incrIntegrand n ξ z u v k = r ^ ξ * ∫ k, G k := by
    have e2 : r ^ (((n + 1 : ℕ) : ℝ) + ξ) = r ^ ((n + 1 : ℕ) : ℝ) * r ^ ξ :=
      Real.rpow_add hr0 _ _
    rw [e2, mul_assoc] at hint
    exact (mul_left_cancel₀ hpos.ne' hint).symm
  rw [hmain]
  simp only [G]
  rw [hG, R.inner_map_map]
  have hc : ∀ w : E n, (R w) 0 = ⟪z, w⟫ / r := by
    intro w
    rw [coord_eq_inner, ← inner_reflection_left]
    show ⟪R e0, w⟫ = _
    rw [hRe, hzh, inner_smul_left]; simp; ring
  rw [hc, hc]
  ring

end RieszPoincare.WholeTail.Kraichnan
