module

public import RieszPoincare.Providers.TorusPair.ShearFamily

@[expose] public section

/-!
# Energy bound for a summable shear family (`sec:pair#shear-energy-bound`, L403–L409)

`∑_v |v(x)|² ≤ C` (for the sine–cosine family: `= (d-1)∑_k w_k`) and
`∑_v |D_v h|² ≤ (∑_{v,i}|v(x_i)|²)(∑_i |∇_i h|²) ≤ C N |∇_{X_N} h|²`.
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.TorusPair

open RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel RieszPoincareDraft

variable {d N : ℕ}

lemma norm_sq_commonField (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) : ‖commonField v X‖ ^ 2 = ∑ i, ‖v (X i)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, commonField, PiLp.toLp_apply, Fintype.sum_prod_type]

/-- **sec:pair#shear-energy-bound**, general finite family: if `∑_v |v(x)|² ≤ C` pointwise,
then `∑_v |D_v h|² ≤ C N |∇_{X_N} h|²`. -/
theorem commonDeriv_energy_bound {ι : Type*} [Fintype ι]
    (V : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hV : ∀ x, ∑ v, ‖V v x‖ ^ 2 ≤ C) (h : Configuration d N → ℝ) (X : Configuration d N) :
    ∑ v, commonDeriv (V v) h X ^ 2 ≤ C * N * ‖CoordinateGradient h X‖ ^ 2 := by
  have hcs : ∀ v, commonDeriv (V v) h X ^ 2 ≤
      ‖CoordinateGradient h X‖ ^ 2 * ∑ i, ‖V v (X i)‖ ^ 2 := fun v => by
    rw [← norm_sq_commonField, ← mul_pow, commonDeriv, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  calc ∑ v, commonDeriv (V v) h X ^ 2
      ≤ ∑ v, ‖CoordinateGradient h X‖ ^ 2 * ∑ i, ‖V v (X i)‖ ^ 2 := Finset.sum_le_sum fun v _ => hcs v
    _ = ‖CoordinateGradient h X‖ ^ 2 * ∑ i, ∑ v, ‖V v (X i)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖CoordinateGradient h X‖ ^ 2 * ∑ _i : Fin N, C := by
        gcongr with i; exact hV _
    _ = C * N * ‖CoordinateGradient h X‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma norm_sq_shearSin_add_shearCos (k : Fin d → ℤ) (e : EuclideanSpace ℝ (Fin d)) {w : ℝ}
    (hw : 0 ≤ w) (x : UnitAddTorus (Fin d)) :
    ‖shearSin k e w x‖ ^ 2 + ‖shearCos k e w x‖ ^ 2 = w * ‖e‖ ^ 2 := by
  simp only [shearSin, shearCos, shearLift, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hw]
  have := Real.sin_sq_add_cos_sq (2 * π * inner ℝ (freqVec k) (torusRep d x))
  linear_combination (w * ‖e‖ ^ 2) * this

/-- The sine–cosine shear family indexed by a finite set `K` of frequencies, unit vectors
`E k i` (`i : ι`) and the sine/cosine label. -/
noncomputable def shearFamily {ι : Type*} (K : Finset (Fin d → ℤ))
    (E : (Fin d → ℤ) → ι → EuclideanSpace ℝ (Fin d)) (w : (Fin d → ℤ) → ℝ) :
    K × ι × Bool → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)
  | (k, i, true) => shearSin k.1 (E k.1 i) (w k.1)
  | (k, i, false) => shearCos k.1 (E k.1 i) (w k.1)

/-- **sec:pair#shear-energy-bound** for the sine–cosine family: with unit vectors `E k i`,
`w ≥ 0` and `∑_{k∈K} w_k ≤ C`, one has `∑_v |v(x)|² ≤ |ι| C` (here `|ι| = d-1`) and
`∑_v |D_v h|² ≤ |ι| C N |∇_{X_N} h|²`. -/
theorem shearFamily_energy_bound {ι : Type*} [Fintype ι] (K : Finset (Fin d → ℤ))
    (E : (Fin d → ℤ) → ι → EuclideanSpace ℝ (Fin d)) (hE : ∀ k i, ‖E k i‖ = 1)
    (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k) {C : ℝ} (hC : ∑ k ∈ K, w k ≤ C) :
    (∀ x, ∑ v, ‖shearFamily K E w v x‖ ^ 2 ≤ Fintype.card ι * C) ∧
    (∀ (h : Configuration d N → ℝ) (X : Configuration d N),
      ∑ v, commonDeriv (shearFamily K E w v) h X ^ 2 ≤
        (Fintype.card ι * C) * N * ‖CoordinateGradient h X‖ ^ 2) := by
  have hpt : ∀ x, ∑ v, ‖shearFamily K E w v x‖ ^ 2 ≤ Fintype.card ι * C := fun x => by
    rw [Fintype.sum_prod_type]
    have hk : ∀ k : K, ∑ p : ι × Bool, ‖shearFamily K E w (k, p) x‖ ^ 2 =
        Fintype.card ι * w k.1 := fun k => by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, shearFamily]
      simp only [norm_sq_shearSin_add_shearCos _ _ (hw _), hE]
      simp [mul_comm]
    simp only [hk, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort K w]
    exact mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
  exact ⟨hpt, fun h X => commonDeriv_energy_bound _ hpt h X⟩

end RieszPoincare.Providers.TorusPair
