module

public import RieszPoincare.Providers.TorusPair.CovarianceNorm
public import RieszPoincare.Providers.TorusPair.ShearEnergy
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

/-!
# Covariance increments of the shear family (`sec:pair#pair-hessian-sum`, L420–L424)

For a self-transport-free field, `D_v² g(x_i - x_j) = δᵀ D²g δ` with `δ = v(x_i) - v(x_j)`.
This file proves the covariance-increment identity behind the source's
`∑_v D_v² g(x_i-x_j) = S_w(z) : D²g(z)`:
for any linear map `A` (in the source `A = D²g(z)`) and `z = x̃_i - x̃_j` (a lift of
`x_i - x_j`),
`∑_{v ∈ family} ⟨δ_v, A δ_v⟩ = S^K_w(z) : A`, where `S^K_w(z) = ∑_{k∈K} 2 w_k (1-cos 2πk·z) P_k`
and `S : A = ∑_j ⟨S e_j, A e_j⟩ = tr(Sᵀ A)`.
-/

open Real Finset

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Frobenius pairing `S : A = tr(Sᵀ A) = ∑_j ⟨S e_j, A e_j⟩`. -/
noncomputable def frob (S A : (E d) →L[ℝ] (E d)) : ℝ :=
  ∑ j, inner ℝ (S (EuclideanSpace.single j 1)) (A (EuclideanSpace.single j 1))

lemma frob_smul_left (c : ℝ) (S A : (E d) →L[ℝ] (E d)) : frob (c • S) A = c * frob S A := by
  simp [frob, inner_smul_left, mul_sum]

lemma frob_sum_left {α : Type*} (s : Finset α) (S : α → (E d) →L[ℝ] (E d))
    (A : (E d) →L[ℝ] (E d)) : frob (∑ a ∈ s, S a) A = ∑ a ∈ s, frob (S a) A := by
  simp only [frob, ContinuousLinearMap.sum_apply, sum_inner]
  exact sum_comm

lemma trace_eq_sum_single (A : (E d) →L[ℝ] (E d)) :
    LinearMap.trace ℝ (E d) (A : (E d) →ₗ[ℝ] (E d)) =
      ∑ j, inner ℝ (EuclideanSpace.single j (1 : ℝ)) (A (EuclideanSpace.single j 1)) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp

/-- `P_k : A = tr A - ⟨k̂, A k̂⟩`. -/
lemma frob_projPerp (k : E d) (A : (E d) →L[ℝ] (E d)) :
    frob (projPerp k) A = LinearMap.trace ℝ (E d) (A : (E d) →ₗ[ℝ] (E d)) -
      inner ℝ (‖k‖⁻¹ • k) (A (‖k‖⁻¹ • k)) := by
  rw [trace_eq_sum_single]
  simp only [frob, projPerp_apply, inner_sub_left, sum_sub_distrib, inner_smul_left,
    conj_trivial]
  congr 1
  have hk : ∑ j, inner ℝ k (EuclideanSpace.single j (1 : ℝ)) • EuclideanSpace.single j (1 : ℝ) = k := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' k
    simp only [EuclideanSpace.basisFun_apply] at this
    simpa [real_inner_comm] using this
  have : ∑ j, (‖k‖ ^ 2)⁻¹ * inner ℝ k (EuclideanSpace.single j 1) *
      inner ℝ k (A (EuclideanSpace.single j 1)) =
      (‖k‖ ^ 2)⁻¹ * inner ℝ k (A (∑ j, inner ℝ k (EuclideanSpace.single j (1 : ℝ)) •
        EuclideanSpace.single j (1 : ℝ))) := by
    rw [map_sum, inner_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right]; ring
  rw [this, hk, map_smul, inner_smul_right, ← inv_pow]; ring

/-- The orthonormal-basis sum `∑_e ⟨e, A e⟩` over a basis of `k^⊥` equals `P_k : A`. -/
lemma sum_onb_perp_eq_frob {ι : Type*} [Fintype ι] {Ev : ι → E d} (hE : Orthonormal ℝ Ev)
    (hcard : Fintype.card ι + 1 = d) {k : E d} (hk : k ≠ 0) (hEk : ∀ i, inner ℝ (Ev i) k = 0)
    (A : (E d) →L[ℝ] (E d)) :
    ∑ i, inner ℝ (Ev i) (A (Ev i)) = frob (projPerp k) A := by
  obtain ⟨b, hb⟩ := exists_onb_perp hE hcard hk hEk
  rw [frob_projPerp, LinearMap.trace_eq_sum_inner _ b, Fintype.sum_option]
  simp only [hb, Option.elim, ContinuousLinearMap.coe_coe]
  ring

/-- Single sine–cosine pair: `⟨δ_s, Aδ_s⟩ + ⟨δ_c, Aδ_c⟩ = 2w(1 - cos 2πk·z)⟨e, Ae⟩` with
`δ = v(x) - v(y)` and `z = x̃ - ỹ` the representative difference. -/
theorem shear_pair_increment (k : Fin d → ℤ) (e : E d) {w : ℝ} (hw : 0 ≤ w)
    (A : (E d) →L[ℝ] (E d)) (x y : UnitAddTorus (Fin d)) :
    inner ℝ (shearSin k e w x - shearSin k e w y) (A (shearSin k e w x - shearSin k e w y)) +
      inner ℝ (shearCos k e w x - shearCos k e w y) (A (shearCos k e w x - shearCos k e w y)) =
    2 * w * (1 - Real.cos (2 * π * inner ℝ (freqVec k) (torusRep d x - torusRep d y))) *
      inner ℝ e (A e) := by
  simp only [shearSin, shearCos, shearLift, ← sub_smul, map_smul, inner_smul_left,
    inner_smul_right, conj_trivial]
  set a := 2 * π * inner ℝ (freqVec k) (torusRep d x)
  set b := 2 * π * inner ℝ (freqVec k) (torusRep d y)
  have hab : 2 * π * inner ℝ (freqVec k) (torusRep d x - torusRep d y) = a - b := by
    rw [inner_sub_right]; ring
  rw [hab, Real.cos_sub]
  have hs : √w * √w = w := Real.mul_self_sqrt hw
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  linear_combination (inner ℝ e (A e)) * (w * h1 + w * h2 +
    ((Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2) * (hs))

/-- **sec:pair#pair-hessian-sum** (covariance-increment identity).  For the sine–cosine family
over a finite frequency set `K ∌ 0`, with `E k` an orthonormal basis of `k^⊥` and weights
`w ≥ 0`: for every linear map `A` and points `x, y` with representative difference
`z = x̃ - ỹ`,
`∑_v ⟨v(x)-v(y), A(v(x)-v(y))⟩ = (∑_{k∈K} 2 w_k (1 - cos 2πk·z) P_k) : A`. -/
theorem pair_hessian_sum {ι : Type*} [Fintype ι] (K : Finset (Fin d → ℤ)) (hK : (0 : Fin d → ℤ) ∉ K)
    (Ev : (Fin d → ℤ) → ι → E d) (hE : ∀ k, Orthonormal ℝ (Ev k))
    (hcard : Fintype.card ι + 1 = d) (hEk : ∀ k i, inner ℝ (Ev k i) (freqVec k) = 0)
    (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k) (A : (E d) →L[ℝ] (E d))
    (x y : UnitAddTorus (Fin d)) :
    ∑ v, inner ℝ (shearFamily K Ev w v x - shearFamily K Ev w v y)
        (A (shearFamily K Ev w v x - shearFamily K Ev w v y)) =
      frob (∑ k ∈ K, covTerm w (torusRep d x - torusRep d y) k) A := by
  rw [frob_sum_left, Fintype.sum_prod_type, ← Finset.sum_coe_sort K]
  refine sum_congr rfl fun k _ => ?_
  have hk0 : freqVec k.1 ≠ 0 := by
    intro h
    apply hK
    have : k.1 = 0 := funext fun j => by
      have := congrArg (fun v : E d => v j) h
      simpa [freqVec] using this
    exact this ▸ k.2
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, shearFamily, shear_pair_increment _ _ (hw _)]
  rw [covTerm, frob_smul_left, ← sum_onb_perp_eq_frob (hE k.1) hcard hk0 (hEk k.1) A, mul_sum]

end RieszPoincare.Providers.TorusPair
