module

public import Mathlib
public import UniformLSI.Lib.Forms.Weight
public import UniformLSI.Lib.Sparse.Hess

/-!
# Smoothness and curvature of the energy of a slice

The energy `H(u) = λ ∑_{a<b} g(u_a - u_b)` and the exterior field `U(u) = λ ∑_a ∑_{j ∉ S} g(u_a - x_j)`
on `Config d m`: both are smooth, and the cover Hessian of `U` is block diagonal.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Forms

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.Sparse

noncomputable section

variable {d m N : ℕ}

/-- the coefficient vector of `u ↦ u a` -/
def singσ (a : Fin m) : Fin m → ℤ := fun k => if k = a then 1 else 0

/-- the coefficient vector of `u ↦ u i - u j` -/
def diffσ (i j : Fin m) : Fin m → ℤ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)

theorem sum_singσ (a : Fin m) (u : Config d m) : ∑ l, singσ a l • u l = u a := by
  simp [singσ, ite_smul, Finset.sum_ite_eq']

theorem termT_single (g : Torus d → ℝ) (x : Torus d) (a : Fin m) (u : Config d m) :
    termT g (-x) (singσ a) u = g (u a - x) := by
  unfold termT
  rw [sum_singσ, neg_add_eq_sub]

theorem termT_diff (g : Torus d → ℝ) (i j : Fin m) (u : Config d m) :
    termT g 0 (diffσ i j) u = g (u i - u j) := by
  unfold termT
  simp [diffσ, sub_smul, Finset.sum_sub_distrib, ite_smul, Finset.sum_ite_eq']

theorem isSmoothTest_pairEnergy {g : Torus d → ℝ}
    (hG : IsSmoothTest fun Y : Config d 1 => g (Y 0)) :
    IsSmoothTest fun u : Config d m => pairEnergy g u := by
  unfold pairEnergy
  refine isSmoothTest_sum _ fun i _ => isSmoothTest_sum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    have e : (fun u : Config d m => g (u i - u j)) = termT g 0 (diffσ i j) :=
      funext fun u => (termT_diff g i j u).symm
    rw [e]
    exact isSmoothTest_termT (m := m) hG 0 (diffσ i j)
  · simp only [h, ↓reduceIte]
    exact contDiff_const

theorem isSmoothTest_mixedE {g : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => g (Y 0))
    (τ : Fin m → Fin N) (X : Config d N) : IsSmoothTest fun u : Config d m => mixedE g τ X u := by
  unfold mixedE
  refine isSmoothTest_sum _ fun a _ => isSmoothTest_sum _ fun j _ => ?_
  have e : (fun u : Config d m => g (u a - X j)) = termT g (-X j) (singσ a) :=
    funext fun u => (termT_single g (X j) a u).symm
  rw [e]
  exact isSmoothTest_termT (m := m) hG _ _

theorem isSmoothTest_const_mul' {f : Config d m → ℝ} (hf : IsSmoothTest f) (r : ℝ) :
    IsSmoothTest fun u => r * f u := contDiff_const.mul hf

theorem hessEntry_mixedE {g : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => g (Y 0))
    (lam : ℝ) (τ : Fin m → Fin N) (X : Config d N) (u : Config d m) (k k' : Fin m)
    (p p' : Fin d) :
    hessEntry (fun u : Config d m => lam * mixedE g τ X u) u (k, p) (k', p') =
      lam * (if k = k' then ∑ j ∈ extSet τ, hessT g (u k - X j) p p' else 0) := by
  classical
  have hs : ∀ a : Fin m, ∀ j : Fin N, IsSmoothTest fun u : Config d m =>
      termT g (-X j) (singσ a) u := fun a j => isSmoothTest_termT hG _ _
  have hsum : ∀ a : Fin m, IsSmoothTest fun u : Config d m =>
      ∑ j ∈ extSet τ, termT g (-X j) (singσ a) u :=
    fun a => isSmoothTest_sum _ fun j _ => hs a j
  have e : (fun u : Config d m => lam * mixedE g τ X u) = fun u : Config d m =>
      lam * ∑ a, ∑ j ∈ extSet τ, termT g (-X j) (singσ a) u := by
    funext u
    unfold mixedE
    simp only [termT_single]
  rw [e, hessEntry_const_mul lam (isSmoothTest_sum _ fun a _ => hsum a),
    hessEntry_sum (f := fun a u => ∑ j ∈ extSet τ, termT g (-X j) (singσ a) u) _ (fun a _ => hsum a)]
  congr 1
  have e2 : ∀ a : Fin m, hessEntry (fun u : Config d m => ∑ j ∈ extSet τ, termT g (-X j) (singσ a) u)
      u (k, p) (k', p') = ∑ j ∈ extSet τ, ((singσ a k : ℤ) : ℝ) * ((singσ a k' : ℤ) : ℝ) *
        hessT g (u a - X j) p p' := by
    intro a
    rw [hessEntry_sum _ (fun j _ => hs a j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hessEntry_termT hG, sum_singσ, neg_add_eq_sub]
  simp_rw [e2]
  rw [Finset.sum_comm]
  by_cases hkk : k = k'
  · subst hkk
    simp only [ite_true]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [singσ]
    · intro a _ ha
      simp [singσ, ha.symm]
    · simp
  · simp only [hkk, ite_false]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : k = a
    · have : k' ≠ a := fun h => hkk (h1.trans h.symm)
      simp [singσ, this]
    · simp [singσ, h1]

/-- the contraction of the block-diagonal `B` with the Hessian of the exterior field -/
theorem contract_mixedE {g : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => g (Y 0))
    (lam : ℝ) (τ : Fin m → Fin N) (X : Config d N) (u : Config d m)
    {B : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} {M : ℝ} {qa : Fin m → ℝ}
    (hdiag : ∀ (i : Fin m) (p p' : Fin d), B (i, p) (i, p') = if p = p' then M / qa i else 0) :
    ∑ c, ∑ c', B c c' * hessEntry (fun u : Config d m => lam * mixedE g τ X u) u c c' =
      ∑ a, M / qa a * lam * ∑ j ∈ extSet τ, ∑ p, hessT g (u a - X j) p p := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ p : Fin d, ∑ c' : Fin m × Fin d,
      B (k, p) c' * hessEntry (fun u : Config d m => lam * mixedE g τ X u) u (k, p) c' =
      M / qa k * lam * ∑ j ∈ extSet τ, hessT g (u k - X j) p p := by
    intro p
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp only [hessEntry_mixedE hG, hdiag, ite_true]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [hessEntry_mixedE hG]
      simp [Ne.symm hk']
    · simp
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]

end

end UniformLSI.Lib.Forms
