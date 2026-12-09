module

public import Mathlib
public import UniformLSI.Lib.Forms.Slice
public import UniformLSI.Lib.MobCurv.MobRow
public import UniformLSI.Lib.MobCurv.MobE2
public import UniformLSI.Lib.ReplGap.Basic

/-!
# Factorization of the Gibbs weight along a slice

For an even interaction `g`, the pair energy of `slice τ X u` splits into the energy of the
selected labels `u`, the mixed energy against the exterior labels, and an exterior constant.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Forms

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.MobCurv

noncomputable section

variable {d m N : ℕ}

/-- the labels outside the range of `τ` -/
def extSet (τ : Fin m → Fin N) : Finset (Fin N) := (Finset.univ.image τ)ᶜ

/-- the mixed energy `∑_a ∑_{j ∉ S} g (u_a - x_j)` -/
def mixedE (g : Torus d → ℝ) (τ : Fin m → Fin N) (X : Config d N) (u : Config d m) : ℝ :=
  ∑ a, ∑ j ∈ extSet τ, g (u a - X j)

/-- the exterior energy constant -/
def extE (g : Torus d → ℝ) (τ : Fin m → Fin N) (X : Config d N) : ℝ :=
  ((∑ i ∈ extSet τ, ∑ j ∈ extSet τ, g (X i - X j)) - (extSet τ).card * g 0) / 2

theorem two_pairEnergy {g : Torus d → ℝ} (hg : ∀ x, g (-x) = g x) {n : ℕ} (Y : Config d n) :
    2 * pairEnergy g Y = (∑ i, ∑ j, g (Y i - Y j)) - n * g 0 := by
  classical
  have hsym : ∀ i j : Fin n, g (Y i - Y j) = g (Y j - Y i) := fun i j => by
    rw [← neg_sub, hg]
  have h1 := sum_ordered_all (fun i j => g (Y i - Y j)) hsym
  rw [pairEnergy_eq, ← sum_pairs_eq (fun i j => g (Y i - Y j)), ← h1]
  have h2 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, g (Y i - Y j) =
      (∑ j, g (Y i - Y j)) - g 0 := fun i => by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_self]
  simp only [h2, Finset.sum_sub_distrib]
  simp

theorem card_extSet {τ : Fin m → Fin N} (hτ : Function.Injective τ) :
    ((extSet τ).card : ℝ) = N - m := by
  unfold extSet
  rw [Finset.card_compl, Finset.card_image_of_injective _ hτ]
  simp only [Finset.card_univ, Fintype.card_fin]
  have : m ≤ N := by
    have := Fintype.card_le_of_injective τ hτ
    simpa using this
  push_cast [Nat.cast_sub this]
  ring

theorem sum_split {τ : Fin m → Fin N} (hτ : Function.Injective τ) (f : Fin N → ℝ) :
    ∑ i, f i = ∑ a : Fin m, f (τ a) + ∑ i ∈ extSet τ, f i := by
  classical
  unfold extSet
  rw [← Finset.sum_add_sum_compl (Finset.univ.image τ) f,
    Finset.sum_image (fun x _ y _ h => hτ h)]

theorem pairEnergy_slice {g : Torus d → ℝ} (hg : ∀ x, g (-x) = g x) {τ : Fin m → Fin N}
    (hτ : Function.Injective τ) (X : Config d N) (u : Config d m) :
    pairEnergy g (slice τ X u) = pairEnergy g u + mixedE g τ X u + extE g τ X := by
  classical
  have hY1 : ∀ a, slice τ X u (τ a) = u a := slice_tau hτ X u
  have hY2 : ∀ j ∈ extSet τ, slice τ X u j = X j := fun j hj =>
    slice_not (fun l hl => by
      unfold extSet at hj
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
      exact hj l hl) X u
  have hev : ∀ x y : Torus d, g (x - y) = g (y - x) := fun x y => by rw [← neg_sub, hg]
  have hDD : (∑ i, ∑ j, g (slice τ X u i - slice τ X u j)) =
      (∑ a, ∑ b, g (u a - u b)) + 2 * mixedE g τ X u + ∑ i ∈ extSet τ, ∑ j ∈ extSet τ, g (X i - X j) := by
    rw [sum_split hτ]
    have e1 : ∀ i, ∑ j, g (slice τ X u i - slice τ X u j) =
        ∑ b, g (slice τ X u i - u b) + ∑ j ∈ extSet τ, g (slice τ X u i - X j) := by
      intro i
      rw [sum_split hτ]
      congr 1
      · exact Finset.sum_congr rfl fun b _ => by rw [hY1]
      · exact Finset.sum_congr rfl fun j hj => by rw [hY2 j hj]
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have t1 : ∑ a, ∑ b, g (slice τ X u (τ a) - u b) = ∑ a, ∑ b, g (u a - u b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hY1]
    have t2 : ∑ a, ∑ j ∈ extSet τ, g (slice τ X u (τ a) - X j) = mixedE g τ X u :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [hY1]
    have t3 : ∑ i ∈ extSet τ, ∑ b, g (slice τ X u i - u b) = mixedE g τ X u := by
      rw [Finset.sum_comm]
      unfold mixedE
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i hi => ?_
      rw [hY2 i hi, hev]
    have t4 : ∑ i ∈ extSet τ, ∑ j ∈ extSet τ, g (slice τ X u i - X j) =
        ∑ i ∈ extSet τ, ∑ j ∈ extSet τ, g (X i - X j) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => by rw [hY2 i hi]
    rw [t1, t2, t3, t4]
    ring
  have h1 := two_pairEnergy hg (slice τ X u)
  have h2 := two_pairEnergy hg u
  have h3 := card_extSet hτ
  unfold extE
  have hN : (N : ℝ) = m + (extSet τ).card := by rw [h3]; ring
  rw [hDD, hN] at h1
  linarith [h1, h2]

theorem gibbsWeight_slice {g : Torus d → ℝ} (hg : ∀ x, g (-x) = g x) {τ : Fin m → Fin N}
    (hτ : Function.Injective τ) (β : ℝ) (q : Fin N → Torus d → ℝ) (X : Config d N)
    (u : Config d m) :
    gibbsWeight g β q (slice τ X u) =
      (Real.exp (-(β / N) * extE g τ X) * ∏ k ∈ extSet τ, q k (X k)) *
        ((∏ a, q (τ a) (u a)) *
          Real.exp (-((β / N) * pairEnergy g u + (β / N) * mixedE g τ X u))) := by
  classical
  unfold gibbsWeight
  rw [pairEnergy_slice hg hτ]
  have hprod : ∏ i, q i (slice τ X u i) = (∏ a, q (τ a) (u a)) * ∏ k ∈ extSet τ, q k (X k) := by
    unfold extSet
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image τ), Finset.prod_image (fun x _ y _ h => hτ h)]
    congr 1
    · exact Finset.prod_congr rfl fun a _ => by rw [slice_tau hτ]
    · exact Finset.prod_congr rfl fun k hk => by
        rw [slice_not (fun l hl => ?_)]
        simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
        exact hk l hl
  rw [hprod]
  have hexp : Real.exp (-(β / N) * (pairEnergy g u + mixedE g τ X u + extE g τ X)) =
      Real.exp (-(β / N) * extE g τ X) *
        Real.exp (-((β / N) * pairEnergy g u + (β / N) * mixedE g τ X u)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

end

end UniformLSI.Lib.Forms
