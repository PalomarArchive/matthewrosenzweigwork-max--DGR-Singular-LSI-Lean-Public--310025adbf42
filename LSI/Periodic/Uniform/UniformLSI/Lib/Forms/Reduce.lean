module

public import Mathlib
public import UniformLSI.Lib.Forms.Inner

/-!
# Reduction of selected-label sums to slices

Bookkeeping for the order embedding `τ = S.orderEmbOfFin`: sums over `S` become sums over `Fin m`,
labeled gradients of a slice are labeled gradients of the full function, and a slice-wise
inequality integrates to a global one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Forms

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState
  UniformLSI.Lib.MobCurv

noncomputable section

variable {d m N : ℕ}

theorem sum_over_S (S : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ i ∈ S, f i = ∑ a : Fin S.card, f (S.orderEmbOfFin rfl a) := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_image (fun x _ y _ h => (S.orderEmbOfFin rfl).injective h)]

theorem pairs_over_S (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S with i < j, f i j =
      ∑ a : Fin S.card, ∑ b ∈ Finset.Ioi a, f (S.orderEmbOfFin rfl a) (S.orderEmbOfFin rfl b) := by
  classical
  rw [sum_over_S S]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter, sum_over_S S]
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun b : Fin S.card =>
      S.orderEmbOfFin rfl a < S.orderEmbOfFin rfl b) = Finset.Ioi a := by
    ext b
    simp [(S.orderEmbOfFin rfl).lt_iff_lt]
  rw [this]

theorem labeledGradient_apply {v : Config d N → ℝ} (hv : IsSmoothTest v) (Y : Config d N)
    (i : Fin N) (c : Fin d) : labeledGradient v hv Y (i, c) = gradEntry v Y (i, c) := by
  simp [labeledGradient, gradEntry, Lib.Poincare.gradient_apply]

theorem slice_ineq {τ : Fin m → Fin N} (hτ : Function.Injective τ) {G1 G2 G3 : Config d N → ℝ}
    (h1 : BM G1) (h2 : BM G2) (h3 : BM G3) (c2 c3 : ℝ)
    (h : ∀ X, ∫ u, G1 (slice τ X u) ∂configHaar d m ≤
      c2 * ∫ u, G2 (slice τ X u) ∂configHaar d m + c3 * ∫ u, G3 (slice τ X u) ∂configHaar d m) :
    ∫ X, G1 X ∂configHaar d N ≤
      c2 * ∫ X, G2 X ∂configHaar d N + c3 * ∫ X, G3 X ∂configHaar d N := by
  have hb : ∀ {G : Config d N → ℝ}, BM G →
      Integrable (fun X => ∫ u, G (slice τ X u) ∂configHaar d m) (configHaar d N) := fun hG =>
    (BM.integral_right (ν := configHaar d m) (hG.comp (measurable_slice τ))).integrable
  rw [integral_slice hτ h1, integral_slice hτ h2, integral_slice hτ h3, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hb h2).const_mul _) ((hb h3).const_mul _)]
  exact integral_mono (hb h1) (((hb h2).const_mul _).add ((hb h3).const_mul _)) h

theorem slice_energy (g : Torus d → ℝ) (S : Finset (Fin N)) (X : Config d N)
    (u : Config d S.card) :
    ∑ i ∈ S, ∑ j ∈ S with i < j,
        g (slice (⇑(S.orderEmbOfFin rfl)) X u i - slice (⇑(S.orderEmbOfFin rfl)) X u j) =
      pairEnergy g u := by
  have hτ : Function.Injective (⇑(S.orderEmbOfFin rfl)) := (S.orderEmbOfFin rfl).injective
  rw [pairs_over_S S (fun i j => g (slice (⇑(S.orderEmbOfFin rfl)) X u i -
    slice (⇑(S.orderEmbOfFin rfl)) X u j)), pairEnergy_eq g u]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [slice_tau hτ, slice_tau hτ]

theorem slice_grad {v : Config d N → ℝ} (hv : IsSmoothTest v) (S : Finset (Fin N))
    (X : Config d N) (u : Config d S.card) :
    ∑ i ∈ S, ∑ c : Fin d, gradEntry v (slice (⇑(S.orderEmbOfFin rfl)) X u) (i, c) ^ 2 =
      ∑ l, ∑ c : Fin d,
        gradEntry (fun u : Config d S.card => v (slice (⇑(S.orderEmbOfFin rfl)) X u)) u (l, c) ^ 2 := by
  have hτ : Function.Injective (⇑(S.orderEmbOfFin rfl)) := (S.orderEmbOfFin rfl).injective
  rw [sum_over_S S (fun i => ∑ c : Fin d, gradEntry v (slice (⇑(S.orderEmbOfFin rfl)) X u) (i, c) ^ 2)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [gradEntry_slice hτ hv X u l c]

end

end UniformLSI.Lib.Forms
