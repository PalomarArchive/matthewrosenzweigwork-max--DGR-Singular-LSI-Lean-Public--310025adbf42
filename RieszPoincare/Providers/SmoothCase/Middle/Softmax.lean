module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option autoImplicit false

/-!
# Exponentially weighted cube selection (`eq:middle#softmax-selection`, source L942–L963)

For a finite nonempty index set `S` of size `n`, reals `x_Q` and a temperature `T > 0`, the
Gibbs weights `p_Q = e^{T x_Q} / ∑_{Q'} e^{T x_{Q'}}` satisfy

  `∑_Q p_Q x_Q ≥ max_Q x_Q - (log n) / T`.

Route (source L951–L963): `log ∑ e^{T x} = T ∑ p x - ∑ p log p`, `T max x ≤ log ∑ e^{T x}`, and
the entropy bound `-∑ p log p ≤ log n` (Jensen for the concave `log`).
-/

open Real Finset

namespace RieszPoincare.Providers.SmoothCase.Middle

/-- Entropy bound `-∑ p log p ≤ log n` for a probability vector with positive entries. -/
theorem neg_sum_mul_log_le_log_card {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ Q ∈ S, 0 < p Q) (h1 : ∑ Q ∈ S, p Q = 1) :
    -∑ Q ∈ S, p Q * log (p Q) ≤ log S.card := by
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := S) (w := p)
    (p := fun Q => (p Q)⁻¹) (fun Q hQ => (hp Q hQ).le) h1
    (fun Q hQ => Set.mem_Ioi.2 (inv_pos.2 (hp Q hQ)))
  have hsum : ∑ Q ∈ S, p Q • (p Q)⁻¹ = S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [smul_eq_mul, mul_inv_cancel₀ (hp Q hQ).ne']
    simp
  rw [hsum] at hJ
  have hl : ∑ Q ∈ S, p Q • log (p Q)⁻¹ = -∑ Q ∈ S, p Q * log (p Q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [smul_eq_mul, Real.log_inv]; ring
  linarith

/-- **Softmax selection** (`eq:middle#softmax-selection`):
`∑_Q p_Q x_Q ≥ x_{Q₀} - (log n)/T` for every `Q₀ ∈ S`, `p_Q = e^{T x_Q}/∑ e^{T x}`. -/
theorem softmax_ge {ι : Type*} (S : Finset ι) (x : ι → ℝ) {T : ℝ} (hT : 0 < T) {Q₀ : ι}
    (hQ₀ : Q₀ ∈ S) :
    x Q₀ - log S.card / T ≤
      ∑ Q ∈ S, Real.exp (T * x Q) / (∑ Q' ∈ S, Real.exp (T * x Q')) * x Q := by
  set Z := ∑ Q' ∈ S, Real.exp (T * x Q') with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun Q _ => Real.exp_pos _) ⟨Q₀, hQ₀⟩
  set p : ι → ℝ := fun Q => Real.exp (T * x Q) / Z with hp
  have hp0 : ∀ Q ∈ S, 0 < p Q := fun Q _ => div_pos (Real.exp_pos _) hZpos
  have hp1 : ∑ Q ∈ S, p Q = 1 := by
    simp only [p]
    rw [← Finset.sum_div, div_self hZpos.ne']
  have hlogp : ∀ Q, log (p Q) = T * x Q - log Z := fun Q => by
    simp only [p]
    rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  -- `T ∑ p x = log Z + ∑ p log p`
  have hid : T * ∑ Q ∈ S, p Q * x Q = log Z + ∑ Q ∈ S, p Q * log (p Q) := by
    simp_rw [hlogp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul,
      Finset.mul_sum]
    ring_nf
  have hent := neg_sum_mul_log_le_log_card S p hp0 hp1
  have hmax : T * x Q₀ ≤ log Z := by
    rw [← Real.log_exp (T * x Q₀)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun Q => Real.exp (T * x Q)) (fun Q _ => (Real.exp_pos _).le)
        hQ₀)
  have key : T * (x Q₀ - log S.card / T) ≤ T * ∑ Q ∈ S, p Q * x Q := by
    rw [mul_sub, mul_div_cancel₀ _ hT.ne']
    linarith
  exact le_of_mul_le_mul_left key hT

end RieszPoincare.Providers.SmoothCase.Middle
