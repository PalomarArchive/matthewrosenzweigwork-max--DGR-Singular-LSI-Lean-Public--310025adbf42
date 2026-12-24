module

public import Mathlib

/-!
# Product weights of independent inclusions

For `p : Fin N → [0,1]` and `ω : Fin N → Bool` put `π_ω = ∏ᵢ r(pᵢ, ωᵢ)` with `r(x, true) = x`,
`r(x, false) = 1 - x`.  Then `∑_ω π_ω = 1`, `∑_ω π_ω #{i : ωᵢ} = ∑ᵢ pᵢ`, and the Fisher
information of the product is the sum of the Fisher informations:
`∑_ω ‖∇π_ω‖² / (π_ω + δ) ≤ ∑ᵢ ‖∇pᵢ‖² / (pᵢ(1 - pᵢ))` (zero denominators give zero quotients),
provided `∇pᵢ = 0` wherever `pᵢ ∈ {0, 1}`.
-/

@[expose] public section

open Finset

namespace UniformLSI.Lib.HighRow

noncomputable section

/-- `r(x, true) = x`, `r(x, false) = 1 - x`. -/
def rr (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- The derivative of `r(·, b)` along `g`. -/
def sv {E : Type*} [AddCommGroup E] (g : E) (b : Bool) : E := if b then g else -g

@[simp] theorem rr_true (x : ℝ) : rr x true = x := rfl
@[simp] theorem rr_false (x : ℝ) : rr x false = 1 - x := rfl
@[simp] theorem sv_true {E : Type*} [AddCommGroup E] (g : E) : sv g true = g := rfl
@[simp] theorem sv_false {E : Type*} [AddCommGroup E] (g : E) : sv g false = -g := rfl

theorem rr_nonneg {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (b : Bool) : 0 ≤ rr x b := by
  cases b <;> simp [rr] <;> linarith [hx.1, hx.2]

theorem rr_le_one {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (b : Bool) : rr x b ≤ 1 := by
  cases b <;> simp [rr] <;> linarith [hx.1, hx.2]

variable {N : ℕ}

/-- Sums of products over `Bool`-valued tuples factorize. -/
theorem sum_prod_bool (h : Fin N → Bool → ℝ) :
    ∑ ω : Fin N → Bool, ∏ i, h i (ω i) = ∏ i, (h i true + h i false) := by
  have := Finset.prod_univ_sum (fun _ : Fin N => (univ : Finset Bool)) h
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_congr rfl fun i _ => Fintype.sum_bool _

theorem sum_prodW (p : Fin N → ℝ) : ∑ ω : Fin N → Bool, ∏ i, rr (p i) (ω i) = 1 := by
  rw [sum_prod_bool]
  exact Finset.prod_eq_one fun i _ => by simp

theorem prodW_nonneg {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : Fin N → Bool) :
    0 ≤ ∏ i, rr (p i) (ω i) :=
  Finset.prod_nonneg fun i _ => rr_nonneg (hp i) _

/-- One-coordinate marginal. -/
theorem sum_prodW_mul (p : Fin N → ℝ) (i : Fin N) (F : Bool → ℝ) :
    ∑ ω : Fin N → Bool, (∏ k, rr (p k) (ω k)) * F (ω i) = p i * F true + (1 - p i) * F false := by
  have h1 : ∀ ω : Fin N → Bool, (∏ k, rr (p k) (ω k)) * F (ω i) =
      ∏ k, (rr (p k) (ω k) * (if k = i then F (ω k) else 1)) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [h1]
  rw [sum_prod_bool (fun k b => rr (p k) b * (if k = i then F b else 1))]
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- `∑_ω π_ω #{i : ωᵢ} = ∑ᵢ pᵢ`. -/
theorem sum_prodW_card (p : Fin N → ℝ) :
    ∑ ω : Fin N → Bool, (∏ k, rr (p k) (ω k)) *
      ((univ.filter fun i => ω i = true).card : ℝ) = ∑ i, p i := by
  have h1 : ∀ ω : Fin N → Bool, ((univ.filter fun i => ω i = true).card : ℝ) =
      ∑ i, (if ω i = true then (1 : ℝ) else 0) := fun ω => by
    rw [Finset.sum_boole]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_prodW_mul p i (fun b => if b = true then (1 : ℝ) else 0)]
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Variance of a sum of independent centred terms.** -/
theorem sum_prod_norm_sq : ∀ (N : ℕ) (r : Fin N → Bool → ℝ) (y : Fin N → Bool → E),
    (∀ i, r i true + r i false = 1) → (∀ i, r i true • y i true + r i false • y i false = 0) →
    ∑ ω : Fin N → Bool, (∏ i, r i (ω i)) * ‖∑ i, y i (ω i)‖ ^ 2 =
      ∑ i, (r i true * ‖y i true‖ ^ 2 + r i false * ‖y i false‖ ^ 2)
  | 0, r, y, _, _ => by simp
  | N + 1, r, y, hr, hy => by
    have ih := sum_prod_norm_sq N (fun i => r i.succ) (fun i => y i.succ) (fun i => hr _)
      (fun i => hy _)
    set π' : (Fin N → Bool) → ℝ := fun ω => ∏ i, r i.succ (ω i) with hπ'
    set Y' : (Fin N → Bool) → E := fun ω => ∑ i, y i.succ (ω i) with hY'
    have hs1 : ∑ ω, π' ω = 1 := by
      rw [hπ', sum_prod_bool]
      exact Finset.prod_eq_one fun i _ => hr _
    set M : E := ∑ ω, π' ω • Y' ω with hM
    have key : ∀ a : E, ∑ ω, π' ω * ‖a + Y' ω‖ ^ 2 =
        ‖a‖ ^ 2 + 2 * inner ℝ a M + ∑ ω, π' ω * ‖Y' ω‖ ^ 2 := by
      intro a
      simp_rw [norm_add_sq_real, mul_add, Finset.sum_add_distrib]
      rw [hM, inner_sum, ← Finset.sum_mul, hs1, one_mul, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [real_inner_smul_right]; ring
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    have e2 : ∀ (b : Bool) (ω : Fin N → Bool),
        (∏ i, r i ((Fin.consEquiv (fun _ : Fin (N + 1) => Bool)) (b, ω) i)) *
          ‖∑ i, y i ((Fin.consEquiv (fun _ : Fin (N + 1) => Bool)) (b, ω) i)‖ ^ 2 =
        r 0 b * (π' ω * ‖y 0 b + Y' ω‖ ^ 2) := fun b ω => by
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, hπ', hY']
      ring
    simp_rw [e2]
    simp_rw [← Finset.mul_sum]
    simp_rw [key]
    rw [Fintype.sum_bool, ih, Fin.sum_univ_succ]
    have hy0 : inner ℝ (r 0 true • y 0 true + r 0 false • y 0 false) M = 0 := by
      rw [hy 0, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hy0
    have hr0 := hr 0
    linear_combination (2 : ℝ) * hy0 + (∑ i : Fin N, (r i.succ true * ‖y i.succ true‖ ^ 2 +
      r i.succ false * ‖y i.succ false‖ ^ 2)) * hr0

/-- **Fisher information of the product weights.** -/
theorem fisher_sum_le (p : Fin N → ℝ) (g : Fin N → E) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hg : ∀ i, (p i = 0 ∨ p i = 1) → g i = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∑ ω : Fin N → Bool,
        ‖∑ i, (∏ j ∈ univ.erase i, rr (p j) (ω j)) • sv (g i) (ω i)‖ ^ 2 /
          (∏ j, rr (p j) (ω j) + δ) ≤
      ∑ i, ‖g i‖ ^ 2 / (p i * (1 - p i)) := by
  set y : Fin N → Bool → E := fun i b => (rr (p i) b)⁻¹ • sv (g i) b with hy
  have hs : ∀ i b, sv (g i) b = rr (p i) b • y i b := by
    intro i b
    by_cases h0 : rr (p i) b = 0
    · have hgi : g i = 0 := hg i (by cases b <;> simp [rr] at h0 <;> [right; left] <;> linarith)
      simp [hy, hgi, sv]
    · rw [hy]; simp only; rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hD : ∀ ω : Fin N → Bool, ∑ i, (∏ j ∈ univ.erase i, rr (p j) (ω j)) • sv (g i) (ω i) =
      (∏ j, rr (p j) (ω j)) • ∑ i, y i (ω i) := by
    intro ω
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs, smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hterm : ∀ ω : Fin N → Bool,
      ‖∑ i, (∏ j ∈ univ.erase i, rr (p j) (ω j)) • sv (g i) (ω i)‖ ^ 2 /
          (∏ j, rr (p j) (ω j) + δ) ≤
        (∏ j, rr (p j) (ω j)) * ‖∑ i, y i (ω i)‖ ^ 2 := by
    intro ω
    have hπ := prodW_nonneg hp ω
    set π := ∏ j, rr (p j) (ω j)
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_nonneg hπ, div_le_iff₀ (by linarith)]
    have : 0 ≤ π * ‖∑ i, y i (ω i)‖ ^ 2 * δ := by positivity
    nlinarith
  refine (Finset.sum_le_sum fun ω _ => hterm ω).trans (le_of_eq ?_)
  rw [sum_prod_norm_sq N (fun i b => rr (p i) b) y (fun i => by simp)
    (fun i => by rw [← hs, ← hs]; simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).1.eq_or_lt with h0 | h0
  · have hgi : g i = 0 := hg i (Or.inl h0.symm)
    simp [hy, hgi, sv]
  rcases (hp i).2.eq_or_lt with h1 | h1
  · have hgi : g i = 0 := hg i (Or.inr h1)
    simp [hy, hgi, sv]
  have hq : 0 < 1 - p i := by linarith
  simp only [hy, rr_true, rr_false, sv_true, sv_false, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_inv, abs_of_pos h0, abs_of_pos hq]
  field_simp
  ring

end

end UniformLSI.Lib.HighRow
