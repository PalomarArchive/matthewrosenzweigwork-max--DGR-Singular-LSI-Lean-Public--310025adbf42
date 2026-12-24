module

public import Mathlib
public import UniformLSI.Lib.HighRow.Extend
public import UniformLSI.Lib.HighRow.Grad
public import UniformLSI.Lib.HighRow.Rows
public import UniformLSI.Lib.SelSeeds.Meas

/-!
# Assembly of the high-row bound at fixed parameters

Apply the internal form (extended to Lipschitz tests) to `f √(π_ω + δ)` with `S = {i : ωᵢ}` and
sum over `ω`: the left sides dominate `⅛ ∫ f² ∑ᵢ 1{tᵢ > H}(1 + tᵢ)` (`Rows`), the gradient sides
are controlled by `2(1 + 2^N δ) ∫ ‖∇f‖² + ½ ∫ f² ∑ᵢ ‖∇pᵢ‖²/(pᵢ(1-pᵢ))` (`Grad`, `Product`), and the
mass sides by `∫ f² ∑ᵢ pᵢ + δ N 2^N ∫ f²`.  Finally `δ → 0`.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.HighRow

open UniformLSI UniformLSI.Lib.Seeds UniformLSI.Lib.GroundState

noncomputable section

variable {d N : ℕ}

/-- Included vertices of `ω`. -/
def incl (ω : Fin N → Bool) : Finset (Fin N) := univ.filter fun i => ω i = true

/-- `H_S = λ ∑_{i<j ∈ S} G(x_i - x_j)`. -/
def pairPot (G : Torus d → ℝ) (lam : ℝ) (S : Finset (Fin N)) (X : Config d N) : ℝ :=
  lam * ∑ i ∈ S, ∑ j ∈ S with i < j, G (X i - X j)

/-- The high-row weight `∑ᵢ 1{tᵢ > H}(1 + tᵢ)`. -/
def highW (G : Torus d → ℝ) (lam : ℝ) (k : ℕ) (H : ℝ) (X : Config d N) : ℝ :=
  ∑ i, (if H < rowTail G lam k univ X i then 1 + rowTail G lam k univ X i else 0)

/-- The Fisher density `∑ᵢ ‖∇pᵢ‖² / (pᵢ(1 - pᵢ))`. -/
def fishD (p : Fin N → Config d N → ℝ) (X : Config d N) : ℝ :=
  ∑ i, ‖covGrad (p i) X‖ ^ 2 / (p i X * (1 - p i X))

theorem measurable_of_isSmoothTest {f : Config d N → ℝ} (hf : IsSmoothTest f) : Measurable f := by
  have e : f = (f ∘ coverProj) ∘ coverRep := funext fun X => by
    simp [Calculus.coverProj_coverRep]
  rw [e]
  exact hf.continuous.measurable.comp Calculus.measurable_coverRep

theorem measurable_rr {g : Config d N → ℝ} (hg : Measurable g) (b : Bool) :
    Measurable fun X => rr (g X) b := by
  cases b
  · exact measurable_const.sub hg
  · exact hg

theorem measurable_pw {p : Fin N → Config d N → ℝ} (hpm : ∀ i, Measurable (p i))
    (ω : Fin N → Bool) : Measurable (pw p ω) :=
  Finset.measurable_prod univ fun i _ => measurable_rr (hpm i) (ω i)

theorem measurable_pairPot {G : Torus d → ℝ} (hGm : Measurable G) (lam : ℝ)
    (S : Finset (Fin N)) : Measurable (pairPot G lam S) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    hGm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))

theorem pairPot_nonneg {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Finset (Fin N)) (X : Config d N) : 0 ≤ pairPot G lam S X :=
  mul_nonneg hlam (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hG0 _)

theorem pairPot_le {G : Torus d → ℝ} {MG : ℝ} (hGb : ∀ x, G x ≤ MG) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Finset (Fin N)) (X : Config d N) :
    pairPot G lam S X ≤ lam * ∑ i ∈ S, ∑ j ∈ S with i < j, MG :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ => hGb _) hlam

theorem sum_sq_le_norm_sq (x : Cover d N) (S : Finset (Fin N)) :
    ∑ i ∈ S, ∑ c : Fin d, x (i, c) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => sum_nonneg fun c _ => sq_nonneg _)

/-- Seeds at `0` or `1` have vanishing cover gradient. -/
theorem covGrad_eq_zero_of_extreme {g : Config d N → ℝ} (h01 : ∀ X, 0 ≤ g X ∧ g X ≤ 1)
    {X : Config d N} (h : g X = 0 ∨ g X = 1) : covGrad g X = 0 := by
  unfold covGrad gradient
  have hy : (g ∘ coverProj) (coverRep X) = g X := by simp [Calculus.coverProj_coverRep]
  rcases h with h | h
  · have hm : IsLocalMin (g ∘ coverProj) (coverRep X) :=
      Filter.Eventually.of_forall fun z => by rw [hy, h]; exact (h01 _).1
    rw [hm.fderiv_eq_zero, map_zero]
  · have hm : IsLocalMax (g ∘ coverProj) (coverRep X) :=
      Filter.Eventually.of_forall fun z => by rw [hy, h]; exact (h01 _).2
    rw [hm.fderiv_eq_zero, map_zero]

theorem rowTail_nonneg' {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : ℕ) (X : Config d N) (i : Fin N) : 0 ≤ rowTail G lam k univ X i :=
  rowAfter_nonneg k _ _ fun _ => mul_nonneg hlam (hG0 _)

theorem highW_nonneg {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : ℕ) (H : ℝ) (X : Config d N) : 0 ≤ highW G lam k H X := by
  refine sum_nonneg fun i _ => ?_
  split_ifs
  · linarith [rowTail_nonneg' hG0 hlam k X i]
  · exact le_rfl

/-- **Left sides**: the high-row weight is carried by the included pairs. -/
theorem highW_le_sum {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGs : ∀ x, G (-x) = G x)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : Doubling G D) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    {p : Fin N → Config d N → ℝ} (h01 : ∀ i X, 0 ≤ p i X ∧ p i X ≤ 1) {T H : ℝ} (hT : 1 ≤ T)
    (hH : (4 * D + 5) * T ≤ H) (hone : ∀ i X, 2 * T ≤ rowTail G lam k univ X i → p i X = 1)
    (X : Config d N) :
    highW G lam k H X ≤ 8 * ∑ ω : Fin N → Bool, pairPot G lam (incl ω) X * pw p ω X := by
  have hsum : ∑ ω : Fin N → Bool, pw p ω X = 1 := sum_prodW (fun i => p i X)
  calc highW G lam k H X = highW G lam k H X * ∑ ω : Fin N → Bool, pw p ω X := by
        rw [hsum, mul_one]
    _ = ∑ ω : Fin N → Bool, highW G lam k H X * pw p ω X := mul_sum _ _ _
    _ ≤ ∑ ω : Fin N → Bool, 8 * (pairPot G lam (incl ω) X * pw p ω X) := by
        refine sum_le_sum fun ω _ => ?_
        by_cases h0 : pw p ω X = 0
        · rw [h0]; simp
        have hpos : 0 < pw p ω X := lt_of_le_of_ne (pw_nonneg (fun i => h01 i X) ω) (Ne.symm h0)
        have hinc : ∀ j, 2 * T ≤ rowTail G lam k univ X j → j ∈ incl ω := fun j hj => by
          rw [incl, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          by_contra hω
          apply h0
          unfold pw
          refine prod_eq_zero (mem_univ j) ?_
          rw [Bool.not_eq_true] at hω
          rw [hω, rr_false, hone j X hj, sub_self]
        have hw := weight_le hG0 hGs hD0 hD hlam k X hT hH hinc
        calc highW G lam k H X * pw p ω X ≤ 8 * pairPot G lam (incl ω) X * pw p ω X :=
              mul_le_mul_of_nonneg_right hw hpos.le
          _ = 8 * (pairPot G lam (incl ω) X * pw p ω X) := by ring
    _ = 8 * ∑ ω : Fin N → Bool, pairPot G lam (incl ω) X * pw p ω X := (mul_sum _ _ _).symm

/-- **Gradient sides** at a point where the seeds are differentiable. -/
theorem sum_grad_le (f : Config d N → ℝ) (hf : IsSmoothTest f) {p : Fin N → Config d N → ℝ}
    (h01 : ∀ i X, 0 ≤ p i X ∧ p i X ≤ 1) {δ : ℝ} (hδ : 0 < δ) (X : Config d N)
    (hX : ∀ i, DifferentiableAt ℝ (p i ∘ coverProj) (coverRep X)) :
    ∑ ω : Fin N → Bool, ∑ i ∈ incl ω, ∑ c : Fin d, covGrad (tw p ω δ f) X (i, c) ^ 2 ≤
      2 * (1 + 2 ^ N * δ) * ‖covGrad f X‖ ^ 2 + 1 / 2 * (f X ^ 2 * fishD p X) := by
  have hfd : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X) := (hf.differentiable (by simp)) _
  have h1 := fun ω : Fin N → Bool => (sum_sq_le_norm_sq (covGrad (tw p ω δ f) X) (incl ω)).trans
    (norm_covGrad_tw_sq_le f p ω hδ X hfd hX (fun i => h01 i X))
  refine (sum_le_sum fun ω _ => h1 ω).trans ?_
  rw [sum_add_distrib]
  have hF : ∑ ω : Fin N → Bool,
      ‖∑ i, (∏ j ∈ univ.erase i, rr (p j X) (ω j)) • sv (covGrad (p i) X) (ω i)‖ ^ 2 /
        (pw p ω X + δ) ≤ fishD p X :=
    fisher_sum_le (fun i => p i X) (fun i => covGrad (p i) X) (fun i => h01 i X)
      (fun i hi => covGrad_eq_zero_of_extreme (h01 i) hi) hδ
  have hcard : ∑ _ω : Fin N → Bool, δ = 2 ^ N * δ := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have e1 : ∑ ω : Fin N → Bool, 2 * (pw p ω X + δ) * ‖covGrad f X‖ ^ 2 =
      2 * (1 + 2 ^ N * δ) * ‖covGrad f X‖ ^ 2 := by
    have hs : ∑ ω : Fin N → Bool, pw p ω X = 1 := sum_prodW (fun i => p i X)
    rw [← sum_mul, ← mul_sum, sum_add_distrib, hs, hcard]
  have e2 : ∑ ω : Fin N → Bool, f X ^ 2 / (2 * (pw p ω X + δ)) *
      ‖∑ i, (∏ j ∈ univ.erase i, rr (p j X) (ω j)) • sv (covGrad (p i) X) (ω i)‖ ^ 2 =
      f X ^ 2 / 2 * ∑ ω : Fin N → Bool,
        ‖∑ i, (∏ j ∈ univ.erase i, rr (p j X) (ω j)) • sv (covGrad (p i) X) (ω i)‖ ^ 2 /
          (pw p ω X + δ) := by
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [e1, e2]
  have h2 : f X ^ 2 / 2 * ∑ ω : Fin N → Bool,
      ‖∑ i, (∏ j ∈ univ.erase i, rr (p j X) (ω j)) • sv (covGrad (p i) X) (ω i)‖ ^ 2 /
        (pw p ω X + δ) ≤ f X ^ 2 / 2 * fishD p X :=
    mul_le_mul_of_nonneg_left hF (by positivity)
  linarith

/-- **Mass sides.** -/
theorem sum_mass_le (f : Config d N → ℝ) {p : Fin N → Config d N → ℝ}
    (h01 : ∀ i X, 0 ≤ p i X ∧ p i X ≤ 1) {δ : ℝ} (hδ : 0 < δ) (X : Config d N) :
    ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) * tw p ω δ f X ^ 2 ≤
      f X ^ 2 * ∑ i, p i X + δ * N * 2 ^ N * f X ^ 2 := by
  have htw : ∀ ω, tw p ω δ f X ^ 2 = f X ^ 2 * (pw p ω X + δ) := fun ω => by
    unfold tw
    rw [mul_pow, Real.sq_sqrt (by linarith [pw_nonneg (fun i => h01 i X) ω])]
  simp_rw [htw]
  have h1 : ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) * (f X ^ 2 * (pw p ω X + δ)) =
      f X ^ 2 * (∑ ω : Fin N → Bool, pw p ω X * ((incl ω).card : ℝ)) +
        f X ^ 2 * δ * ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    ring
  have h2 : ∑ ω : Fin N → Bool, pw p ω X * ((incl ω).card : ℝ) = ∑ i, p i X :=
    sum_prodW_card (fun i => p i X)
  have h3 : ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) ≤ N * 2 ^ N := by
    calc ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) ≤ ∑ _ω : Fin N → Bool, (N : ℝ) :=
          sum_le_sum fun ω _ => by
            have := card_le_univ (incl ω)
            rw [Fintype.card_fin] at this
            exact_mod_cast this
      _ = N * 2 ^ N := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  rw [h1, h2]
  have h4 : f X ^ 2 * δ * ∑ ω : Fin N → Bool, ((incl ω).card : ℝ) ≤ f X ^ 2 * δ * (N * 2 ^ N) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

end

end UniformLSI.Lib.HighRow
