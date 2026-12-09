module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Grad
public import UniformLSI.Lib.SelSeeds.Score
public import UniformLSI.Lib.SelSeeds.Lap

/-!
# Branch calculus

Each branch value `R_b = ∑_{j retained} φ_T(a_{j,b})` is a smooth pair sum.  On the `i`th slice
every term satisfies `ΔT_j ≤ λK/(2T) - |∇T_j|²` (`covLap_termFn_le`), hence
`Δ(1 - e^{-R_b}) ≤ |b| λK/(2T) - e^{-R_b}(|∇R_b|² + ∑_j |∇T_j|²)` (`covLap_branch_le`), and the
Fisher weight of the seed probability is at most `max Cθ 0 · e · e^{-R_b} |∇_X R_b|²` on every
active branch (`fisher_le_branch`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds

noncomputable section

section Branch

variable {d N : ℕ}

/-! ### Scalar chain rules on configurations -/

theorem covLap_comp_real {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {A : Config d N → ℝ}
    (hA : IsSmoothTest A) (X : Config d N) :
    covLap (fun Y => h (A Y)) X =
      deriv (deriv h) (A X) * ‖covGrad A X‖ ^ 2 + deriv h (A X) * covLap A X := by
  unfold covLap covGrad
  have e : (fun Y => h (A Y)) ∘ coverProj = h ∘ (A ∘ coverProj) := rfl
  rw [e, laplacian_comp_real (contDiff_two_of_infty hA) (fun _ => hh.contDiffAt)]
  simp only [Function.comp_apply, Calculus.coverProj_coverRep]

theorem covGrad_comp_real {h : ℝ → ℝ} (hh : Differentiable ℝ h) {A : Config d N → ℝ}
    (hA : IsSmoothTest A) (X : Config d N) :
    covGrad (fun Y => h (A Y)) X = deriv h (A X) • covGrad A X := by
  unfold covGrad
  have e : (fun Y => h (A Y)) ∘ coverProj = h ∘ (A ∘ coverProj) := rfl
  rw [e, gradient_comp_real (hh _) ((hA.differentiable (by simp)) _)]
  simp only [Function.comp_apply, Calculus.coverProj_coverRep]

theorem covLap_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Config d N → ℝ}
    (hf : ∀ j ∈ s, IsSmoothTest (f j)) (X : Config d N) :
    covLap (fun Y => ∑ j ∈ s, f j Y) X = ∑ j ∈ s, covLap (f j) X := by
  unfold covLap
  exact laplacian_finset_sum s (u := fun j => f j ∘ coverProj)
    (fun j hj => contDiff_two_of_infty (hf j hj)) _

theorem deriv_oneSubExp (δ : ℝ) :
    deriv (fun t : ℝ => 1 - Real.exp (-(t / δ))) = fun t => Real.exp (-(t / δ)) * (1 / δ) := by
  funext t
  have h1 : HasDerivAt (fun t : ℝ => -(t / δ)) (-(1 / δ)) t := ((hasDerivAt_id t).div_const δ).neg
  rw [(h1.exp.const_sub 1).deriv]
  ring

theorem deriv_deriv_oneSubExp (δ t : ℝ) :
    deriv (deriv (fun t : ℝ => 1 - Real.exp (-(t / δ)))) t =
      -(Real.exp (-(t / δ)) * (1 / δ) ^ 2) := by
  rw [deriv_oneSubExp]
  have h1 : HasDerivAt (fun t : ℝ => -(t / δ)) (-(1 / δ)) t := ((hasDerivAt_id t).div_const δ).neg
  rw [(h1.exp.mul_const (1 / δ)).deriv]
  ring

theorem contDiff_oneSubExp (δ : ℝ) : ContDiff ℝ 2 (fun t : ℝ => 1 - Real.exp (-(t / δ))) :=
  contDiff_const.sub ((contDiff_id.div_const δ).neg.exp)

theorem isSmoothTest_oneSubExp {A : Config d N → ℝ} (hA : IsSmoothTest A) (δ : ℝ) :
    IsSmoothTest (fun Y => 1 - Real.exp (-(A Y / δ))) := by
  show ContDiff ℝ ∞ (fun y => 1 - Real.exp (-((A ∘ coverProj) y / δ)))
  exact contDiff_const.sub ((hA.div_const δ).neg.exp)

theorem covLap_oneSubExp {A : Config d N → ℝ} (hA : IsSmoothTest A) (δ : ℝ) (X : Config d N) :
    covLap (fun Y => 1 - Real.exp (-(A Y / δ))) X =
      -(Real.exp (-(A X / δ)) * (1 / δ) ^ 2) * ‖covGrad A X‖ ^ 2 +
        Real.exp (-(A X / δ)) * (1 / δ) * covLap A X := by
  rw [covLap_comp_real (h := fun t : ℝ => 1 - Real.exp (-(t / δ))) (contDiff_oneSubExp δ) hA,
    deriv_deriv_oneSubExp, deriv_oneSubExp]

theorem norm_sq_covGrad_oneSubExp {A : Config d N → ℝ} (hA : IsSmoothTest A) (δ : ℝ)
    (X : Config d N) :
    ‖covGrad (fun Y => 1 - Real.exp (-(A Y / δ))) X‖ ^ 2 =
      (Real.exp (-(A X / δ)) * (1 / δ)) ^ 2 * ‖covGrad A X‖ ^ 2 := by
  rw [covGrad_comp_real (h := fun t : ℝ => 1 - Real.exp (-(t / δ)))
    ((contDiff_oneSubExp δ).differentiable (by norm_num)) hA, deriv_oneSubExp, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]

/-! ### The terms -/

/-- The term of label `j` in the branch `b`: capped at `L` or not. -/
def termFn (G : Torus d → ℝ) (lam L T : ℝ) (b : Finset (Fin N) × (Fin N → Bool)) (j : Fin N)
    (x : Torus d) : ℝ :=
  if b.2 j then phiT T L else phiT T (lam * G x)

theorem branchVal_eq_sum (G : Torus d → ℝ) (lam L T : ℝ) (X : Config d N) (i : Fin N)
    (b : Finset (Fin N) × (Fin N → Bool)) :
    branchVal G lam L T X i b =
      ∑ j ∈ (Finset.univ.erase i) \ b.1, termFn G lam L T b j (X i - X j) := rfl

variable {G : Torus d → ℝ} (hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
  (hG0 : ∀ x, 0 ≤ G x)

include hG1 in
theorem isSmoothTest_phiT (lam T : ℝ) :
    IsSmoothTest (fun Y : Config d 1 => phiT T (lam * G (Y 0))) := by
  have h : IsSmoothTest (fun Y : Config d 1 => lam * G (Y 0)) := by
    show ContDiff ℝ ∞ (fun y => lam * ((fun Y : Config d 1 => G (Y 0)) ∘ coverProj) y)
    exact contDiff_const.mul hG1
  exact isSmoothTest_oneSubExp h (2 * T)

include hG1 in
theorem isSmoothTest_termFn (lam L T : ℝ) (b : Finset (Fin N) × (Fin N → Bool)) (j : Fin N) :
    IsSmoothTest (fun Y : Config d 1 => termFn G lam L T b j (Y 0)) := by
  by_cases h : b.2 j
  · simp only [termFn, h, ↓reduceIte]
    show ContDiff ℝ ∞ (fun _ : Cover d 1 => phiT T L)
    exact contDiff_const
  · simp only [termFn, h]
    exact isSmoothTest_phiT hG1 lam T

include hG1 hG0 in
/-- **Uncapped term**: `ΔT ≤ λK/(2T) - |∇T|²` for `T = φ_T(λ G(· - c))`. -/
theorem covLap_phiT_le {lam T K : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (hK0 : 0 ≤ K) (c : Torus d)
    (hK : ∀ Y, covLap (fun Y : Config d 1 => G (Y 0 - c)) Y ≤ K) (Y : Config d 1) :
    covLap (fun Y : Config d 1 => phiT T (lam * G (Y 0 - c))) Y ≤
      lam * K / (2 * T) - ‖covGrad (fun Y : Config d 1 => phiT T (lam * G (Y 0 - c))) Y‖ ^ 2 := by
  have hGc := isSmoothTest_translate hG1 c
  set A : Config d 1 → ℝ := fun Y => lam * G (Y 0 - c) with hAdef
  have hA : IsSmoothTest A := by
    show ContDiff ℝ ∞ (fun y => lam * ((fun Y : Config d 1 => G (Y 0 - c)) ∘ coverProj) y)
    exact contDiff_const.mul hGc
  have e : (fun Y : Config d 1 => phiT T (lam * G (Y 0 - c))) =
      fun Y => 1 - Real.exp (-(A Y / (2 * T))) := rfl
  rw [e, covLap_oneSubExp hA, norm_sq_covGrad_oneSubExp hA]
  have hLA : covLap A Y ≤ lam * K := by
    rw [hAdef, covLap_const_mul hGc]
    exact mul_le_mul_of_nonneg_left (hK Y) hlam
  set E := Real.exp (-(A Y / (2 * T))) with hE
  set q := 1 / (2 * T) with hq
  have hq0 : 0 < q := by positivity
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (mul_nonneg hlam (hG0 _)) (by linarith)
  set g := ‖covGrad A Y‖ ^ 2
  have hg : 0 ≤ g := sq_nonneg _
  have h1 : E * q * covLap A Y ≤ E * q * (lam * K) :=
    mul_le_mul_of_nonneg_left hLA (by positivity)
  have h2 : E * q * (lam * K) ≤ q * (lam * K) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hlam hK0)
  have h3 : (E * q) ^ 2 * g ≤ E * q ^ 2 * g := by
    have : E * E ≤ E := by nlinarith
    have : E ^ 2 * q ^ 2 ≤ E * q ^ 2 := by nlinarith [sq_nonneg q]
    nlinarith
  have e2 : lam * K / (2 * T) = q * (lam * K) := by rw [hq]; ring
  rw [e2]
  nlinarith

include hG1 hG0 in
theorem covLap_termFn_le {lam L T K : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (hK0 : 0 ≤ K)
    (b : Finset (Fin N) × (Fin N → Bool)) (j : Fin N) (c : Torus d)
    (hK : ∀ Y, covLap (fun Y : Config d 1 => G (Y 0 - c)) Y ≤ K) (Y : Config d 1) :
    covLap (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - c)) Y ≤
      lam * K / (2 * T) -
        ‖covGrad (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - c)) Y‖ ^ 2 := by
  by_cases h : b.2 j
  · simp only [termFn, h, ↓reduceIte]
    rw [covLap_const, covGrad_const, norm_zero]
    have : 0 ≤ lam * K / (2 * T) := div_nonneg (mul_nonneg hlam hK0) (by linarith)
    nlinarith
  · simp only [termFn, h]
    exact covLap_phiT_le hG1 hG0 hlam hT hK0 c hK Y

theorem termFn_nonneg {lam L T : ℝ} (hG0 : ∀ x, 0 ≤ G x) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hT : 0 < T) (b : Finset (Fin N) × (Fin N → Bool)) (j : Fin N) (x : Torus d) :
    0 ≤ termFn G lam L T b j x := by
  unfold termFn
  split_ifs
  · exact phiT_nonneg hT hL
  · exact phiT_nonneg hT (mul_nonneg hlam (hG0 x))

include hG1 hG0 in
/-- **Branch Laplacian**: with `R = ∑_{j ∈ S} T_j` on the slice,
`Δ(1 - e^{-R}) ≤ |S| κ - e^{-R}(|∇R|² + ∑_j |∇T_j|²)`, `κ = λK/(2T)`. -/
theorem covLap_branch_le {lam L T K : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hT : 0 < T)
    (hK0 : 0 ≤ K) (b : Finset (Fin N) × (Fin N → Bool)) (S : Finset (Fin N)) (X : Config d N)
    (hK : ∀ j, ∀ Y, covLap (fun Y : Config d 1 => G (Y 0 - X j)) Y ≤ K) (Y : Config d 1) :
    covLap (fun Y : Config d 1 =>
        1 - Real.exp (-∑ j ∈ S, termFn G lam L T b j (Y 0 - X j))) Y ≤
      S.card * (lam * K / (2 * T)) -
        Real.exp (-∑ j ∈ S, termFn G lam L T b j (Y 0 - X j)) *
          (‖covGrad (fun Y : Config d 1 => ∑ j ∈ S, termFn G lam L T b j (Y 0 - X j)) Y‖ ^ 2 +
            ∑ j ∈ S, ‖covGrad (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) Y‖ ^ 2) := by
  set R : Config d 1 → ℝ := fun Y => ∑ j ∈ S, termFn G lam L T b j (Y 0 - X j) with hRdef
  have hTs : ∀ j, IsSmoothTest (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) :=
    fun j => isSmoothTest_translate (isSmoothTest_termFn hG1 lam L T b j) (X j)
  have hR : IsSmoothTest R := by
    show ContDiff ℝ ∞ (fun y => ∑ j ∈ S,
      ((fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) ∘ coverProj) y)
    exact ContDiff.sum fun j _ => hTs j
  have e : (fun Y : Config d 1 => 1 - Real.exp (-R Y)) =
      fun Y => 1 - Real.exp (-(R Y / 1)) := by
    funext Y; rw [div_one]
  show covLap (fun Y : Config d 1 => 1 - Real.exp (-R Y)) Y ≤ _
  rw [e, covLap_oneSubExp hR 1, div_one]
  have hLR : covLap R Y ≤ S.card * (lam * K / (2 * T)) -
      ∑ j ∈ S, ‖covGrad (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) Y‖ ^ 2 := by
    rw [hRdef, covLap_finset_sum S (fun j _ => hTs j), ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ =>
      covLap_termFn_le hG1 hG0 hlam hT hK0 b j (X j) (hK j) Y
  set E := Real.exp (-R Y) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hR0 : 0 ≤ R Y := Finset.sum_nonneg fun j _ => termFn_nonneg hG0 hlam hL hT b j _
  have hE1 : E ≤ 1 := by rw [hE, Real.exp_le_one_iff]; linarith
  have hκ : 0 ≤ S.card * (lam * K / (2 * T)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hlam hK0) (by linarith))
  have h1 : E * 1 * covLap R Y ≤ E * (S.card * (lam * K / (2 * T)) -
      ∑ j ∈ S, ‖covGrad (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) Y‖ ^ 2) := by
    rw [mul_one]; exact mul_le_mul_of_nonneg_left hLR hE0.le
  have h2 : E * (S.card * (lam * K / (2 * T))) ≤ S.card * (lam * K / (2 * T)) :=
    mul_le_of_le_one_left hκ hE1
  try simp only [one_pow, mul_one]
  nlinarith

/-! ### The Fisher weight on an active branch -/

variable {θ : ℝ → ℝ} {Cθ : ℝ}

include hG1 in
theorem isSmoothTest_branchVal (lam L T : ℝ) (i : Fin N) (b : Finset (Fin N) × (Fin N → Bool)) :
    IsSmoothTest (fun X : Config d N => branchVal G lam L T X i b) := by
  show ContDiff ℝ ∞ (fun y => ∑ j ∈ (Finset.univ.erase i) \ b.1,
    ((fun X : Config d N => termFn G lam L T b j (X i - X j)) ∘ coverProj) y)
  exact ContDiff.sum fun j _ => isSmoothTest_pair (isSmoothTest_termFn hG1 lam L T b j) i j

include hG1 hG0 in
/-- **Fisher weight on an active branch**: wherever `R_i = R_b`,
`|∇p_i|² / (p_i (1 - p_i)) ≤ max Cθ 0 · e · e^{-R_b} |∇_X R_b|²`. -/
theorem fisher_le_branch (hθ : IsSelCutoff θ Cθ) {lam L T : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hT : 0 < T) (k : ℕ) {X : Config d N} {i : Fin N} {b : Finset (Fin N) × (Fin N → Bool)}
    (hb : b ∈ branches N k i) (hact : branchVal G lam L T X i b = seedScore G lam L T k X i) :
    ‖covGrad (fun Y => seedProb θ G lam L T k Y i) X‖ ^ 2 /
        (seedProb θ G lam L T k X i * (1 - seedProb θ G lam L T k X i)) ≤
      max Cθ 0 * Real.exp 1 *
        (Real.exp (-branchVal G lam L T X i b) *
          ‖covGrad (fun Y => branchVal G lam L T Y i b) X‖ ^ 2) := by
  set Φ : Config d N → ℝ := fun Y => branchVal G lam L T Y i b with hΦ
  have hΦs : IsSmoothTest Φ := isSmoothTest_branchVal hG1 lam L T i b
  have hθd : Differentiable ℝ θ := hθ.differentiable
  have hq : DifferentiableAt ℝ ((fun Y => θ (Φ Y)) ∘ coverProj) (coverRep X) :=
    (hθd.comp (hΦs.differentiable (by simp))) _
  have hle : ∀ Z, seedProb θ G lam L T k Z i ≤ θ (Φ Z) := fun Z =>
    hθ.2.1 (seedScore_le_branchVal G hG0 hlam hL hT Z i hb)
  have heq : seedProb θ G lam L T k X i = θ (Φ X) := by
    show θ (seedScore G lam L T k X i) = θ (Φ X)
    rw [hΦ]; simp only; rw [hact]
  have hgrad := norm_covGrad_le_of_le hq hle heq
  rw [covGrad_comp_real hθd hΦs, norm_smul, Real.norm_eq_abs] at hgrad
  set r := seedScore G lam L T k X i with hr
  have hΦr : Φ X = r := hact
  rw [hΦr] at hgrad
  have hp : seedProb θ G lam L T k X i = θ r := rfl
  rw [hp]
  set g := ‖covGrad Φ X‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  have hRHS : 0 ≤ max Cθ 0 * Real.exp 1 * (Real.exp (-r) * g ^ 2) := by positivity
  rw [show branchVal G lam L T X i b = r from hact]
  by_cases hd : deriv θ r = 0
  · rw [hd, abs_zero, zero_mul] at hgrad
    have : ‖covGrad (fun Y => seedProb θ G lam L T k Y i) X‖ = 0 :=
      le_antisymm hgrad (norm_nonneg _)
    rw [this]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact hRHS
  · have hD := hθ.pos_of_deriv_ne hd
    have hθ1 : θ r < 1 := by
      by_contra h
      have : θ r = 1 := le_antisymm (hθ.le_one r) (not_lt.1 h)
      rw [this] at hD; simp at hD
    have hr1 : r ≤ 1 := by
      by_contra h
      have h2 : 1 - Real.exp (-1) ≤ r := by
        have := Real.exp_pos (-1); linarith [not_le.1 h]
      have := hθ.2.2.2.1 r h2
      linarith
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-r) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h1 : ‖covGrad (fun Y => seedProb θ G lam L T k Y i) X‖ ^ 2 ≤ deriv θ r ^ 2 * g ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
      rwa [mul_pow, sq_abs] at this
    have h2 := hθ.deriv_sq_div_le r
    calc ‖covGrad (fun Y => seedProb θ G lam L T k Y i) X‖ ^ 2 / (θ r * (1 - θ r))
        ≤ deriv θ r ^ 2 * g ^ 2 / (θ r * (1 - θ r)) := div_le_div_of_nonneg_right h1 hD.le
      _ = deriv θ r ^ 2 / (θ r * (1 - θ r)) * g ^ 2 := by ring
      _ ≤ max Cθ 0 * g ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ max Cθ 0 * (Real.exp 1 * Real.exp (-r)) * g ^ 2 := by
          have h3 : 0 ≤ max Cθ 0 := le_max_right _ _
          nlinarith [sq_nonneg g]
      _ = max Cθ 0 * Real.exp 1 * (Real.exp (-r) * g ^ 2) := by ring

end Branch

end

end UniformLSI.Lib.SelSeeds

end
