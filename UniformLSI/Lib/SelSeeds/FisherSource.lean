module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Branch
public import UniformLSI.Lib.SelSeeds.SoftMin
public import UniformLSI.Lib.SelSeeds.Meas
public import UniformLSI.Lib.ReplGap.Basic

/-!
# The Fisher weight is dominated by a source

Fix the exterior of `i` and put `F = 1 - e^{-R_i}` on the slice.  The branch functions
`F_b = 1 - e^{-R_b}` are smooth, `F = min_b F_b`, `ΔF_b ≤ K_F - g_b` with
`g_b = e^{-R_b} |∇_X R_b|²`, and the Fisher weight is at most `C₁ g_b` on every active branch.
The soft-min argument gives `∫ (w/C₁) φ ≤ K_F ∫ φ - ∫ F Δφ` (`fisher_source`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds UniformLSI.Lib.ReplGap

noncomputable section

section FisherSource

variable {d N : ℕ}

/-- The Fisher weight `|∇_X p_i|² / (p_i (1 - p_i))` (zero denominators give zero). -/
def fisherW (θ : ℝ → ℝ) (G : Torus d → ℝ) (lam L T : ℝ) (k : ℕ) (X : Config d N) (i : Fin N) :
    ℝ :=
  ‖covGrad (fun Y => seedProb θ G lam L T k Y i) X‖ ^ 2 /
    (seedProb θ G lam L T k X i * (1 - seedProb θ G lam L T k X i))

/-- The constant `C₁ = (max Cθ 0 + 1) e`. -/
def fisherC (Cθ : ℝ) : ℝ := (max Cθ 0 + 1) * Real.exp 1

theorem fisherC_pos (Cθ : ℝ) : 0 < fisherC Cθ := by
  unfold fisherC
  have := le_max_right Cθ 0
  positivity

variable {θ : ℝ → ℝ} {Cθ : ℝ} {G : Torus d → ℝ}

theorem fisherW_nonneg (hθ : IsSelCutoff θ Cθ) (lam L T : ℝ) (k : ℕ) (X : Config d N)
    (i : Fin N) : 0 ≤ fisherW θ G lam L T k X i :=
  div_nonneg (sq_nonneg _) (hθ.mul_one_sub_nonneg _)

variable (hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0))) (hG0 : ∀ x, 0 ≤ G x)

include hG1 in
theorem exists_bound_covGrad_branchVal (lam L T : ℝ) (i : Fin N)
    (b : Finset (Fin N) × (Fin N → Bool)) :
    ∃ C : ℝ, ∀ X : Config d N, ‖covGrad (fun Y => branchVal G lam L T Y i b) X‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv (isSmoothTest_branchVal hG1 lam L T i b)
  exact ⟨C, fun X => by unfold covGrad; rw [UpperLap.norm_gradient_eq]; exact hC _⟩

include hG0 in
theorem branchVal_nonneg {lam L T : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hT : 0 < T)
    (X : Config d N) (i : Fin N) (b : Finset (Fin N) × (Fin N → Bool)) :
    0 ≤ branchVal G lam L T X i b := by
  rw [branchVal_eq_sum]
  exact Finset.sum_nonneg fun j _ => termFn_nonneg hG0 hlam hL hT b j _

include hG1 hG0 in
theorem exists_bound_fisherW (hθ : IsSelCutoff θ Cθ) {lam L T : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hT : 0 < T) (k : ℕ) (i : Fin N) :
    ∃ C : ℝ, ∀ X : Config d N, fisherW θ G lam L T k X i ≤ C := by
  classical
  choose C hC using fun b => exists_bound_covGrad_branchVal hG1 lam L T i (N := N) b
  refine ⟨max Cθ 0 * Real.exp 1 * ∑ b ∈ branches N k i, C b ^ 2, fun X => ?_⟩
  obtain ⟨b, hb, hbe⟩ := exists_branchVal_eq G (lam := lam) (L := L) hT k X i
  have h := fisher_le_branch hG1 hG0 hθ hlam hL hT k hb hbe.symm
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 : Real.exp (-branchVal G lam L T X i b) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (branchVal_nonneg hG0 hlam hL hT X i b))
  have h2 : ‖covGrad (fun Y => branchVal G lam L T Y i b) X‖ ^ 2 ≤ C b ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hC b X) 2
  calc Real.exp (-branchVal G lam L T X i b) * ‖covGrad (fun Y => branchVal G lam L T Y i b) X‖ ^ 2
      ≤ 1 * C b ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
    _ = C b ^ 2 := one_mul _
    _ ≤ ∑ b ∈ branches N k i, C b ^ 2 :=
        Finset.single_le_sum (f := fun b => C b ^ 2) (fun _ _ => sq_nonneg _) hb

include hG1 hG0 in
theorem bm_fisherW (hGm : Measurable G) (hθ : IsSelCutoff θ Cθ) {lam L T : ℝ} (hlam : 0 ≤ lam)
    (hL : 0 ≤ L) (hT : 0 < T) (k : ℕ) (i : Fin N) :
    BM (fun X : Config d N => fisherW θ G lam L T k X i) := by
  obtain ⟨C, hC⟩ := exists_bound_fisherW hG1 hG0 hθ hlam hL hT k i
  have hp := measurable_seedProb hGm hθ.differentiable.continuous lam L hT k i
  refine ⟨((measurable_covGrad _).norm.pow_const 2).div (hp.mul (measurable_const.sub hp)), C,
    fun X => ?_⟩
  rw [abs_of_nonneg (fisherW_nonneg hθ lam L T k X i)]
  exact hC X

include hG1 hG0 in
/-- **Fisher source bound** on the `i`th slice. -/
theorem fisher_source (hGm : Measurable G) (hθ : IsSelCutoff θ Cθ) {lam L T K KF : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hT : 0 < T) (hK0 : 0 ≤ K) (k : ℕ) (X : Config d N)
    (i : Fin N) (hK : ∀ j, ∀ Y, covLap (fun Y : Config d 1 => G (Y 0 - X j)) Y ≤ K)
    (hKF : ((Finset.univ.erase i).card : ℝ) * (lam * K / (2 * T)) ≤ KF)
    (φ : Config d 1 → ℝ) (hφ : IsSmoothTest φ) (hφ0 : ∀ Y, 0 ≤ φ Y) :
    ∫ Y, fisherW θ G lam L T k (Function.update X i (Y 0)) i / fisherC Cθ * φ Y
        ∂configHaar d 1 ≤
      sourcePair (fun z => 1 - Real.exp (-seedScore G lam L T k (Function.update X i z) i)) KF φ := by
  classical
  set s := branches N k i with hsdef
  obtain ⟨b₀, hb₀, -⟩ := exists_branchVal_eq G (lam := lam) (L := L) hT k X i
  have hs : s.Nonempty := ⟨b₀, hb₀⟩
  set S : Finset (Fin N) × (Fin N → Bool) → Finset (Fin N) :=
    fun b => (Finset.univ.erase i) \ b.1 with hSdef
  have hiS : ∀ b, i ∉ S b := fun b h => by
    simp [hSdef] at h
  set R : Finset (Fin N) × (Fin N → Bool) → Config d 1 → ℝ :=
    fun b Y => ∑ j ∈ S b, termFn G lam L T b j (Y 0 - X j) with hRdef
  set u : Finset (Fin N) × (Fin N → Bool) → Config d 1 → ℝ :=
    fun b Y => 1 - Real.exp (-R b Y) with hudef
  set g : Finset (Fin N) × (Fin N → Bool) → Config d 1 → ℝ := fun b Y =>
    Real.exp (-R b Y) * (‖covGrad (R b) Y‖ ^ 2 +
      ∑ j ∈ S b, ‖covGrad (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) Y‖ ^ 2)
    with hgdef
  set X' : Config d 1 → Config d N := fun Y => Function.update X i (Y 0) with hX'
  have hX'j : ∀ Y, ∀ j, j ≠ i → X' Y j = X j := fun Y j hj => Function.update_of_ne hj _ _
  have hRval : ∀ b Y, R b Y = branchVal G lam L T (X' Y) i b := fun b Y => by
    rw [branchVal_eq_sum, hRdef]
    simp only [hX', Function.update_self]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hiS b (h ▸ hj)
    rw [Function.update_of_ne hji]
  set F : Config d 1 → ℝ := fun Y => 1 - Real.exp (-seedScore G lam L T k (X' Y) i) with hFdef
  have hTs : ∀ b j, IsSmoothTest (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) :=
    fun b j => isSmoothTest_translate (isSmoothTest_termFn hG1 lam L T b j) (X j)
  have hRs : ∀ b, IsSmoothTest (R b) := fun b => by
    show ContDiff ℝ ∞ (fun y => ∑ j ∈ S b,
      ((fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) ∘ coverProj) y)
    exact ContDiff.sum fun j _ => hTs b j
  have hus : ∀ b ∈ s, IsSmoothTest (u b) := fun b _ => by
    show ContDiff ℝ ∞ (fun y => 1 - Real.exp (-((R b) ∘ coverProj) y))
    exact contDiff_const.sub (hRs b).neg.exp
  have hg0 : ∀ b ∈ s, ∀ Y, 0 ≤ g b Y := fun b _ Y => by positivity
  have hLb : ∀ b ∈ s, ∀ Y, covLap (u b) Y ≤ KF - g b Y := fun b _ Y => by
    have h := covLap_branch_le hG1 hG0 hlam hL hT hK0 b (S b) X hK Y
    have hcard : ((S b).card : ℝ) * (lam * K / (2 * T)) ≤ KF := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg hlam hK0)
        (by linarith))) hKF
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact h.trans (by simp only [hgdef, hRdef]; linarith)
  -- `F` is the minimum
  have hF : ∀ Y, F Y = s.inf' hs (fun b => u b Y) := fun Y => by
    refine le_antisymm (Finset.le_inf' hs _ fun b hb => ?_) ?_
    · simp only [hFdef, hudef]
      rw [hRval]
      have := seedScore_le_branchVal G hG0 hlam hL hT (X' Y) i hb
      have := Real.exp_le_exp.2 (neg_le_neg this)
      linarith
    · obtain ⟨b, hb, hbe⟩ := exists_branchVal_eq G (lam := lam) (L := L) hT k (X' Y) i
      refine (Finset.inf'_le _ hb).trans (le_of_eq ?_)
      simp only [hFdef, hudef]
      rw [hRval, ← hbe]
  have hX'm : Measurable X' := (measurable_update X).comp (measurable_pi_apply 0)
  have hFm : Measurable F :=
    measurable_const.sub ((measurable_seedScore hGm lam L hT k i).comp hX'm).neg.exp
  -- the weight
  set w : Config d 1 → ℝ := fun Y => fisherW θ G lam L T k (X' Y) i / fisherC Cθ with hwdef
  have hC1 := fisherC_pos Cθ
  have hBW := bm_fisherW hG1 hG0 hGm hθ hlam hL hT k i
  have hwm : Measurable w := (hBW.1.comp hX'm).div_const _
  have hw0 : ∀ Y, 0 ≤ w Y := fun Y => div_nonneg (fisherW_nonneg hθ _ _ _ _ _ _) hC1.le
  obtain ⟨Cw, hCw⟩ := exists_bound_fisherW hG1 hG0 hθ hlam hL hT k i
  have hwb : ∀ Y, w Y ≤ Cw / fisherC Cθ := fun Y => div_le_div_of_nonneg_right (hCw _) hC1.le
  have hw : ∀ Y, ∀ b ∈ s, u b Y = F Y → w Y ≤ g b Y := by
    intro Y b hb hub
    have hRe : R b Y = seedScore G lam L T k (X' Y) i := by
      simp only [hudef, hFdef] at hub
      have h1 : Real.exp (-R b Y) = Real.exp (-seedScore G lam L T k (X' Y) i) := by linarith
      have h2 := Real.exp_injective h1
      linarith
    have hact : branchVal G lam L T (X' Y) i b = seedScore G lam L T k (X' Y) i := by
      rw [← hRval]; exact hRe
    have h1 := fisher_le_branch hG1 hG0 hθ hlam hL hT k hb hact
    -- the full gradient of the branch value
    have hdec := norm_sq_covGrad_pairSum (fun j => isSmoothTest_termFn hG1 lam L T b j) (S b)
      (hiS b) (X' Y)
    have hfun1 : (fun Z : Config d N => ∑ j ∈ S b, termFn G lam L T b j (Z i - Z j)) =
        fun Z => branchVal G lam L T Z i b := rfl
    have hY : (fun _ : Fin 1 => X' Y i) = Y := by
      rw [config_one_eq Y]; simp [hX']
    have hfun2 : (fun Y' : Config d 1 => ∑ j ∈ S b, termFn G lam L T b j (Y' 0 - X' Y j)) =
        R b := by
      funext Y'
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hX'j Y j fun h => hiS b (h ▸ hj)]
    have hfun3 : ∀ j ∈ S b, (fun Y' : Config d 1 => termFn G lam L T b j (Y' 0 - X' Y j)) =
        fun Y' => termFn G lam L T b j (Y' 0 - X j) := fun j hj => by
      funext Y'
      rw [hX'j Y j fun h => hiS b (h ▸ hj)]
    rw [hfun1, hfun2, hY, Finset.sum_congr rfl fun j hj => by rw [hfun3 j hj]] at hdec
    rw [hdec, ← hRval, hRe] at h1
    have hgb : g b Y = Real.exp (-seedScore G lam L T k (X' Y) i) * (‖covGrad (R b) Y‖ ^ 2 +
        ∑ j ∈ S b, ‖covGrad (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) Y‖ ^ 2) := by
      simp only [hgdef]; rw [hRe]
    rw [hgb]
    have hgnn : 0 ≤ Real.exp (-seedScore G lam L T k (X' Y) i) * (‖covGrad (R b) Y‖ ^ 2 +
        ∑ j ∈ S b, ‖covGrad (fun Y : Config d 1 => termFn G lam L T b j (Y 0 - X j)) Y‖ ^ 2) :=
      mul_nonneg (Real.exp_pos _).le
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hC : max Cθ 0 * Real.exp 1 ≤ fisherC Cθ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos 1).le
    have h2 := mul_le_mul_of_nonneg_right hC hgnn
    rw [hwdef, div_le_iff₀ hC1, mul_comm]
    exact h1.trans h2
  have h := softmin_source s hs hus hg0 KF hLb hFm hF hwm hw0 hwb hw φ hφ hφ0
  unfold sourcePair
  exact h

end FisherSource

end

end UniformLSI.Lib.SelSeeds

end
