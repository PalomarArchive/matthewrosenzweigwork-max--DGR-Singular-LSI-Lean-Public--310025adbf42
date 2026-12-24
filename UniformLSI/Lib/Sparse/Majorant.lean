module

public import Mathlib
public import UniformLSI.Lib.Sparse.Cutoff
public import UniformLSI.Lib.Replace.Far

/-!
# The pointwise majorant of `prop:sparse-jumps`

At each label, the far row is bounded by a multiple of the kept row, `b H₀`, and the dyadic
annulus terms `λ C ℓ^{-s} 1{ℓ ≤ r_ij < 2ℓ} ψ²` (deleted weights `≤ H₀`, the retained
neighbour within `12ℓ`, and the pairs with `R_i ≥ 12ℓ`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit UniformLSI.Lib.Replace

noncomputable section

variable {d N : ℕ}

theorem exists_dyad {L r : ℝ} (hr : 0 < r) (hr2 : r < 2 * L) :
    ∃ k, dyad L k ≤ r ∧ r < 2 * dyad L k := by
  classical
  have hex : ∃ k, dyad L k ≤ r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / r) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    unfold dyad
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at hn
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · simp [dyad]; linarith
  · have hk : ¬ dyad L k ≤ r := Nat.find_min hex (by omega)
    rw [dyad_succ]
    linarith [not_le.1 hk]

/-- The annulus indicator. -/
def annI (i j : Fin N) (ℓ : ℝ) (X : Config d N) : ℝ :=
  (pairAnnulus i j ℓ).indicator (fun _ => (1 : ℝ)) X

theorem annI_nonneg (i j : Fin N) (ℓ : ℝ) (X : Config d N) : 0 ≤ annI i j ℓ X := by
  classical
  unfold annI; rw [Set.indicator_apply]; split_ifs <;> norm_num

theorem annI_le_one (i j : Fin N) (ℓ : ℝ) (X : Config d N) : annI i j ℓ X ≤ 1 := by
  classical
  unfold annI; rw [Set.indicator_apply]; split_ifs <;> norm_num

/-- The dyadic majorant term at label `i`. -/
def mTerm (lam Cp σ L : ℝ) (b : ℕ) (K : Finset ℕ) (i : Fin N) (X : Config d N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, lam * Cp * (dyad L k ^ 2) ^ (-σ) *
    (annI i j (dyad L k) X * psiF X i j b (dyad L k) (X i) ^ 2)

theorem mTerm_nonneg {lam Cp σ L : ℝ} (hlam : 0 ≤ lam) (hCp : 0 ≤ Cp) (b : ℕ)
    (K : Finset ℕ) (i : Fin N) (X : Config d N) : 0 ≤ mTerm lam Cp σ L b K i X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (mul_nonneg hlam hCp) (Real.rpow_nonneg (sq_nonneg _) _))
    (mul_nonneg (annI_nonneg _ _ _ _) (sq_nonneg _))

/-- The pointwise majorant. -/
theorem farRow_le_majorant (hd : 2 ≤ d) {G : Torus d → ℝ} {ε cp Cp lam H0 L : ℝ} {b : ℕ}
    (hε : 0 < ε) (hcp : 0 < cp) (hCp : 0 ≤ Cp) (hlam : 0 ≤ lam) (hH0 : 0 ≤ H0) (hL : 0 < L)
    (hL2 : L ≤ 1 / 2)
    (hG : ∀ x : Torus d, cp * (torusDist x ^ 2 + ε) ^ (-(((d : ℝ) - 2) / 2)) ≤ G x ∧
      G x ≤ Cp * (torusDist x ^ 2 + ε) ^ (-(((d : ℝ) - 2) / 2)))
    (hρ : ∀ r : ℝ, 0 < r → H0 < lam * Cp * (r ^ 2 + ε) ^ (-(((d : ℝ) - 2) / 2)) → r < 2 * L)
    {K : Finset ℕ} (hK : ∀ k, Real.sqrt ε < 2 * dyad L k →
      H0 < lam * Cp * (dyad L k ^ 2) ^ (-(((d : ℝ) - 2) / 2)) → k ∈ K)
    (X : Config d N) (i : Fin N) {t : ℝ} {D : Finset (Fin N)} (hD : D ⊆ Finset.univ.erase i)
    (hDb : D.card ≤ b)
    (ht : ∑ j ∈ Finset.univ.erase i \ D, lam * G (X i - X j) ≤ t) :
    farRow G lam (Real.sqrt ε) X i ≤
      (1 + b * (Cp / cp * 148 ^ (((d : ℝ) - 2) / 2))) * t + b * H0 +
        mTerm lam Cp (((d : ℝ) - 2) / 2) L b K i X := by
  classical
  set σ : ℝ := ((d : ℝ) - 2) / 2 with hσ
  set Kr : ℝ := Cp / cp * 148 ^ σ with hKr
  have hσ0 : 0 ≤ σ := by
    rw [hσ]; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    (mul_nonneg hcp.le (Real.rpow_nonneg (by positivity) _)).trans (hG x).1
  have hKr0 : 0 ≤ Kr := by positivity
  have ht0 : 0 ≤ t := (Finset.sum_nonneg fun j _ => mul_nonneg hlam (hG0 _)).trans ht
  -- the per-label bound on deleted terms
  set m : Fin N → ℝ := fun j => ∑ k ∈ K, lam * Cp * (dyad L k ^ 2) ^ (-σ) *
    (annI i j (dyad L k) X * psiF X i j b (dyad L k) (X i) ^ 2) with hm
  have hm0 : ∀ j, 0 ≤ m j := fun j => Finset.sum_nonneg fun k _ => mul_nonneg
    (mul_nonneg (mul_nonneg hlam hCp) (Real.rpow_nonneg (sq_nonneg _) _))
    (mul_nonneg (annI_nonneg _ _ _ _) (sq_nonneg _))
  have hone : ∀ j ∈ D, lam * farPart G (Real.sqrt ε) (X i - X j) ≤ H0 + Kr * t + m j := by
    intro j hjD
    have hji : j ≠ i := Finset.ne_of_mem_erase (hD hjD)
    have hij : i ≠ j := fun h => hji h.symm
    unfold farPart
    split_ifs with hfar
    swap
    · rw [mul_zero]; have := hm0 j; positivity
    by_cases hv : lam * G (X i - X j) ≤ H0
    · have := hm0 j; nlinarith
    push Not at hv
    set r := torusDist (X i - X j) with hr
    have hr0 : 0 < r := (Real.sqrt_pos.2 hε).trans_le hfar
    have hvC : lam * G (X i - X j) ≤ lam * Cp * (r ^ 2 + ε) ^ (-σ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hG _).2 hlam
    have hrL := hρ r hr0 (hv.trans_le hvC)
    obtain ⟨k, hk1, hk2⟩ := exists_dyad hr0 hrL
    set ℓ := dyad L k with hℓ
    have hℓ0 : 0 < ℓ := dyad_pos hL k
    have hℓ2 : ℓ ≤ 1 / 2 := (dyad_le hL k).trans hL2
    have hε4 : ε ≤ 4 * ℓ ^ 2 := by
      have h1 : Real.sqrt ε < 2 * ℓ := hfar.trans_lt hk2
      have h2 := Real.sq_sqrt hε.le
      nlinarith [Real.sqrt_nonneg ε]
    have hvl : lam * G (X i - X j) ≤ lam * Cp * (ℓ ^ 2) ^ (-σ) := by
      refine hvC.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam hCp))
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      nlinarith
    have hkK : k ∈ K := hK k (hfar.trans_lt hk2) (hv.trans_le hvl)
    by_cases hfew : (nearSet X i j (X i) (12 * ℓ)).card < b
    · have hψ : psiF X i j b ℓ (X i) = 1 := psiF_eq_one hℓ0 hℓ2 X i j b hfew
      have hann : annI i j ℓ X = 1 := by
        unfold annI
        rw [Set.indicator_of_mem]
        exact ⟨hk1, hk2⟩
      have hterm : lam * Cp * (ℓ ^ 2) ^ (-σ) ≤ m j := by
        have := Finset.single_le_sum (f := fun k => lam * Cp * (dyad L k ^ 2) ^ (-σ) *
          (annI i j (dyad L k) X * psiF X i j b (dyad L k) (X i) ^ 2))
          (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg hlam hCp)
            (Real.rpow_nonneg (sq_nonneg _) _)) (mul_nonneg (annI_nonneg _ _ _ _) (sq_nonneg _)))
          hkK
        rw [← hℓ, hψ, hann] at this
        simpa using this
      have := mul_nonneg hKr0 ht0
      linarith
    · obtain ⟨k', hk', hk'd⟩ := exists_retained X hij hfew (by linarith) hDb
      have hGk : lam * cp * (148 * ℓ ^ 2) ^ (-σ) ≤ lam * G (X i - X k') := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hG _).1) hlam
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_
          (by linarith)) hcp.le
        have h0 := torusDist_nonneg (X i - X k')
        nlinarith
      have hsingle : lam * G (X i - X k') ≤ t :=
        (Finset.single_le_sum (f := fun j => lam * G (X i - X j))
          (fun j _ => mul_nonneg hlam (hG0 _)) hk').trans ht
      have e148 : (148 * ℓ ^ 2) ^ (-σ) = (148 : ℝ) ^ (-σ) * (ℓ ^ 2) ^ (-σ) :=
        Real.mul_rpow (by norm_num) (sq_nonneg _)
      have h148 : (148 : ℝ) ^ σ * (148 : ℝ) ^ (-σ) = 1 := by
        rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
      have eK : lam * Cp * (ℓ ^ 2) ^ (-σ) = Kr * (lam * cp * (148 * ℓ ^ 2) ^ (-σ)) := by
        rw [hKr, e148]
        have hc : Cp / cp * cp = Cp := div_mul_cancel₀ Cp hcp.ne'
        symm
        calc Cp / cp * (148 : ℝ) ^ σ * (lam * cp * ((148 : ℝ) ^ (-σ) * (ℓ ^ 2) ^ (-σ)))
            = (Cp / cp * cp) * ((148 : ℝ) ^ σ * (148 : ℝ) ^ (-σ)) * (lam * (ℓ ^ 2) ^ (-σ)) := by
              ring
          _ = _ := by rw [hc, h148]; ring
      have := hm0 j
      have := mul_le_mul_of_nonneg_left (hGk.trans hsingle) hKr0
      linarith
  rw [farRow_eq, ← Finset.sum_sdiff hD]
  have h1 : ∑ j ∈ Finset.univ.erase i \ D, lam * farPart G (Real.sqrt ε) (X i - X j) ≤ t :=
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (farPart_le hG0 _ _) hlam).trans ht
  have h2 : ∑ j ∈ D, lam * farPart G (Real.sqrt ε) (X i - X j) ≤
      ∑ j ∈ D, (H0 + Kr * t + m j) := Finset.sum_le_sum hone
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (D.card : ℝ) * (H0 + Kr * t) ≤ b * (H0 + Kr * t) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hDb) (by positivity)
  have h4 : ∑ j ∈ D, m j ≤ ∑ j ∈ Finset.univ.erase i, m j :=
    Finset.sum_le_sum_of_subset_of_nonneg hD fun j _ _ => hm0 j
  have h5 : mTerm lam Cp σ L b K i X = ∑ j ∈ Finset.univ.erase i, m j := rfl
  rw [h5]
  nlinarith

end

end UniformLSI.Lib.Sparse
