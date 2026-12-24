module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.FisherSource
public import UniformLSI.Lib.SelSeeds.Psi
public import UniformLSI.Lib.Seeds.Mark
public import UniformLSI.Lib.Seeds.Bounded
public import UniformLSI.Lib.ReplGap.Main

/-!
# One-site conditional bounds for the seed weights

On the slice of `i`, with `ν_i ∝ q_i e^{-U_i}`:

* `ν_i(p_i) ≤ q₊ e^{-T} λ m_i ∫G / (A₀ Z_i)` (`mass_mean`): `p_i > 0` forces `U_i > T` and
  `W > A₀`;
* `ν_i(w_i) ≤ C₁ q₊ e^{-T/2} c₀⁻² (2 ∫|∇ψ|² + (2K_F + K_U/2) ∫ψ²) / Z_i` (`fisher_mean`), from the
  source bound tested against `ψ² e^{-U_i/2}`;
* the centred bound `ν_i(w_i u²) ≤ C₁ (2 q₊/q₋) (ν_i|∇u|² + (K_F + K_U) ν_i u²)`
  (`fisher_cent`), from `coulomb_bounded_source`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds UniformLSI.Lib.ReplGap
  UniformLSI.Lib.CondPI UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI

noncomputable section

section SiteMean

variable {d N : ℕ} {G : Torus d → ℝ}

theorem covLap_sum_translate_le (hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0))) {K c : ℝ}
    (hc : 0 ≤ c)
    (hK : ∀ (x : Torus d) (Y : Config d 1), covLap (fun Y : Config d 1 => G (Y 0 - x)) Y ≤ K)
    (S : Finset (Fin N)) (X : Config d N) (Y : Config d 1) :
    covLap (fun Y : Config d 1 => c * ∑ j ∈ S, G (Y 0 - X j)) Y ≤ c * (S.card * K) := by
  have hS : IsSmoothTest (fun Y : Config d 1 => ∑ j ∈ S, G (Y 0 - X j)) := by
    show ContDiff ℝ ∞ (fun y => ∑ j ∈ S, ((fun Y : Config d 1 => G (Y 0 - X j)) ∘ coverProj) y)
    exact ContDiff.sum fun j _ => isSmoothTest_translate hG1 (X j)
  rw [covLap_const_mul hS, covLap_finset_sum S fun j _ => isSmoothTest_translate hG1 (X j)]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => hK (X j) Y

theorem isSmoothTest_sitePot (hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0))) (β : ℝ)
    (X : Config d N) (i : Fin N) :
    IsSmoothTest (fun Y : Config d 1 => sitePot G β X i (Y 0)) := by
  show ContDiff ℝ ∞ (fun y => β / N * ∑ j ∈ Finset.univ.erase i,
    ((fun Y : Config d 1 => G (Y 0 - X j)) ∘ coverProj) y)
  exact contDiff_const.mul (ContDiff.sum fun j _ => isSmoothTest_translate hG1 (X j))

/-- The row of `i` at the insertion point is at most the one-site potential. -/
theorem rowTail_le_sitePot (hG0 : ∀ x, 0 ≤ G x) {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (X : Config d N)
    (i : Fin N) (z : Torus d) :
    rowTail G (β / N) k Finset.univ (Function.update X i z) i ≤ sitePot G β X i z := by
  classical
  unfold rowTail sitePot
  have hlam : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  rw [rowAfter_congr k (w := fun j => β / N * G (z - X j)) fun j hj => by
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  refine (rowAfter_le_sum_sdiff k _ _ (fun j => mul_nonneg hlam (hG0 _)) ∅
    (Finset.empty_subset _) (by simp)).trans (le_of_eq ?_)
  rw [Finset.sdiff_empty, Finset.mul_sum]

theorem integral_markPot (hGi : Integrable G (torusHaar d)) (lam : ℝ) (k : ℕ) (T₀ : ℝ)
    (X : Config d N) (i : Fin N) :
    ∫ z, markPot G lam k T₀ X i z ∂torusHaar d =
      lam * (marked G lam k T₀ X i).card * ∫ x, G x ∂torusHaar d := by
  have : (torusHaar d).IsAddRightInvariant := by unfold torusHaar; infer_instance
  unfold markPot
  rw [integral_finsetSum _ fun j _ => (hGi.comp_sub_right (X j)).const_mul lam]
  have e : ∀ j ∈ marked G lam k T₀ X i, ∫ z, lam * G (z - X j) ∂torusHaar d =
      lam * ∫ x, G x ∂torusHaar d := fun j _ => by
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => G z) (X j)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  ring

theorem integrable_markPot (hGi : Integrable G (torusHaar d)) (lam : ℝ) (k : ℕ) (T₀ : ℝ)
    (X : Config d N) (i : Fin N) :
    Integrable (fun z => markPot G lam k T₀ X i z) (torusHaar d) := by
  have : (torusHaar d).IsAddRightInvariant := by unfold torusHaar; infer_instance
  unfold markPot
  exact integrable_finsetSum _ fun j _ => (hGi.comp_sub_right (X j)).const_mul lam

variable {θ : ℝ → ℝ} {Cθ : ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

/-- `p_i > 0` forces `U_i > T` and `W > A₀`. -/
theorem seed_support (hG0 : ∀ x, 0 ≤ G x) (hθ : IsSelCutoff θ Cθ) (hβ : 0 ≤ β) {L T T₀ D : ℝ}
    (hD : Doubling G D) {k : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀) (hTT₀ : T₀ < T / D)
    (X : Config d N) (i : Fin N) (z : Torus d)
    (hp : 0 < seedProb θ G (β / N) L T k (Function.update X i z) i) :
    T < sitePot G β X i z ∧ T - D * T₀ < markPot G (β / N) k T₀ X i z := by
  have hlam : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  have hrow := lt_rowTail_of_seedProb_pos hθ (by linarith) _ i hp
  refine ⟨hrow.trans_le (rowTail_le_sitePot hG0 hβ k X i z), ?_⟩
  exact (hs_mark_geometry hG0 hD hlam hk hT hT₀ hTT₀ X i z).2 hrow

/-- **Mass mean.** -/
theorem mass_mean (hs : Std G β q qp) (hθ : IsSelCutoff θ Cθ) {L T T₀ D : ℝ}
    (hD : Doubling G D) {k : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀) (hTT₀ : T₀ < T / D)
    (hA₀ : 0 < T - D * T₀) (X : Config d N) (i : Fin N) :
    ∫ Y, seedProb θ G (β / N) L T k (Function.update X i (Y 0)) i ∂siteCond G β q X i ≤
      qp * Real.exp (-T) * ((β / N) * (marked G (β / N) k T₀ X i).card *
        ∫ x, G x ∂torusHaar d) / (T - D * T₀) / siteZ G β q X i := by
  rw [integral_siteCond hs X i (fun z => seedProb θ G (β / N) L T k (Function.update X i z) i)]
  refine div_le_div_of_nonneg_right ?_ (hs.siteZ_pos X i).le
  have hint := ((integrable_markPot hs.gi (β / N) k T₀ X i).const_mul
    (qp * Real.exp (-T))).div_const (T - D * T₀)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg
    (siteWeight_nonneg hs.q0 X i z) (hθ.nonneg _)) hint (Eventually.of_forall fun z => ?_)).trans
    (le_of_eq ?_)
  · simp only
    have hW0 : 0 ≤ markPot G (β / N) k T₀ X i z :=
      Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg hs.β0 (Nat.cast_nonneg _)) (hs.g0 _)
    rcases (hθ.nonneg (seedScore G (β / N) L T k (Function.update X i z) i)).lt_or_eq with hp | hp
    · obtain ⟨hU, hW⟩ := seed_support hs.g0 hθ hs.β0 hD hk hT hT₀ hTT₀ X i z hp
      have hqp : q i z ≤ qp := hs.qle i z
      have hq0 : 0 ≤ q i z := hs.q0 i z
      have he : Real.exp (-sitePot G β X i z) ≤ Real.exp (-T) :=
        Real.exp_le_exp.2 (by linarith)
      have h1 : siteWeight G β q X i z ≤ qp * Real.exp (-T) :=
        mul_le_mul hqp he (Real.exp_pos _).le (hq0.trans hqp)
      have h2 : seedProb θ G (β / N) L T k (Function.update X i z) i ≤ 1 := hθ.le_one _
      have h3 : 1 ≤ markPot G (β / N) k T₀ X i z / (T - D * T₀) := by
        rw [le_div_iff₀ hA₀]; linarith
      have hqe : 0 ≤ qp * Real.exp (-T) := (siteWeight_nonneg hs.q0 X i z).trans h1
      calc siteWeight G β q X i z * seedProb θ G (β / N) L T k (Function.update X i z) i
          ≤ qp * Real.exp (-T) * 1 :=
            mul_le_mul h1 h2 (hθ.nonneg _) hqe
        _ ≤ qp * Real.exp (-T) * (markPot G (β / N) k T₀ X i z / (T - D * T₀)) :=
            mul_le_mul_of_nonneg_left h3 hqe
        _ = qp * Real.exp (-T) * markPot G (β / N) k T₀ X i z / (T - D * T₀) := by ring
    · rw [← hp, mul_zero]
      have hqe : 0 ≤ qp * Real.exp (-T) :=
        mul_nonneg ((hs.q0 i z).trans (hs.qle i z)) (Real.exp_pos _).le
      exact div_nonneg (mul_nonneg hqe hW0) hA₀.le
  · rw [integral_div, integral_const_mul, integral_markPot hs.gi]

end SiteMean

end

end UniformLSI.Lib.SelSeeds

end
