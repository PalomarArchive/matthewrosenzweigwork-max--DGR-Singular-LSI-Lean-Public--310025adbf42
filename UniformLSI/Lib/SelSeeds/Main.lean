module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.General
public import UniformLSI.Lib.SelSeeds.HeatSmooth
public import UniformLSI.Lib.GlobalPI.Smooth
public import UniformLSI.Lib.CondPI.Main
public import UniformLSI.Lib.Seeds.ShortLap
public import UniformLSI.Lib.Seeds.Heat
public import UniformLSI.Lib.PosSplit.Main

/-!
# `lem:sel-seeds`

The seed bounds `eq:hs-seed-mass` and `eq:hs-seed-fisher` for the positive Coulomb core
`G_ε = shortKernel d (d-2) a p R ε`, `0 < ε ≤ R²`, under the Gibbs law `P = repLaw G_ε β q`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds UniformLSI.Lib.GlobalPI

noncomputable section

theorem final_arith {I Gr J a c C β e A : ℝ}
    (h : I ≤ 2 * a * Gr + 2 * (c * e / A) * β * J) (hGr : 0 ≤ Gr) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (he : 0 ≤ e) (hA : 0 < A) (ha : 2 * a ≤ C) (hc : 2 * c ≤ C) :
    I ≤ C * Gr + C * β * e / A * J := by
  have h1 : 2 * a * Gr ≤ C * Gr := mul_le_mul_of_nonneg_right ha hGr
  have hX : 0 ≤ β * e / A * J := by positivity
  have h2 : 2 * (c * e / A) * β * J = 2 * c * (β * e / A * J) := by ring
  have h3 : C * β * e / A * J = C * (β * e / A * J) := by ring
  have h4 := mul_le_mul_of_nonneg_right hc hX
  rw [h2] at h
  rw [h3]
  exact h.trans (add_le_add h1 h4)

/-- **`lem:sel-seeds`** (`eq:hs-seed-mass`, `eq:hs-seed-fisher`), positive Coulomb core
`G_ε = shortKernel d (d-2) a p R ε`, `0 < ε ≤ R²`, Gibbs law `P = repLaw G_ε β q` with
references `qlo ≤ q_i ≤ qhi`, `λ = β/N`, `A₀ = T - D T₀`, `M₀ = bigRows`.  A zero denominator in
the Fisher density has quotient zero (Lean's `x / 0 = 0`). -/
theorem sel_seeds (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B qlo qhi : ℝ) (hqlo : 0 < qlo) (k : ℕ) (hk : 1 ≤ k)
    (θ : ℝ → ℝ) (Cθ : ℝ) (hθ : IsSelCutoff θ Cθ) (D : ℝ) (hD0 : 0 < D)
    (hD : ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      Doubling (shortKernel d ((d : ℝ) - 2) a p R ε) D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ T T₀ L : ℝ, 1 ≤ T → 0 ≤ T₀ → T₀ < T / D → 2 * T ≤ L →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        ∫ X, f X ^ 2 *
            ∑ i, seedProb θ (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) L T k X i
            ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
              ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
            C * β * Real.exp (-(T / 2)) / (T - D * T₀) *
              ∫ X, (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ) *
                f X ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ∧
        ∫⁻ X, ENNReal.ofReal (f X ^ 2 * ∑ i,
            ‖covGrad (fun Y => seedProb θ (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) L T k Y i)
                X‖ ^ 2 /
              (seedProb θ (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) L T k X i *
                (1 - seedProb θ (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) L T k X i)))
            ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ≤
          ENNReal.ofReal
            (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
                ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
              C * β * Real.exp (-(T / 2)) / (T - D * T₀) *
                ∫ X, (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ) *
                  f X ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  have hreg := fun ε => shortKernel_regular d ((d : ℝ) - 2) a hd2 hs0 hsd ha p hpR hR ε
  obtain ⟨K₀, hK₀⟩ := short_lapBound hd2 a ha p hp hR
  have hΔG : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, shortKernel d ((d : ℝ) - 2) a p R 0 (X 0) * covLap φ X ∂configHaar d 1 ≤
        K₀ * ∫ X, φ X ∂configHaar d 1 := by
    intro φ hφ hφ0
    have h1 := hK₀ 0 φ hφ hφ0
    have h2 := mul_nonneg ha.le
      (heatSmooth_nonneg (G := fun w : Torus d => φ (fun _ => w)) (fun w => hφ0 _) 0 0)
    linarith
  obtain ⟨qH, hqHdef⟩ : ∃ x : ℝ, x = max qhi qlo := ⟨_, rfl⟩
  have hqH : 0 < qH := hqHdef ▸ hqlo.trans_le (le_max_right _ _)
  have hloH : qlo ≤ qH := hqHdef ▸ le_max_right _ _
  have hhiH : qhi ≤ qH := hqHdef ▸ le_max_left _ _
  obtain ⟨Cc, hCc0, hCc⟩ := torus_conditional_pi d (shortKernel d ((d : ℝ) - 2) a p R 0)
    (hreg 0).1 (hreg 0).2.1 (hreg 0).2.2.2.1 K₀ hΔG B qlo qH hqlo
  obtain ⟨M, hMdef⟩ : ∃ x : ℝ, x = shortMass d ((d : ℝ) - 2) a p R := ⟨_, rfl⟩
  have hMε : ∀ ε, ∫ x, shortKernel d ((d : ℝ) - 2) a p R ε x ∂torusHaar d = M := fun ε => by
    rw [hMdef]; exact (hreg ε).2.2.2.2
  have hM0 : 0 ≤ M := by rw [← hMε 0]; exact integral_nonneg (hreg 0).2.1
  obtain ⟨K, hKdef⟩ : ∃ x : ℝ, x = max K₀ 0 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKdef ▸ le_max_right _ _
  have hKK : K₀ ≤ K := hKdef ▸ le_max_left _ _
  obtain ⟨B', hB'def⟩ : ∃ x : ℝ, x = max B 0 := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := hB'def ▸ le_max_right _ _
  have hBB : B ≤ B' := hB'def ▸ le_max_left _ _
  obtain ⟨Zlow, hZdef⟩ : ∃ x : ℝ, x = Real.exp (-(B' * qH * M)) := ⟨_, rfl⟩
  have hZ0 : 0 < Zlow := hZdef ▸ Real.exp_pos _
  have hC1 := fisherC_pos Cθ
  have hc₀ : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0); linarith
  have hAF : 0 ≤ fisherC Cθ * (2 * (qH / qlo) + 2 * (qH / qlo) * (B' * K / 2 + B' * K) * Cc) := by
    positivity
  have hcm : 0 ≤ qH * M / Zlow := by positivity
  have hcF : 0 ≤ fisherC Cθ * qH * (K + 2 * B' * K * M) / (1 - Real.exp (-1)) ^ 2 / Zlow := by
    positivity
  refine ⟨2 * Cc + 2 * (fisherC Cθ * (2 * (qH / qlo) + 2 * (qH / qlo) * (B' * K / 2 + B' * K) * Cc))
    + 2 * (qH * M / Zlow) +
    2 * (fisherC Cθ * qH * (K + 2 * B' * K * M) / (1 - Real.exp (-1)) ^ 2 / Zlow),
    by positivity, ?_⟩
  intro N β hβ0 hβB ε hε hεR q hqm hqb hq1 T T₀ L hT hT₀ hTT₀ hL f hf
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hA₀ : 0 < T - D * T₀ := by
    have := (lt_div_iff₀ hD0).1 hTT₀; linarith
  -- clamp the densities
  set q' : Fin N → Torus d → ℝ := fun i x => max qlo (min (q i x) qH) with hq'
  have hq'm : ∀ i, Measurable (q' i) := fun i =>
    measurable_const.max ((hqm i).min measurable_const)
  have hq'b : ∀ i z, qlo ≤ q' i z ∧ q' i z ≤ qH := fun i z =>
    ⟨le_max_left _ _, max_le hloH (min_le_right _ _)⟩
  have hq'ae : ∀ i, q i =ᵐ[torusHaar d] q' i := fun i => by
    filter_upwards [hqb i] with x hx
    show q i x = max qlo (min (q i x) qH)
    rw [min_eq_left (hx.2.trans hhiH), max_eq_right hx.1]
  have hq'1 : ∀ i, ∫ x, q' i x ∂torusHaar d = 1 := fun i => by
    rw [← integral_congr_ae (hq'ae i), hq1 i]
  have hq'p : ∀ i z, 0 ≤ q' i z ∧ q' i z ≤ qH := fun i z =>
    ⟨hqlo.le.trans (hq'b i z).1, (hq'b i z).2⟩
  rw [repLaw_congr_ae _ _ hq'ae]
  -- the kernel
  set G := shortKernel d ((d : ℝ) - 2) a p R ε with hGdef
  have hs : Std G β q' qH :=
    Std.of (hreg ε).1 (hreg ε).2.1 (hreg ε).2.2.1 (hreg ε).2.2.2.1 hβ0 hq'm hq'p hq'1
  have := hs.isProb
  have hGeq : G = heatSmooth (shortKernel d ((d : ℝ) - 2) a p R 0) ε :=
    funext fun x => shortKernel_eq_heatSmooth hd1 hsd hpR hR hε' x
  have hsH : Std (heatSmooth (shortKernel d ((d : ℝ) - 2) a p R 0) ε) β q' qH := by
    rw [← hGeq]; exact hs
  have hvar : ∀ X i, siteVar G β q' f X i ≤
      Cc * siteOp G β q' i (fun Z => blk (labeledGradient f hf Z) i) X := fun X i => by
    have h := siteVar_le_siteOp hCc hβ0 hβB ε hsH hq'b hf X i
    rwa [← hGeq] at h
  have hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0)) :=
    isSmoothTest_shortKernel hd1 hsd hpR hR hε'
  have hK : ∀ (x : Torus d) (Y : Config d 1), covLap (fun Y : Config d 1 => G (Y 0 - x)) Y ≤ K :=
    fun x Y => (covLap_translate_le hG1 ha.le (hK₀ ε) x Y).trans hKK
  have hZ : ∀ X i, Zlow ≤ siteZ G β q' X i := fun X i => by
    have h := (siteZ_bounds (hreg ε).1 (hreg ε).2.1 (hreg ε).2.2.2.1 hβ0 (hβB.trans hBB) hq'm
      hq'p hq'1 X i).1
    rw [hMε ε] at h
    rw [hZdef]; exact h
  have hDε := hD ε hε hεR
  have hmass := seeds_mass_general (L := L) hs hθ hDε hk hT hT₀ hTT₀ hA₀ hf hvar hZ0 hZ hqH.le
  have hfish := seeds_fisher_general hG1 hs hθ hqlo (fun i z => (hq'b i z).1) hDε hk hT hT₀
    hTT₀ hA₀ hL hK0 hK (hβB.trans hBB) hf hvar hZ0 hZ hqH.le
  rw [hMε ε] at hmass hfish
  have hGr : 0 ≤ ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q' :=
    integral_nonneg fun X => sq_nonneg _
  have hJ : 0 ≤ ∫ X, (bigRows G (β / N) k T₀ X : ℝ) * f X ^ 2 ∂repLaw G β q' :=
    integral_nonneg fun X => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have he : 0 ≤ Real.exp (-(T / 2)) := (Real.exp_pos _).le
  refine ⟨final_arith hmass hGr hJ hβ0 he hA₀ (by linarith) (by linarith), ?_⟩
  -- the Fisher part as a lintegral
  have hfB : BM f := ⟨measurable_of_isSmoothTest hf, exists_bound_of_isSmoothTest hf⟩
  have hT0 : 0 < T := by linarith
  have hlam : 0 ≤ β / N := div_nonneg hβ0 (Nat.cast_nonneg _)
  have hint : Integrable (fun X => f X ^ 2 * ∑ i, fisherW θ G (β / N) L T k X i)
      (repLaw G β q') :=
    ((hfB.pow 2).mul (BM.sum _ fun i _ => bm_fisherW hG1 (hreg ε).2.1 (hreg ε).1 hθ hlam
      (by linarith) hT0 k i)).integrable
  have hnn : 0 ≤ᵐ[repLaw G β q'] fun X => f X ^ 2 * ∑ i, fisherW θ G (β / N) L T k X i :=
    Eventually.of_forall fun X => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => fisherW_nonneg hθ _ _ _ _ _ _)
  have key := ofReal_integral_eq_lintegral_ofReal hint hnn
  refine key.symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  exact final_arith hfish hGr hJ hβ0 he hA₀ (by linarith) (by linarith)

end

end UniformLSI.Lib.SelSeeds

end
