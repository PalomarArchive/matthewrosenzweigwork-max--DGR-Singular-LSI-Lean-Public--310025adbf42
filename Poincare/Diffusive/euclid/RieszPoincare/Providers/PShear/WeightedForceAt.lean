import RieszPoincare.Providers.PConfining.Main

set_option autoImplicit false

/-!
# The perturbed weighted force at the explicit exponent, including `a = 0`

`pWeightedForce_at` is `PConfining.PWeightedForce` (L3432–L3473) with the exponent exhibited as
`t = (s + 1 − α + d)/2` (the `PWeightedForce` Prop hides it behind `∃ t`) and the envelope
parameter allowed in `[0,1]` instead of `(0,1]`.  It is used at `a = 0` (constant envelope, the


Copy-adapted from the same-root audited `RieszPoincare/Providers/PConfining/Main.lean`
(theorem `pWeightedForce`, file sha256
e2b10dabf058ce3485f5a08a050e364a331d576629a917744d5d04f2cca2d092).  Substitutions:
* the theorem docstring rewritten for the new statement;
* the statement: `PWeightedForce` unfolded with the parameters as hypotheses, `∃ t c₁ C, s < t ∧
  t < d ∧ …` replaced by `∃ c₁ C, …` with `t := (s + 1 − α + d)/2` written in the conclusion,
  and `0 < a` replaced by `0 ≤ a`;
* the `intro d s b B lam C₀ Λ L α hP hL hα0 hα1 hsα` line deleted (now binders);
* `refine ⟨t, c₁, 2 / (b * c) * Kc, hst, htd, hc₁, by positivity, ?_⟩` replaced by
  `refine ⟨c₁, 2 / (b * c) * Kc, hc₁, by positivity, ?_⟩`;
* the four occurrences of `ha0.le` replaced by `ha0` (every consumer already takes `0 ≤ a`).
No other line changed.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.PShear

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.PConfining

/-- **The perturbed weighted force at the explicit exponent** `t = (s+1−α+d)/2`, for every
`a ∈ [0,1]` (in particular `a = 0`, where the softmax weights are `1/N`).  Same conclusion as
`PConfining.PWeightedForce`, with `t` exhibited and `0 < a` relaxed to `0 ≤ a`. -/
theorem pWeightedForce_at {d : ℕ} {s b B lam C₀ Λ L α : ℝ} (hP : TailParams d s b B lam)
    (hL : 0 ≤ L) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsα : s + 1 - α < d) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ V : OneParticle d → ℝ, PerturbedTailWell d lam C₀ Λ L α V →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
      ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a ((s + 1 - α + d) / 2) c₁ X)) ∂P
        ≤ ENNReal.ofReal (C * (PhysicalEnergy P f + ∫ X, f X ^ 2 ∂P
            + ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P)) := by
  obtain ⟨hd2, hs, hsd, hb, hB, hlam⟩ := hP
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hD
  set t : ℝ := (s + 1 - α + D) / 2 with htdef
  set θ : ℝ := (D - (s + 1 - α)) / 2 with hθdef
  have hθ : 0 < θ := by rw [hθdef]; linarith
  have htθ : t = s + 1 - α + θ := by rw [htdef, hθdef]; ring
  have hst : s < t := by rw [htdef]; linarith
  have htd : t < D := by rw [htdef]; linarith
  have hξ0 : 0 < 2 + s - t := by linarith
  have hξ2 : 2 + s - t < 2 := by linarith
  obtain ⟨c, c₁, C, hc, hc₁, hc₁1, hC, hpair⟩ :=
    softmaxPair_trunc (ξ := 2 + s - t) hn hs hst htd rfl
  have hcI : 0 ≤ cInf n (2 + s - t) := (cM_nonneg (n := n) _ 1).trans (cM_le_cInf hξ0 1)
  set cI := cInf n (2 + s - t) with hcIdef
  set A := cI * (3 * L * b * s) with hA
  have hA0 : 0 ≤ A := mul_nonneg hcI (by positivity)
  set q := b * c / (2 * (A + 1)) with hq
  have hq0 : 0 < q := div_pos (mul_pos hb hc) (by linarith)
  set ρ := min (c₁ / 2) (q ^ θ⁻¹) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (Real.rpow_pos_of_pos hq0 _)
  have hρc : ρ ≤ c₁ := (min_le_left _ _).trans (by linarith)
  have hρ1 : ρ < 1 := (min_le_left _ _).trans_lt (by linarith)
  have hρθ : ρ ^ θ ≤ q :=
    (Real.rpow_le_rpow hρ.le (min_le_right _ _) hθ.le).trans
      (le_of_eq (Real.rpow_inv_rpow hq0.le hθ.ne'))
  have hab : A * ρ ^ θ ≤ b * c / 2 := by
    calc A * ρ ^ θ ≤ A * q := mul_le_mul_of_nonneg_left hρθ hA0
      _ = b * c / 2 * (A / (A + 1)) := by rw [hq]; field_simp
      _ ≤ b * c / 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = b * c / 2 := mul_one _
  set K := ρ ^ (α - s - 1) + 1 with hKdef
  have hK0 : 0 ≤ K := by have := Real.rpow_pos_of_pos hρ (α - s - 1); linarith
  set Kc := cI * (3 * ((n : ℝ) + 1) + |Λ| * ((n : ℝ) + 1) + |Λ| +
      (L * |Λ| + L ^ 2 + 4 * L + 6 * L * b * s * B * K)) + 2 * B * b * C with hKc
  have hKc0 : 0 ≤ Kc := add_nonneg (mul_nonneg hcI (by positivity)) (by positivity)
  have hbc : 0 < b * c := mul_pos hb hc
  refine ⟨c₁, 2 / (b * c) * Kc, hc₁, by positivity, ?_⟩
  intro a ha0 ha1 N hN2 β hβ0 hβB V hV f hf hfc P
  obtain ⟨V₀, w, hV₀, hw, rfl⟩ := hV
  have hN : 0 < N := by omega
  have hΛ : 0 ≤ Λ := by
    have := hV₀.2.2.1 0
    have h1 := one_le_bracket (0 : OneParticle (n + 1))
    nlinarith [norm_nonneg (gradient V₀ 0)]
  have hΛabs : |Λ| = Λ := abs_of_nonneg hΛ
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ; simp
  have hcpl : 0 ≤ β * b * s := by positivity
  have hVs : ContDiff ℝ ∞ (fun x => V₀ x - w x) := hV₀.1.sub hw.1
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := hVs.of_le (by norm_cast)
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set IA := ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P with hIAdef
  set En := PhysicalEnergy P f with hEdef
  have hI0n : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ En := integral_nonneg fun X => sq_nonneg _
  have hAn : ∀ X : ParticleConfig (n + 1) N, 1 ≤ softmaxMean a (radii X) := by
    intro X
    calc (1 : ℝ) = ∑ i, softmaxWeight a (radii X) i * 1 := by
          simp [sum_softmaxWeight hN]
      _ ≤ softmaxMean a (radii X) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (one_le_bracket _) (softmaxWeight_pos hN a _ i).le
  have hIAn : 0 ≤ IA := integral_nonneg fun X =>
    mul_nonneg (sq_nonneg _) (by linarith [hAn X])
  set Yl := ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) ∂P with hYldef
  have hYfin : Yl ≠ ⊤ :=
    closePair_lintegral_ne_top hN hs0 hcpl hβ0 hV1 hf.continuous hfc htd
  set y := Yl.toReal with hydef
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hYl : Yl = ENNReal.ofReal y := (ENNReal.ofReal_toReal hYfin).symm
  obtain ⟨hIAw, hWt⟩ := bg_ibp_bound (a := a) hN hs0 hb hβ0 ha0 ha1 hα0 hα1 hθ htθ htd hρ hρc
    hρ1 hV₀ hw hf hfc
  set Wt := ∫ X, testF n N a f X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i) ∂P with hWtdef
  set Bnd := (n + 1) * cI * (2 * En + a ^ 2 / 2 * I0) +
    cI * Λ * ((n + 1) * I0 + a / 2 * IA) + cI * |Wt| + 2 * β * b * C * I0 with hBnd
  set κ := β * b / N * (s * (n + s + 2)) with hκ
  -- every cutoff
  have hk : ∀ k : ℕ, b * c * y ≤ max (Bnd + κ * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) a f X ∂P) 0 := by
    intro k
    have hM : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := k.cast_nonneg (α := ℝ); linarith
    obtain ⟨hIW, hFC⟩ := finiteCutoff_gen hn hN hs0 rfl hξ0 hξ2 htd hb hβ ha0 ha1 hC hc.le
      hpair hM hVs hf hfc
    have hLHS : ∫⁻ X, ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X)) ∂P =
        ENNReal.ofReal (b * c * y) := by
      rw [ENNReal.ofReal_mul hbc.le, ← hYl, hYldef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun X => ?_
      rw [← ENNReal.ofReal_mul hbc.le]
      congr 1; ring
    rw [hLHS] at hFC
    have hW := well_split_le (ξ := 2 + s - t) (M := (k : ℝ) + 1) hN hs0 hcpl ha0 hξ0 hV₀ hw hf
      hfc hIW hIAw
    have hR : (n + 1) * cInf n (2 + s - t) * (2 * PhysicalEnergy P f + a ^ 2 / 2 * ∫ X, f X ^ 2 ∂P) +
        ∫ X, testF n N a f X ^ 2 *
          ∑ i, cM n (2 + s - t) ((k : ℝ) + 1) * wellPt n a (fun x => V₀ x - w x)
            (ParticlePosition X i) ∂P +
        2 * β * b * C * ∫ X, f X ^ 2 ∂P +
        β * b / N * (s * (n + s + 2)) * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) a f X ∂P ≤
        Bnd + κ * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) a f X ∂P := by
      rw [hBnd, hκ]
      linarith [hW]
    rcases (ENNReal.ofReal_le_ofReal_iff').mp hFC with h | h
    · exact (h.trans hR).trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  have hT : Tendsto (fun k : ℕ => max (Bnd + κ * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) a f X ∂P) 0)
      atTop (𝓝 (max Bnd 0)) := by
    have h := (tendsto_integral_errM hN hn rfl hξ0 hξ2 hs0 hcpl htd hV1 hf.continuous hfc a).const_mul κ
    rw [mul_zero] at h
    have h2 := (tendsto_const_nhds (x := Bnd)).add h
    rw [add_zero] at h2
    exact h2.max tendsto_const_nhds
  have hlim : b * c * y ≤ max Bnd 0 := ge_of_tendsto' hT hk
  -- bound `|Wt|`
  have hWb : cI * |Wt| ≤ cI * (L * Λ * IA + (L ^ 2 + 3 * L + 6 * L * b * s * β * K) * I0 +
      L * En + 3 * L * b * s * ρ ^ θ * y) := by
    refine mul_le_mul_of_nonneg_left (hWt.trans (le_of_eq ?_)) hcI
    rw [hKdef]
  have hfin := pwf_arith (nn := (n : ℝ) + 1) (by positivity) hcI hΛ hL hb hs0 hB hC hK0 hβ0 hβB
    ha0 ha1 hEn hI0n hIAn hy0 hbc (ρθ := ρ ^ θ) (by rw [← hA]; exact hab)
    (hlim.trans (max_le_max (by rw [hBnd]; linarith [hWb]) le_rfl))
  rw [hYl]
  refine ENNReal.ofReal_le_ofReal (hfin.trans (le_of_eq ?_))
  rw [hKc, hΛabs]
  ring

end RieszPoincare.Providers.PShear
