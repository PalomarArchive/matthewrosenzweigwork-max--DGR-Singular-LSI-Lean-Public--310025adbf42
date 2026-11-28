import RieszPoincare.Providers.PConfining.Weighted

set_option autoImplicit false

/-!
# `cor:Rperturb#confining-estimate` (`PConfiningEstimateStmt`), proved

`pWeightedForce : PWeightedForce` (source L3432–L3473): with `t = (s + 1 − α + d)/2`,
`ξ = 2 + s − t`, `c, c₁, C` from the audited `softmaxPair_trunc` (`eq:whole-softmax-pair`),
for every cutoff `M = k + 1` the finite-cutoff inequality with the well term kept
(`finiteCutoff_gen`), the split of the well term of `V₀ − b` into the `V₀`-part (audited
`weighted_well_le`, `D²V₀ ≤ ΛI`) and the `b`-part `c_M E[F² ∑ wellPt b]`, bounded through
`eq:eu-background-ibp` (`bg_ibp_bound`), then `M → ∞` (`tendsto_integral_errM`) and absorption
of the `ρ^θ Y_f` pair source (`pwf_arith`).  The weighted-force skeleton follows the same-root
audited `WholeTail/WeightedForceProof.lean` (`weightedForce`, file sha256
dc888efcf450a0156e8dbac7ed0e80e27cdff3e06d93df646f76dadb696f3842), adapted as described.

`pConfiningEstimate : PConfiningEstimateStmt` then follows from
`pConfiningEstimate_of_pWeightedForce` (`Steps.lean`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.PConfining

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.Rperturb

/-- `∫ F² ∑ᵢ c_M wellPt (V₀ − b)(xᵢ) ≤ c_∞Λ((n+1)E f² + (a/2) X_f) + c_∞ |E[F² ∑ᵢ wellPt b(xᵢ)]|`. -/
lemma well_split_le {n N : ℕ} (hN : 0 < N) {s coupling lam C₀ Λ L α a ξ M : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (ha : 0 ≤ a) (hξ0 : 0 < ξ) {V₀ w : OneParticle (n + 1) → ℝ}
    (hV₀ : SmoothWell (n + 1) lam C₀ Λ V₀) (hw : SmoothBackground (n + 1) L α w)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hIW : Integrable (fun X => testF n N a f X ^ 2 *
        ∑ i, cM n ξ M * wellPt n a (fun x => V₀ x - w x) (ParticlePosition X i))
      (GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0))
    (hIAw : Integrable (fun X => testF n N a f X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i))
      (GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0)) :
    let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0
    ∫ X, testF n N a f X ^ 2 *
        ∑ i, cM n ξ M * wellPt n a (fun x => V₀ x - w x) (ParticlePosition X i) ∂P ≤
      cInf n ξ * Λ * ((n + 1) * ∫ X, f X ^ 2 ∂P +
        a / 2 * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P) +
      cInf n ξ * |∫ X, testF n N a f X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i) ∂P| := by
  intro P
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := (hV₀.1.sub hw.1).of_le (by norm_cast)
  have hV₀2 : ContDiff ℝ 2 V₀ := hV₀.1.of_le (by norm_cast)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hH := contDiff_testF hN a hf1
  set A0 := fun X => testF n N a f X ^ 2 * ∑ i, cM n ξ M * wellPt n a V₀ (ParticlePosition X i)
  set Aw := fun X => testF n N a f X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i)
  have hIA0 : Integrable A0 P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hfc
      ((hH.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_wellPt a hV₀2).comp
          (posCLM (n + 1) N i).continuous))) fun X hX => by simp [A0, testF, hfz X hX]
  have hpt : ∀ X, testF n N a f X ^ 2 *
      ∑ i, cM n ξ M * wellPt n a (fun x => V₀ x - w x) (ParticlePosition X i) =
      A0 X - cM n ξ M * Aw X := by
    intro X
    simp only [A0, Aw, wellPt_sub a hV₀2 hw2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hIA0 (hIAw.const_mul _),
    integral_const_mul]
  have hI0 : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  have hIA : Integrable (fun X => f X ^ 2 * softmaxMean a (radii X)) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hfc
      ((hf.continuous.pow 2).mul (continuous_softmaxMean hN a)) fun X hX => by simp [hfz X hX]
  have h0 : ∫ X, A0 X ∂P ≤ cInf n ξ * Λ * ((n + 1) * ∫ X, f X ^ 2 ∂P +
      a / 2 * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P) := by
    have hbd : Integrable (fun X => cInf n ξ * Λ * (f X ^ 2 * ((n + 1) +
        a / 2 * softmaxMean a (radii X)))) P := by
      refine (((hI0.const_mul ((n : ℝ) + 1)).add (hIA.const_mul (a / 2))).const_mul
        (cInf n ξ * Λ)).congr (Eventually.of_forall fun X => ?_)
      simp only [Pi.add_apply]; ring
    refine (integral_mono hIA0 hbd fun X => weighted_well_le hN hV₀ ha hξ0 M f X).trans
      (le_of_eq ?_)
    rw [integral_const_mul]
    congr 1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI0.const_mul _)
      (hIA.const_mul _)]
    congr 1; funext X; ring
  have hcM0 : 0 ≤ cM n ξ M := cM_nonneg ξ M
  have hcMI : cM n ξ M ≤ cInf n ξ := cM_le_cInf hξ0 M
  have h1 : -(cM n ξ M * ∫ X, Aw X ∂P) ≤ cInf n ξ * |∫ X, Aw X ∂P| := by
    calc -(cM n ξ M * ∫ X, Aw X ∂P) ≤ cM n ξ M * |∫ X, Aw X ∂P| := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hcM0
      _ ≤ _ := mul_le_mul_of_nonneg_right hcMI (abs_nonneg _)
  linarith

/-- **The perturbed weighted force** (`#confining-pair-bound`, L3432–L3473). -/
theorem pWeightedForce : PWeightedForce := by
  intro d s b B lam C₀ Λ L α hP hL hα0 hα1 hsα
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
  refine ⟨t, c₁, 2 / (b * c) * Kc, hst, htd, hc₁, by positivity, ?_⟩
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
  obtain ⟨hIAw, hWt⟩ := bg_ibp_bound (a := a) hN hs0 hb hβ0 ha0.le ha1 hα0 hα1 hθ htθ htd hρ hρc
    hρ1 hV₀ hw hf hfc
  set Wt := ∫ X, testF n N a f X ^ 2 * ∑ i, wellPt n a w (ParticlePosition X i) ∂P with hWtdef
  set Bnd := (n + 1) * cI * (2 * En + a ^ 2 / 2 * I0) +
    cI * Λ * ((n + 1) * I0 + a / 2 * IA) + cI * |Wt| + 2 * β * b * C * I0 with hBnd
  set κ := β * b / N * (s * (n + s + 2)) with hκ
  -- every cutoff
  have hk : ∀ k : ℕ, b * c * y ≤ max (Bnd + κ * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) a f X ∂P) 0 := by
    intro k
    have hM : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := k.cast_nonneg (α := ℝ); linarith
    obtain ⟨hIW, hFC⟩ := finiteCutoff_gen hn hN hs0 rfl hξ0 hξ2 htd hb hβ ha0.le ha1 hC hc.le
      hpair hM hVs hf hfc
    have hLHS : ∫⁻ X, ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum a t c₁ X)) ∂P =
        ENNReal.ofReal (b * c * y) := by
      rw [ENNReal.ofReal_mul hbc.le, ← hYl, hYldef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun X => ?_
      rw [← ENNReal.ofReal_mul hbc.le]
      congr 1; ring
    rw [hLHS] at hFC
    have hW := well_split_le (ξ := 2 + s - t) (M := (k : ℝ) + 1) hN hs0 hcpl ha0.le hξ0 hV₀ hw hf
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
    ha0.le ha1 hEn hI0n hIAn hy0 hbc (ρθ := ρ ^ θ) (by rw [← hA]; exact hab)
    (hlim.trans (max_le_max (by rw [hBnd]; linarith [hWb]) le_rfl))
  rw [hYl]
  refine ENNReal.ofReal_le_ofReal (hfin.trans (le_of_eq ?_))
  rw [hKc, hΛabs]
  ring

/-- **`cor:Rperturb#confining-estimate`** (L3424–L3490), in the frozen interface form. -/
theorem pConfiningEstimate : PConfiningEstimateStmt :=
  pConfiningEstimate_of_pWeightedForce pWeightedForce

end RieszPoincare.Providers.PConfining
