import RieszPoincare.Providers.PConfining.Main
import RieszPoincare.Providers.EuclidMacroCore.EuMoment

set_option autoImplicit false

/-!
# LD-1M, part (i): the close-pair moment for the unconfined well `−b` (no `λ`, no `softmaxMean`)

`closePairMoment_neg`: for `s + 1 − α < t < d` there are `c₁ > 0`, `C ≥ 0` such that, for every
smooth background `w` (constants `L, α`), the Gibbs law of the well `0 − w` satisfies
`(β/N) E[f² closePairSum₀ t c₁] ≤ C(ℰ(f) + E f²)` (lower integral, softmax weights `1/N`).



`RieszPoincare/Providers/PShear/WeightedForceAt.lean` (theorem `pWeightedForce_at`, file sha256
be5cd8c73519147c94f17e76c78b0ab19f23091c1f369e8deb836529b57be704), itself a copy of
`PConfining.pWeightedForce`.  Substitutions:
* the statement: `TailParams d s b B lam` replaced by its components without `0 < lam`
  (`hlam` was never used); the class `PerturbedTailWell d lam C₀ Λ L α V` replaced by
  `V₀ = 0`, `lam = C₀ = Λ = 0` (`smoothWell_zero`) and `w` with `SmoothBackground d L α w`;
  `∀ a ∈ [0,1]` replaced by `a = 0` (every `a` below is the literal `0`); the exponent
  `(s + 1 − α + d)/2` replaced by a free `t` with `s + 1 − α < t < d`; the right side
  `C(ℰ + E f² + E[f² softmaxMean a])` replaced by `C(ℰ + E f²)`;
* `t := (s+1−α+D)/2`, `θ := (D − (s+1−α))/2` replaced by `θ := t − (s+1−α)` (only `hθ`, `htθ`,
  `hst`, `htd` change);
* `hΛ`, `hΛabs`, `IA`, `hAn`, `hIAn` deleted (`Λ = 0`, no `IA`); `|Λ|` in `Kc` replaced by `0`;
* in `Bnd` the term `cI * Λ * ((n + 1) * I0 + a / 2 * IA)` becomes `cI * 0 * ((n + 1) * I0 + 0 / 2 * 0)`,
  and `pwf_arith` is applied with `Λ := 0`, `a := 0`, `IA := 0` (its `IA`-terms all carry the
  factor `Λ` or `a`); the two `linarith` steps feeding `Bnd` are preceded by `simp only` at the
  `Λ = 0`, `a = 0` terms (`hW0`, `hWt0`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.LD1M

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.PConfining

/-- The zero well is a `SmoothWell` with `λ = C₀ = Λ = 0`. -/
lemma smoothWell_zero {d : ℕ} : SmoothWell d 0 0 0 (fun _ : OneParticle d => (0 : ℝ)) := by
  refine ⟨contDiff_const, fun x => ?_, fun x => ?_, fun x u => ?_⟩
  · simp [gradient]
  · simp [gradient]
  · simp

/-- **The close-pair moment for the well `0 − w`** (lam-free, `a = 0`, free exponent `t`). -/
theorem closePairMoment {d : ℕ} {s b B L α t : ℝ} (hd2 : 2 ≤ d) (hs : (d : ℝ) - 2 < s)
    (hsd : s < d) (hb : 0 < b) (hB : 0 ≤ B) (hL : 0 ≤ L) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsαt : s + 1 - α < t) (htd' : t < d) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ w : OneParticle d → ℝ, SmoothBackground d L α w →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X))
          ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0)
        ≤ ENNReal.ofReal (C * (PhysicalEnergy
            (GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0) f +
          ∫ X, f X ^ 2
            ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0))) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hD
  set θ : ℝ := t - (s + 1 - α) with hθdef
  have hθ : 0 < θ := by rw [hθdef]; linarith
  have htθ : t = s + 1 - α + θ := by rw [hθdef]; ring
  have hst : s < t := by linarith
  have htd : t < D := htd'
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
  set Kc := cI * (3 * ((n : ℝ) + 1) + 0 * ((n : ℝ) + 1) + 0 +
      (L * 0 + L ^ 2 + 4 * L + 6 * L * b * s * B * K)) + 2 * B * b * C with hKc
  have hKc0 : 0 ≤ Kc := add_nonneg (mul_nonneg hcI (by positivity)) (by positivity)
  have hbc : 0 < b * c := mul_pos hb hc
  refine ⟨c₁, 2 / (b * c) * Kc, hc₁, by positivity, ?_⟩
  intro N hN2 β hβ0 hβB w hw f hf hfc
  have hV₀ : SmoothWell (n + 1) 0 0 0 (fun _ : OneParticle (n + 1) => (0 : ℝ)) := smoothWell_zero
  set P := GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0
    with hPdef
  have hN : 0 < N := by omega
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ; simp
  have hcpl : 0 ≤ β * b * s := by positivity
  have hVs : ContDiff ℝ ∞ (fun x => (0 : ℝ) - w x) := hV₀.1.sub hw.1
  have hV1 : ContDiff ℝ 1 (fun x => (0 : ℝ) - w x) := hVs.of_le (by norm_cast)
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set En := PhysicalEnergy P f with hEdef
  have hI0n : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ En := integral_nonneg fun X => sq_nonneg _
  set Yl := ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) ∂P with hYldef
  have hYfin : Yl ≠ ⊤ :=
    closePair_lintegral_ne_top hN hs0 hcpl hβ0 hV1 hf.continuous hfc htd
  set y := Yl.toReal with hydef
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hYl : Yl = ENNReal.ofReal y := (ENNReal.ofReal_toReal hYfin).symm
  obtain ⟨hIAw, hWt⟩ := bg_ibp_bound (a := 0) hN hs0 hb hβ0 le_rfl zero_le_one hα0 hα1 hθ htθ htd
    hρ hρc hρ1 hV₀ hw hf hfc
  set Wt := ∫ X, testF n N 0 f X ^ 2 * ∑ i, wellPt n 0 w (ParticlePosition X i) ∂P with hWtdef
  set Bnd := (n + 1) * cI * (2 * En + (0 : ℝ) ^ 2 / 2 * I0) +
    cI * 0 * ((n + 1) * I0 + (0 : ℝ) / 2 * 0) + cI * |Wt| + 2 * β * b * C * I0 with hBnd
  set κ := β * b / N * (s * (n + s + 2)) with hκ
  -- every cutoff
  have hk : ∀ k : ℕ, b * c * y ≤ max (Bnd + κ * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) 0 f X ∂P) 0 := by
    intro k
    have hM : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := k.cast_nonneg (α := ℝ); linarith
    obtain ⟨hIW, hFC⟩ := finiteCutoff_gen hn hN hs0 rfl hξ0 hξ2 htd hb hβ le_rfl zero_le_one hC
      hc.le hpair hM hVs hf hfc
    have hLHS : ∫⁻ X, ENNReal.ofReal (β * b / N * c * (f X ^ 2 * closePairSum 0 t c₁ X)) ∂P =
        ENNReal.ofReal (b * c * y) := by
      rw [ENNReal.ofReal_mul hbc.le, ← hYl, hYldef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun X => ?_
      rw [← ENNReal.ofReal_mul hbc.le]
      congr 1; ring
    rw [hLHS] at hFC
    have hW := well_split_le (ξ := 2 + s - t) (M := (k : ℝ) + 1) hN hs0 hcpl le_rfl hξ0 hV₀ hw hf
      hfc hIW hIAw
    have hW0 := hW
    simp only [mul_zero, zero_mul, zero_div, add_zero] at hW0
    have hR : (n + 1) * cInf n (2 + s - t) * (2 * PhysicalEnergy P f + (0 : ℝ) ^ 2 / 2 * ∫ X, f X ^ 2 ∂P) +
        ∫ X, testF n N 0 f X ^ 2 *
          ∑ i, cM n (2 + s - t) ((k : ℝ) + 1) * wellPt n 0 (fun x => (0 : ℝ) - w x)
            (ParticlePosition X i) ∂P +
        2 * β * b * C * ∫ X, f X ^ 2 ∂P +
        β * b / N * (s * (n + s + 2)) * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) 0 f X ∂P ≤
        Bnd + κ * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) 0 f X ∂P := by
      rw [hBnd, hκ]
      simp only [mul_zero, zero_mul, zero_div, add_zero]
      linarith [hW0]
    rcases (ENNReal.ofReal_le_ofReal_iff').mp hFC with h | h
    · exact (h.trans hR).trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  have hT : Tendsto (fun k : ℕ => max (Bnd + κ * ∫ X, errM n N (2 + s - t) s ((k : ℝ) + 1) 0 f X ∂P) 0)
      atTop (𝓝 (max Bnd 0)) := by
    have h := (tendsto_integral_errM hN hn rfl hξ0 hξ2 hs0 hcpl htd hV1 hf.continuous hfc 0).const_mul κ
    rw [mul_zero] at h
    have h2 := (tendsto_const_nhds (x := Bnd)).add h
    rw [add_zero] at h2
    exact h2.max tendsto_const_nhds
  have hlim : b * c * y ≤ max Bnd 0 := ge_of_tendsto' hT hk
  -- bound `|Wt|`
  have hWb : cI * |Wt| ≤ cI * (L * 0 * 0 + (L ^ 2 + 3 * L + 6 * L * b * s * β * K) * I0 +
      L * En + 3 * L * b * s * ρ ^ θ * y) := by
    have hWt0 := hWt
    simp only [mul_zero, zero_mul] at hWt0
    refine mul_le_mul_of_nonneg_left (hWt0.trans (le_of_eq ?_)) hcI
    rw [hKdef]; ring
  have hfin := pwf_arith (nn := (n : ℝ) + 1) (Λ := 0) (a := 0) (IA := 0) (by positivity) hcI le_rfl
    hL hb hs0 hB hC hK0 hβ0 hβB le_rfl zero_le_one hEn hI0n le_rfl hy0 hbc (ρθ := ρ ^ θ)
    (by rw [← hA]; exact hab)
    (hlim.trans (max_le_max (by rw [hBnd]; linarith [hWb]) le_rfl))
  rw [hYl]
  refine ENNReal.ofReal_le_ofReal (hfin.trans (le_of_eq ?_))
  rw [hKc]
  ring

end RieszPoincare.Providers.LD1M
