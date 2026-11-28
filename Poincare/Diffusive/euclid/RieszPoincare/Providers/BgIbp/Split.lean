import RieszPoincare.Providers.BgIbp.Bounds
import RieszPoincare.Providers.Rperturb.Interfaces

set_option autoImplicit false

/-!
# `eq:eu-background-ibp` with the `Z·∇V₀` term separate, and the Hölder pair blocks


* `gbg_identity_split` — **C2**: `eq:eu-background-ibp` (L3410–L3418) for a generic `C¹`
  compactly supported test `F`, an arbitrary `C¹` well `V₀` (`V₀ = 0` allowed; no confinement
  is used), a `C²` background `w` and a `C¹` covariance `γ`, with the terms
  `E[F² ∑ Zᵢ·∇V₀(xᵢ)]` and `E[F² ∑ Zᵢ·uᵢ]` (`uᵢ = ∇w(xᵢ)`) kept separate.
* `norm_gField_sub_le_holder`, `norm_gField_sub_le_far` — **C3 building blocks**: under the
  local Hölder hypothesis of `SmoothBackground` (`‖∇w‖ ≤ L`, `|∇w(x)−∇w(y)| ≤ L|x−y|^α` for
  `|x−y| < 1` if `α > 0`), the close-pair split of L3609
  `|Z(x)−Z(y)| ≤ 2L|γ(x)| |x−y|^α + L|γ(x)−γ(y)|` (`|x−y| < 1`; `ρ^α` read as `1` at `α = 0`)
  and the far bound `|Z(x)−Z(y)| ≤ L(|γ(x)| + |γ(y)|)`.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.BgIbp

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.PConfining
open RieszPoincare.Providers.Rperturb

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- **C2.** `eq:eu-background-ibp` with `Z·∇V₀` and `Z·u` separate:
`E[F² ∑(γΔw + ½∇γ·∇w)] = E[F² ∑ Zᵢ·∇V₀(xᵢ)] − E[F² ∑ Zᵢ·∇w(xᵢ)] − 2E[F⟨∇F,Y⟩]
   + E[F²⟨∇(βH),Y⟩] − ½E[F² ∑ ∇γ·∇w]`, with all terms integrable. -/
theorem gbg_identity_split (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {V₀ w γ : (E n) → ℝ} (hV₀ : ContDiff ℝ 1 V₀) (hw : ContDiff ℝ 2 w) (hγ : ContDiff ℝ 1 γ)
    {F : ParticleConfig (n + 1) N → ℝ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0
    let Y := commonField (N := N) (gField γ w)
    Integrable (fun X => F X ^ 2 * ∑ i, gSecond γ w (ParticlePosition X i)) P ∧
    Integrable (fun X => F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i),
      gradient V₀ (ParticlePosition X i)⟫) P ∧
    Integrable (fun X => F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i),
      gradient w (ParticlePosition X i)⟫) P ∧
    Integrable (fun X => F X * ⟪gradient F X, Y X⟫) P ∧
    Integrable (fun X => F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X, Y X⟫) P ∧
    Integrable (fun X => F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)) P ∧
    ∫ X, F X ^ 2 * ∑ i, gSecond γ w (ParticlePosition X i) ∂P =
      ∫ X, F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i),
        gradient V₀ (ParticlePosition X i)⟫ ∂P
      - ∫ X, F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i),
        gradient w (ParticlePosition X i)⟫ ∂P
      - 2 * ∫ X, F X * ⟪gradient F X, Y X⟫ ∂P
      + ∫ X, F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X, Y X⟫ ∂P
      - 1 / 2 * ∫ X, F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i) ∂P := by
  intro P Y
  obtain ⟨h0, h1, h2, h3, h4, hid⟩ := gbg_identity hN hs hc hV₀ hw hγ hF hFc
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := hV₀.sub (hw.of_le (by norm_cast))
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_cast)
  have hFz : ∀ X, X ∉ tsupport F → F X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hZc : Continuous (gField γ w) := (contDiff_gField hγ hw).continuous
  have hp : ∀ i : Fin N, Continuous fun X : ParticleConfig (n + 1) N => ParticlePosition X i :=
    fun i => (posCLM (n + 1) N i).continuous
  have hA : Integrable (fun X => F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i),
      gradient V₀ (ParticlePosition X i)⟫) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hFc
      ((hF.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (hZc.comp (hp i)).inner ((continuous_gradient_one hV₀).comp (hp i))))
      fun X hX => by simp [hFz X hX]
  have hB : Integrable (fun X => F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i),
      gradient w (ParticlePosition X i)⟫) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hFc
      ((hF.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (hZc.comp (hp i)).inner ((continuous_gradient_one hw1).comp (hp i))))
      fun X hX => by simp [hFz X hX]
  have hpt : ∀ X, F X ^ 2 * ∑ i, ⟪ParticlePosition (Y X) i,
      gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫ =
      F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ -
        F X ^ 2 * ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ := by
    intro X
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [particlePosition_commonField, ← inner_sub_right]
    congr 1
    have hd : fderiv ℝ (fun x => V₀ x - w x) (ParticlePosition X i) =
        fderiv ℝ V₀ (ParticlePosition X i) - fderiv ℝ w (ParticlePosition X i) :=
      fderiv_fun_sub ((hV₀.differentiable one_ne_zero) _) ((hw1.differentiable one_ne_zero) _)
    simp only [gradient, hd, map_sub]
  refine ⟨h0, hA, hB, h2, h3, h4, ?_⟩
  rw [hid, integral_congr_ae (Eventually.of_forall hpt), integral_sub hA hB]

/-- **C3, close pairs** (L3609–L3614): for `|x − y| < 1`, under the local Hölder hypothesis,
`|Z(x) − Z(y)| ≤ 2L|γ(x)| |x−y|^α + L|γ(x) − γ(y)|`. -/
lemma norm_gField_sub_le_holder {L α : ℝ} (hα0 : 0 ≤ α) {γ w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) (x y : E n) (hxy : ‖x - y‖ < 1) :
    ‖gField γ w x - gField γ w y‖ ≤
      |γ x| * (2 * L * ‖x - y‖ ^ α) + |γ x - γ y| * L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hg : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ 2 * L * ‖x - y‖ ^ α := by
    rcases hα0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.rpow_zero, mul_one]
      refine (norm_sub_le _ _).trans ?_
      linarith [hw.2.1 x, hw.2.1 y]
    · have := hw.2.2 hpos x y (by rw [dist_eq_norm]; exact hxy)
      have : 0 ≤ L * ‖x - y‖ ^ α := mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _)
      nlinarith
  refine (norm_gField_sub_le hw.2.1 x y).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hg (abs_nonneg _)) le_rfl

/-- **C3, far pairs**: `|Z(x) − Z(y)| ≤ L(|γ(x)| + |γ(y)|)`. -/
lemma norm_gField_sub_le_far {γ w : (E n) → ℝ} {L : ℝ} (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L)
    (x y : E n) : ‖gField γ w x - gField γ w y‖ ≤ L * (|γ x| + |γ y|) := by
  refine (norm_sub_le _ _).trans ?_
  have := norm_gField_le (γ := γ) hw x
  have := norm_gField_le (γ := γ) hw y
  linarith

end RieszPoincare.Providers.BgIbp
