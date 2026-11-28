import RieszPoincare.Providers.PConfining.FiniteGen

set_option autoImplicit false

/-!
# Pointwise bounds on the terms of `eq:eu-background-ibp` (source L3432–L3466)

For `F = f W^{-1/2}`, the configuration field `Y = (Z(xᵢ))ᵢ`, `Z = φ∇b`:
* `bg_well_le`: `|F² ∑ᵢ Zᵢ·∇V(xᵢ)| ≤ LΛ f² A_N + L² f²` for `V = V₀ − b` (L3443–L3444);
* `bg_test_le`: `|F D_Y F| ≤ L|f||∇f| + (a/2)L f²` (L3441–L3443);
* `bg_accel_le`: `|F² ∑ᵢ h∇h·∇b(xᵢ)| ≤ (a/2)L f²` (the `½∇γ·u` correction, L3433–L3437);
* `bg_pair_le`: `|F² D_Y βH_N| ≤ 3Lbsρ^θ (β/N) f² ∑_{close}(pᵢ+pⱼ)|z|^{-t} + 6Lbsβ(ρ^{α−s−1}+1) f²`
  (`#confining-pair-bound`, L3444–L3463).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.PConfining

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.Rperturb

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma normW_eq_sum_exp (a : ℝ) (X : ParticleConfig (n + 1) N) :
    normW n N a X = ∑ i, Real.exp (a * bracket (ParticlePosition X i)) := by
  simp [normW, softmaxNorm, radii]

/-- `F² ∑ᵢ φᵢ gᵢ = f² ∑ᵢ pᵢ gᵢ`. -/
lemma testF_sq_mul_sum (hN : 0 < N) (a : ℝ) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) (g : Fin N → ℝ) :
    testF n N a f X ^ 2 * ∑ i, Real.exp (a * bracket (ParticlePosition X i)) * g i =
      f X ^ 2 * ∑ i, softmaxWeight a (radii X) i * g i := by
  have hW := normW_pos (n := n) hN a X
  rw [testF_sq hN a f X, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← exp_div_normW (n := n) a X i]; ring

lemma sum_softmaxWeight_mul_bracket (a : ℝ) (X : ParticleConfig (n + 1) N) :
    ∑ i, softmaxWeight a (radii X) i * bracket (ParticlePosition X i) =
      softmaxMean a (radii X) := by
  simp [softmaxMean, radii]

lemma particlePosition_neg (v : ParticleConfig (n + 1) N) (i : Fin N) :
    ParticlePosition (-v) i = -ParticlePosition v i := by
  rw [← posCLM_apply, map_neg, posCLM_apply]

/-- Well term of the background IBP. -/
lemma bg_well_le (hN : 0 < N) {lam C₀ Λ L α a : ℝ} {V₀ w : (E n) → ℝ}
    (hV₀ : SmoothWell (n + 1) lam C₀ Λ V₀) (hw : SmoothBackground (n + 1) L α w)
    (f : ParticleConfig (n + 1) N → ℝ) (X : ParticleConfig (n + 1) N) :
    |testF n N a f X ^ 2 * ∑ i, ⟪ParticlePosition (commonField (bgField n a w) X) i,
        gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫| ≤
      L * Λ * (f X ^ 2 * softmaxMean a (radii X)) + L ^ 2 * f X ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hterm : ∀ i, |⟪ParticlePosition (commonField (bgField n a w) X) i,
      gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫| ≤
      Real.exp (a * bracket (ParticlePosition X i)) *
        (L * Λ * bracket (ParticlePosition X i) + L ^ 2) := by
    intro i
    set x := ParticlePosition X i
    rw [particlePosition_commonField]
    have hV₀d : DifferentiableAt ℝ V₀ x := (hV₀.1.differentiable (by simp)) x
    have hwd : DifferentiableAt ℝ w x := (hw.1.differentiable (by simp)) x
    have hg : gradient (fun x => V₀ x - w x) x = gradient V₀ x - gradient w x := by
      simp only [gradient, fderiv_fun_sub hV₀d hwd, map_sub]
    rw [hg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := norm_bgField_le a hw x
    have h2 : ‖gradient V₀ x - gradient w x‖ ≤ Λ * bracket x + L := by
      refine (norm_sub_le _ _).trans ?_
      have := hV₀.2.2.1 x
      have hgw := hw.2.1 x
      rw [← norm_gradient_eq'] at hgw
      linarith
    have h3 : 0 ≤ Λ * bracket x + L := (norm_nonneg _).trans h2
    calc ‖bgField n a w x‖ * ‖gradient V₀ x - gradient w x‖
        ≤ (L * Real.exp (a * bracket x)) * (Λ * bracket x + L) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hterm i)) (sq_nonneg _)).trans (le_of_eq ?_)
  rw [testF_sq_mul_sum hN a f X]
  have hs1 := sum_softmaxWeight hN a (radii X)
  have e : ∑ i, softmaxWeight a (radii X) i * (L * Λ * bracket (ParticlePosition X i) + L ^ 2) =
      L * Λ * softmaxMean a (radii X) + L ^ 2 := by
    calc ∑ i, softmaxWeight a (radii X) i * (L * Λ * bracket (ParticlePosition X i) + L ^ 2)
        = L * Λ * ∑ i, softmaxWeight a (radii X) i * bracket (ParticlePosition X i) +
            L ^ 2 * ∑ i, softmaxWeight a (radii X) i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_softmaxWeight_mul_bracket, hs1, mul_one]
  rw [e]; ring

/-- Acceleration correction `½∇γ·u`. -/
lemma bg_accel_le (hN : 0 < N) {L α a : ℝ} (ha : 0 ≤ a) {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w)
    (f : ParticleConfig (n + 1) N → ℝ) (X : ParticleConfig (n + 1) N) :
    |testF n N a f X ^ 2 * ∑ i, envH n a (ParticlePosition X i) *
        fderiv ℝ (envH n a) (ParticlePosition X i) (gradient w (ParticlePosition X i))| ≤
      a / 2 * L * f X ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hterm : ∀ i, |envH n a (ParticlePosition X i) *
      fderiv ℝ (envH n a) (ParticlePosition X i) (gradient w (ParticlePosition X i))| ≤
      Real.exp (a * bracket (ParticlePosition X i)) * (a / 2 * L) := by
    intro i
    refine (abs_envH_mul_fderiv_le ha _ _).trans ?_
    have hg := hw.2.1 (ParticlePosition X i)
    rw [← norm_gradient_eq'] at hg
    have hp := Real.exp_pos (a * bracket (ParticlePosition X i))
    have : 0 ≤ a / 2 * Real.exp (a * bracket (ParticlePosition X i)) := by positivity
    nlinarith
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hterm i)) (sq_nonneg _)).trans (le_of_eq ?_)
  rw [testF_sq_mul_sum hN a f X, ← Finset.sum_mul, sum_softmaxWeight hN]; ring

lemma norm_commonField_bg_le {L α a : ℝ} {w : (E n) → ℝ} (hw : SmoothBackground (n + 1) L α w)
    (X : ParticleConfig (n + 1) N) :
    ‖commonField (N := N) (bgField n a w) X‖ ≤ L * normW n N a X := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hW : 0 ≤ L * normW n N a X := by
    rw [normW_eq_sum_exp]; positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hW two_ne_zero).mp ?_
  rw [norm_sq_config', normW_eq_sum_exp, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity)
  rw [particlePosition_commonField]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_bgField_le a hw _) 2

/-- Derivative on the test: `|F D_Y F| ≤ L|f||∇f| + (a/2)L f²`. -/
lemma bg_test_le (hN : 0 < N) {L α a : ℝ} (ha : 0 ≤ a) {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) {f : ParticleConfig (n + 1) N → ℝ}
    (hf : Differentiable ℝ f) (X : ParticleConfig (n + 1) N) :
    |testF n N a f X * ⟪gradient (testF n N a f) X, commonField (bgField n a w) X⟫| ≤
      L * (|f X| * ‖gradient f X‖) + a / 2 * L * f X ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  set Y := commonField (N := N) (bgField n a w) X
  set W := normW n N a X
  have hW : 0 < W := normW_pos hN a X
  have hsq := Real.sqrt_pos.mpr hW
  have hsq2 : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW.le
  rw [inner_gradient_eq_fderiv, fderiv_testF_apply hN a hf X Y]
  have e : testF n N a f X * (fderiv ℝ f X Y / Real.sqrt W -
      f X * fderiv ℝ (normW n N a) X Y / (2 * W * Real.sqrt W)) =
      f X * fderiv ℝ f X Y / W - f X ^ 2 * fderiv ℝ (normW n N a) X Y / (2 * W ^ 2) := by
    show f X / Real.sqrt W * (fderiv ℝ f X Y / Real.sqrt W -
      f X * fderiv ℝ (normW n N a) X Y / (2 * W * Real.sqrt W)) = _
    have hu0 := hsq
    have hu2 := hsq2
    generalize Real.sqrt W = u at hu0 hu2 ⊢
    rw [← hu2]
    field_simp
  rw [e]
  have hY := norm_commonField_bg_le (a := a) hw X
  have hDf : |fderiv ℝ f X Y| ≤ ‖gradient f X‖ * (L * W) := by
    rw [← inner_gradient_eq_fderiv]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
  have hDW : |fderiv ℝ (normW n N a) X Y| ≤ a * (L * W ^ 2) := by
    refine (abs_fderiv_normW_le ha X Y).trans (mul_le_mul_of_nonneg_left ?_ ha)
    have h1 : ∀ i, envH n a (ParticlePosition X i) ^ 2 * ‖ParticlePosition Y i‖ ≤
        L * Real.exp (a * bracket (ParticlePosition X i)) ^ 2 := by
      intro i
      rw [envH_sq, particlePosition_commonField]
      have := norm_bgField_le a hw (ParticlePosition X i)
      have hp := Real.exp_pos (a * bracket (ParticlePosition X i))
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, show W = ∑ i, Real.exp (a * bracket (ParticlePosition X i)) from
      normW_eq_sum_exp a X]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (Real.exp_pos _).le) hL
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos hW, div_le_iff₀ hW]
    calc |f X| * |fderiv ℝ f X Y| ≤ |f X| * (‖gradient f X‖ * (L * W)) :=
          mul_le_mul_of_nonneg_left hDf (abs_nonneg _)
      _ = _ := by ring
  · have hW2 : 0 < 2 * W ^ 2 := by positivity
    rw [abs_div, abs_mul, abs_of_pos hW2, abs_of_nonneg (sq_nonneg _), div_le_iff₀ hW2]
    calc f X ^ 2 * |fderiv ℝ (normW n N a) X Y| ≤ f X ^ 2 * (a * (L * W ^ 2)) :=
          mul_le_mul_of_nonneg_left hDW (sq_nonneg _)
      _ = _ := by ring

/-- **Pair term of `eq:eu-background-ibp`** (`#confining-pair-bound`). -/
lemma bg_pair_le (hN : 0 < N) {s b β L α a t θ ρ c₁ : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hθ : 0 < θ)
    (ht : t = s + 1 - α + θ) (hρ : 0 < ρ) (hρc : ρ ≤ c₁) (hρ1 : ρ < 1) {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) (f : ParticleConfig (n + 1) N → ℝ)
    (X : ParticleConfig (n + 1) N) (hX : β = 0 ∨ X ∉ CollisionSet (n + 1) N) :
    |testF n N a f X ^ 2 * ⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
        commonField (bgField n a w) X⟫| ≤
      3 * L * b * s * ρ ^ θ * (β / N * (f X ^ 2 * closePairSum a t c₁ X)) +
        6 * L * b * s * β * (ρ ^ (α - s - 1) + 1) * f X ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcp := closePairSum_nonneg hN a t c₁ X
  have hρθ : 0 < ρ ^ θ := Real.rpow_pos_of_pos hρ _
  have hρα : 0 < ρ ^ (α - s - 1) := Real.rpow_pos_of_pos hρ _
  have hR0 : 0 ≤ 3 * L * b * s * ρ ^ θ * (β / N * (f X ^ 2 * closePairSum a t c₁ X)) +
      6 * L * b * s * β * (ρ ^ (α - s - 1) + 1) * f X ^ 2 := by positivity
  rcases hX with h0 | hX
  · subst h0
    have hg : gradient (fun _ : ParticleConfig (n + 1) N => (0 : ℝ)) X = 0 := by simp [gradient]
    simp only [zero_mul, pairInteraction_zero_coupling, hg, inner_zero_left, mul_zero, abs_zero]
    simpa using hR0
  have hcpl : 0 ≤ β * b * s := by positivity
  set Y := commonField (N := N) (bgField n a w) X
  set p := softmaxWeight a (radii X)
  have hW : 0 < normW n N a X := normW_pos hN a X
  have hp : ∀ i, 0 < p i := softmaxWeight_pos hN a (radii X)
  set K := ρ ^ (α - s - 1) + 1
  set T := ∑ i : Fin N, ∑ j : Fin N, if i < j then
    ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
      ‖ParticlePosition Y i - ParticlePosition Y j‖ else 0
  -- `|D_Y H| ≤ (coupling/N) T`
  have hup := neg_inner_gradient_pair_le hs hcpl hX Y
  have hlo := neg_inner_gradient_pair_le hs hcpl hX (-Y)
  have hT' : (∑ i : Fin N, ∑ j : Fin N, if i < j then
      ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
        ‖ParticlePosition (-Y) i - ParticlePosition (-Y) j‖ else 0) = T := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [particlePosition_neg, particlePosition_neg, neg_sub_neg, norm_sub_rev (ParticlePosition Y j)]
  rw [hT', inner_neg_right, neg_neg] at hlo
  have habs : |⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X, Y⟫| ≤
      β * b * s / N * T := abs_le.mpr ⟨by linarith, hlo⟩
  -- termwise bound
  have hterm : ∀ i j : Fin N, (if i < j then
      ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
        ‖ParticlePosition Y i - ParticlePosition Y j‖ else 0) ≤
      3 * L * (normW n N a X) * (ρ ^ θ * (if i < j ∧ ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
          (p i + p j) * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) +
        K * (if i < j then p i + p j else 0)) := by
    intro i j
    by_cases hij : i < j
    · have hz : 0 < ‖ParticlePosition X i - ParticlePosition X j‖ :=
        norm_pos_iff.mpr fun h => hX ⟨i, j, hij, sub_eq_zero.mp h⟩
      simp only [hij, if_true, true_and]
      rw [particlePosition_commonField, particlePosition_commonField]
      set x := ParticlePosition X i
      set y := ParticlePosition X j
      have hΦ : Real.exp (a * bracket x) + Real.exp (a * bracket y) = (normW n N a X) * (p i + p j) := by
        simp only [p, x, y, ← exp_div_normW (n := n) a X]
        field_simp
      have h := pair_source_le (D := ‖bgField n a w x - bgField n a w y‖)
        (Φ := Real.exp (a * bracket x) + Real.exp (a * bracket y)) hz (by positivity) hL hs hα1
        hθ ht hρ hρc hρ1 (fun h1 => norm_bgField_sub_le ha0 ha1 hα0 hα1 hw x y h1)
        (norm_bgField_sub_le_far a hw x y)
      refine h.trans (le_of_eq ?_)
      rw [hΦ]
      split_ifs <;> ring
    · simp only [hij, if_false, false_and, mul_zero, add_zero]
      positivity
  have hS := sum_pairs_weight_le (n := n) hN a X
  have hTb : T ≤ 3 * L * (normW n N a X) * (ρ ^ θ * closePairSum a t c₁ X + K * (2 * N)) := by
    calc T ≤ ∑ i : Fin N, ∑ j : Fin N, 3 * L * (normW n N a X) * (ρ ^ θ * (if i < j ∧
          ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
          (p i + p j) * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) +
          K * (if i < j then p i + p j else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = 3 * L * (normW n N a X) * (ρ ^ θ * closePairSum a t c₁ X + K * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then p i + p j else 0)) := by
          simp only [closePairSum, p, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), testF_sq hN a f X]
  calc f X ^ 2 / (normW n N a X) * |⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X, Y⟫|
      ≤ f X ^ 2 / (normW n N a X) * (β * b * s / N * (3 * L * (normW n N a X) * (ρ ^ θ * closePairSum a t c₁ X +
          K * (2 * N)))) := by
        gcongr
        exact habs.trans (mul_le_mul_of_nonneg_left hTb (by positivity))
    _ = _ := by field_simp; ring

end RieszPoincare.Providers.PConfining
