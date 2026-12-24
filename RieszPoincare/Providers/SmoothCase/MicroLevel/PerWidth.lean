module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.Fibre

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#unconditioning` at a fixed width (L1515–L1521)

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper with a distinct name).

`perWidth_bound`: at a fixed width `ρ = w/2` and tile centre `c`, if the unnormalised fibre
inequality `∫_{E ∩ A} f² W ≤ ∫_E (K Gr_S + p f²) W` holds at every permitted datum with `S ≠ ∅`
(`E = J^S`, `W` the Gibbs weight with the exterior frozen), then
`∫ 1_{perm} 1_A f² dP ≤ ∫ 1_{perm} (K Gr_{S(X)} + p f²) dP`, by disintegrating `P` over the
mobile set `S(X)` (`lintegral_canonicalLaw_blockSel`) and transferring the fibre inequality to
the Gibbs conditionals (`lintegral_tilt_indicator_le`). The datum `S = ∅` is trivial: `A`
forces a mobile label.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

theorem perWidth_bound (hd : 2 ≤ d) {s a : ℝ} (hs : 0 ≤ s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) {qh : ℝ}
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ qh) (hq1 : 0 < ∫ x, q x) {β : ℝ} (hβ : 0 ≤ β)
    (c : UnitAddTorus (Fin d)) (ρ : ℝ) (Perm A : Set (Configuration d N))
    (hPm : MeasurableSet Perm) (hAm : MeasurableSet A)
    (hPdep : ∀ (S : Finset (Fin N)) (X Y Y' : Configuration d N), (∀ k ∉ S, ρ < ‖X k - c‖) →
      Y ∈ mobileEvent S c ρ → Y' ∈ mobileEvent S c ρ → blockMerge S X Y ∈ Perm →
        blockMerge S X Y' ∈ Perm)
    (hAne : ∀ Z ∈ A, (mobileSet c ρ Z).Nonempty)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) {K p : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hfib : ∀ (S : Finset (Fin N)), S.Nonempty → ∀ X : Configuration d N,
      mobileSet c ρ X = S → X ∈ Perm →
      ∫ Y in mobileEvent S c ρ ∩ {Y | blockMerge S X Y ∈ A},
          f (blockMerge S X Y) ^ 2 * GibbsWeight (RieszKernel d s a 0) q β (blockMerge S X Y) ≤
        ∫ Y in mobileEvent S c ρ, (K * grS f S (blockMerge S X Y) + p * f (blockMerge S X Y) ^ 2) *
          GibbsWeight (RieszKernel d s a 0) q β (blockMerge S X Y)) :
    ∫⁻ X, Perm.indicator (A.indicator fun X => ENNReal.ofReal (f X ^ 2)) X
        ∂(CanonicalLaw (RieszKernel d s a 0) q β) ≤
      ∫⁻ X, Perm.indicator (fun X => ENNReal.ofReal (K * grS f (mobileSet c ρ X) X + p * f X ^ 2)) X
        ∂(CanonicalLaw (RieszKernel d s a 0) q β) := by
  classical
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set g := RieszKernel d s a 0 with hgdef
  set W := GibbsWeight (N := N) g q β with hWdef
  have hgm : Measurable g := Assembly.measurable_rieszKernel hd a hs hsd ha
  obtain ⟨c₀, hc₀, hgl⟩ := Assembly.rieszKernel_lower hd a hs hsd ha
  have hq0 : ∀ x, 0 ≤ q x := fun x => (hq x).1
  have hWm : Measurable W := RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q hgm hqm β
  have hW0 : ∀ Z, 0 ≤ W Z := fun Z =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => hq0 _)
  have hWb : ∀ Z, W Z ≤ Real.exp (β * c₀ * N) * qh ^ N := fun Z => gibbsWeight_le g q hc₀ hgl hq hβ Z
  obtain ⟨-, hfm, ⟨Mf, hMf⟩, -, ⟨Me, hMe⟩⟩ := Assembly.smoothCore_lift hf
  have hgrb : ∀ S Z, grS f S Z ≤ Me := fun S Z => (blockGradient_le f S Z).trans (hMe Z)
  set σ := mobileSet (N := N) c ρ with hσdef
  have hσ : Measurable σ := measurable_mobileSet c ρ
  have hGm : Measurable fun X => grS f (σ X) X := by
    have e : (fun X => grS f (σ X) X) = fun X => ∑ k : Fin N,
        if ‖X k - c‖ ≤ ρ then ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2 else 0 := by
      funext X
      simp only [grS, hσdef, mobileSet]
      rw [Finset.sum_filter]
    rw [e]
    refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le ((continuous_norm.comp ((continuous_apply k).sub
        continuous_const)).measurable) measurable_const
    · exact Finset.measurable_sum _ fun a _ =>
        (measurable_coordinateGradient_apply hf (k, a)).pow_const 2
  set H : Configuration d N → ℝ≥0∞ := Perm.indicator (A.indicator fun X => ENNReal.ofReal (f X ^ 2))
    with hHdef
  set H' : Configuration d N → ℝ≥0∞ :=
    Perm.indicator (fun X => ENNReal.ofReal (K * grS f (σ X) X + p * f X ^ 2)) with hH'def
  have hHm : Measurable H :=
    ((ENNReal.measurable_ofReal.comp (hfm.pow_const 2)).indicator hAm).indicator hPm
  have hH'm : Measurable H' :=
    (ENNReal.measurable_ofReal.comp ((hGm.const_mul K).add
      ((hfm.pow_const 2).const_mul p))).indicator hPm
  rw [lintegral_canonicalLaw_blockSel g q hgm c₀ hc₀ hgl hqm hq0 hq1 β hβ σ hσ H hHm,
    lintegral_canonicalLaw_blockSel g q hgm c₀ hc₀ hgl hqm hq0 hq1 β hβ σ hσ H' hH'm]
  refine Finset.sum_le_sum fun S _ => lintegral_mono fun X => ?_
  by_cases hext : ∀ k ∉ S, ρ < ‖X k - c‖
  swap
  · have h0 : ∀ Y, ({Z | σ Z = S} : Set (Configuration d N)).indicator H (blockMerge S X Y) = 0 :=
      fun Y => Set.indicator_of_notMem
        (show blockMerge S X Y ∉ {Z | σ Z = S} from mobileSet_blockMerge_ne hext Y) _
    simp only [h0, lintegral_zero, zero_le]
  set E := mobileEvent S c ρ with hEdef
  have hEm : MeasurableSet E := by
    have e : E = ⋂ k ∈ S, {Y : Configuration d N | ‖Y k - c‖ ≤ ρ} := by
      ext Y; simp [hEdef, mobileEvent]
    rw [e]
    exact MeasurableSet.biInter S.countable_toSet fun k _ => measurableSet_le
      ((continuous_norm.comp ((continuous_apply k).sub continuous_const)).measurable)
      measurable_const
  have eS : ∀ (G : Configuration d N → ℝ≥0∞) (Y : Configuration d N),
      ({Z | σ Z = S} : Set (Configuration d N)).indicator G (blockMerge S X Y) =
        E.indicator (fun Y => G (blockMerge S X Y)) Y := by
    intro G Y
    by_cases hY : Y ∈ E
    · have : σ (blockMerge S X Y) = S := (mobileSet_blockMerge_eq_iff hext Y).2 hY
      simp [Set.indicator, hY, this]
    · have : σ (blockMerge S X Y) ≠ S := fun h => hY ((mobileSet_blockMerge_eq_iff hext Y).1 h)
      simp [Set.indicator, hY, this]
  simp_rw [eS]
  by_cases hP : ∃ Y₀ ∈ E, blockMerge S X Y₀ ∈ Perm
  swap
  · push Not at hP
    have h0 : ∀ Y, E.indicator (fun Y => H (blockMerge S X Y)) Y = 0 := by
      intro Y
      by_cases hY : Y ∈ E
      · simp [Set.indicator, hY, hHdef, hP Y hY]
      · simp [Set.indicator, hY]
    simp only [h0, lintegral_zero, zero_le]
  obtain ⟨Y₀, hY₀, hP₀⟩ := hP
  have hPall : ∀ Y ∈ E, blockMerge S X Y ∈ Perm := fun Y hY => hPdep S X Y₀ Y hext hY₀ hY hP₀
  have hσE : ∀ Y ∈ E, σ (blockMerge S X Y) = S := fun Y hY => (mobileSet_blockMerge_eq_iff hext Y).2 hY
  rcases S.eq_empty_or_nonempty with hS | hSne
  · have h0 : ∀ Y, E.indicator (fun Y => H (blockMerge S X Y)) Y = 0 := by
      intro Y
      by_cases hY : Y ∈ E
      · have hA : blockMerge S X Y ∉ A := fun hA => by
          have := hAne _ hA
          rw [hσE Y hY, hS] at this
          exact Finset.not_nonempty_empty this
        simp [Set.indicator, hY, hHdef, hA]
      · simp [Set.indicator, hY]
    simp only [h0, lintegral_zero, zero_le]
  -- the fibre inequality at the datum `X' = X^{S←Y₀}`
  set X' := blockMerge S X Y₀ with hX'
  have hX'σ : σ X' = S := hσE Y₀ hY₀
  have hmerge : ∀ Y, blockMerge S X' Y = blockMerge S X Y := fun Y => blockMerge_blockMerge_left S X Y Y₀
  have hfib' := hfib S hSne X' hX'σ hP₀
  simp only [hmerge] at hfib'
  set A' := {Y : Configuration d N | blockMerge S X Y ∈ A} with hA'def
  have hA'm : MeasurableSet A' := hAm.preimage (measurable_blockMerge_right S X)
  set F : Configuration d N → ℝ := fun Y => f (blockMerge S X Y) with hFdef
  set V : Configuration d N → ℝ := fun Y => W (blockMerge S X Y) with hVdef
  have hFm : Measurable F := hfm.comp (measurable_blockMerge_right S X)
  have hVm : Measurable V := hWm.comp (measurable_blockMerge_right S X)
  set φ₁ : Configuration d N → ℝ := A'.indicator fun Y => F Y ^ 2 with hφ₁
  set φ₂ : Configuration d N → ℝ := fun Y => K * grS f S (blockMerge S X Y) + p * F Y ^ 2 with hφ₂
  have hφ₁m : Measurable φ₁ := (hFm.pow_const 2).indicator hA'm
  have hφ₂m : Measurable φ₂ :=
    ((measurable_grS hf S).comp (measurable_blockMerge_right S X)).const_mul K |>.add
      ((hFm.pow_const 2).const_mul p)
  have hF2b : ∀ Y, F Y ^ 2 ≤ Mf ^ 2 := fun Y => by
    have := hMf (blockMerge S X Y)
    nlinarith [abs_nonneg (F Y), sq_abs (F Y)]
  have hφ₁0 : ∀ Y, 0 ≤ φ₁ Y := fun Y => Set.indicator_nonneg (fun _ _ => sq_nonneg _) Y
  have hφ₂0 : ∀ Y, 0 ≤ φ₂ Y := fun Y =>
    add_nonneg (mul_nonneg hK (grS_nonneg _ _ _)) (mul_nonneg hp (sq_nonneg _))
  have hφ₁b : ∀ Y, φ₁ Y ≤ Mf ^ 2 := fun Y => by
    simp only [hφ₁, Set.indicator]
    split_ifs
    · exact hF2b Y
    · exact sq_nonneg _
  have hφ₂b : ∀ Y, φ₂ Y ≤ K * Me + p * Mf ^ 2 := fun Y => by
    have h1 := mul_le_mul_of_nonneg_left (hgrb S (blockMerge S X Y)) hK
    have h2 := mul_le_mul_of_nonneg_left (hF2b Y) hp
    simp only [hφ₂]; linarith
  have eL : ∀ Y, E.indicator (fun Y => H (blockMerge S X Y)) Y =
      E.indicator (fun Y => ENNReal.ofReal (φ₁ Y)) Y := by
    intro Y
    by_cases hY : Y ∈ E
    · simp only [Set.indicator_of_mem hY, hHdef, Set.indicator_of_mem (hPall Y hY), hφ₁]
      by_cases hA : blockMerge S X Y ∈ A
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (show Y ∈ A' from hA)]
      · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (show Y ∉ A' from hA),
          ENNReal.ofReal_zero]
    · simp [Set.indicator, hY]
  have eR : ∀ Y, E.indicator (fun Y => H' (blockMerge S X Y)) Y =
      E.indicator (fun Y => ENNReal.ofReal (φ₂ Y)) Y := by
    intro Y
    by_cases hY : Y ∈ E
    · simp only [Set.indicator_of_mem hY, hH'def, Set.indicator_of_mem (hPall Y hY), hφ₂,
        hσE Y hY, hFdef]
    · simp [Set.indicator, hY]
  simp_rw [eL, eR]
  have hlaw : blockLaw S W X = NormalizedTilt volume V := rfl
  rw [hlaw]
  refine lintegral_tilt_indicator_le hVm (fun Y => hW0 _) (fun Y => hWb _) hEm hφ₁m hφ₂m hφ₁0 hφ₂0
    hφ₁b hφ₂b ?_
  have eφ₁ : ∫ Y in E, φ₁ Y * V Y = ∫ Y in E ∩ A', F Y ^ 2 * V Y := by
    simp_rw [hφ₁, ← Set.indicator_mul_left]
    exact setIntegral_indicator hA'm
  rw [eφ₁]
  exact hfib'

end RieszPoincare.Providers.SmoothCase.MicroLevel
