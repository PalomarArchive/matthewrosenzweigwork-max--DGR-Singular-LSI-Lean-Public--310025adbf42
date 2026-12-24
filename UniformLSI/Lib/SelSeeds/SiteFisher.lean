module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.SiteMean

/-!
# One-site bounds for the Fisher weight

`fisher_mean`: the conditional mean of the Fisher weight, via the source bound tested against
`ψ² e^{-U_i/2}` and `coulomb_source_fresh_nonneg`; `fisher_cent`: the centred bound via
`coulomb_bounded_source`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds UniformLSI.Lib.ReplGap
  UniformLSI.Lib.CondPI UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI

noncomputable section

section SiteFisher

variable {d N : ℕ} {G : Torus d → ℝ} {θ : ℝ → ℝ} {Cθ : ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ}
  {qp : ℝ}

theorem seedScore_nonneg (hG0 : ∀ x, 0 ≤ G x) {lam L T : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hT : 0 < T) (k : ℕ) (X : Config d N) (i : Fin N) : 0 ≤ seedScore G lam L T k X i := by
  rw [seedScore_eq G lam L hT]
  exact rowAfter_nonneg k _ _ fun j => phiT_nonneg hT (le_min (mul_nonneg hlam (hG0 _)) hL)

/-- The source profile `F = 1 - e^{-R_i}` on the slice. -/
theorem sourceF_bounds (hG0 : ∀ x, 0 ≤ G x) {lam L T : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hT : 0 < T) (k : ℕ) (X : Config d N) (i : Fin N) (z : Torus d) :
    0 ≤ 1 - Real.exp (-seedScore G lam L T k (Function.update X i z) i) ∧
      1 - Real.exp (-seedScore G lam L T k (Function.update X i z) i) ≤ 1 := by
  have h := seedScore_nonneg hG0 hlam hL hT k (Function.update X i z) i
  have h1 : Real.exp (-seedScore G lam L T k (Function.update X i z) i) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  exact ⟨by linarith, by linarith [Real.exp_pos (-seedScore G lam L T k (Function.update X i z) i)]⟩

variable (hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0))) (hG0 : ∀ x, 0 ≤ G x)
  (hGm : Measurable G)

include hG1 hG0 hGm in
theorem sourcePair_nonneg_fisher (hθ : IsSelCutoff θ Cθ) {lam L T K KF : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hT : 0 < T) (hK0 : 0 ≤ K) (k : ℕ) (X : Config d N)
    (i : Fin N) (hK : ∀ j, ∀ Y, covLap (fun Y : Config d 1 => G (Y 0 - X j)) Y ≤ K)
    (hKF : ((Finset.univ.erase i).card : ℝ) * (lam * K / (2 * T)) ≤ KF)
    (φ : Config d 1 → ℝ) (hφ : IsSmoothTest φ) (hφ0 : ∀ Y, 0 ≤ φ Y) :
    0 ≤ sourcePair (fun z => 1 - Real.exp (-seedScore G lam L T k (Function.update X i z) i))
      KF φ := by
  refine le_trans ?_ (fisher_source hG1 hG0 hGm hθ hlam hL hT hK0 k X i hK hKF φ hφ hφ0)
  exact integral_nonneg fun Y => mul_nonneg (div_nonneg (fisherW_nonneg hθ _ _ _ _ _ _)
    (fisherC_pos Cθ).le) (hφ0 Y)

include hG1 hG0 hGm in
/-- **Centred Fisher bound** on the slice. -/
theorem fisher_cent (hs : Std G β q qp) (hθ : IsSelCutoff θ Cθ) {qlo : ℝ} (hqlo : 0 < qlo)
    (hqb : ∀ i z, qlo ≤ q i z) {L T K KF KU : ℝ} (hL : 0 ≤ L) (hT : 0 < T) (hK0 : 0 ≤ K)
    (k : ℕ) (X : Config d N) (i : Fin N)
    (hK : ∀ j, ∀ Y, covLap (fun Y : Config d 1 => G (Y 0 - X j)) Y ≤ K)
    (hKF : ((Finset.univ.erase i).card : ℝ) * (β / N * K / (2 * T)) ≤ KF)
    (hKU : ∀ Y, covLap (fun Y : Config d 1 => sitePot G β X i (Y 0)) Y ≤ KU)
    (u : Config d 1 → ℝ) (hu : IsSmoothTest u) :
    ∫ Y, fisherW θ G (β / N) L T k (Function.update X i (Y 0)) i * u Y ^ 2
        ∂siteCond G β q X i ≤
      fisherC Cθ * (2 * (qp / qlo) * ∫ Y, ‖labeledGradient u hu Y‖ ^ 2 ∂siteCond G β q X i +
        2 * (qp / qlo) * (KF + KU) * ∫ Y, u Y ^ 2 ∂siteCond G β q X i) := by
  have hlam : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  set F : Torus d → ℝ := fun z => 1 - Real.exp (-seedScore G (β / N) L T k (Function.update X i z) i)
    with hFdef
  have hFm : Measurable F :=
    measurable_const.sub ((measurable_seedScore hGm (β / N) L hT k i).comp
      (measurable_update X)).neg.exp
  have hC1 := fisherC_pos Cθ
  set w : Torus d → ℝ := fun z => fisherW θ G (β / N) L T k (Function.update X i z) i / fisherC Cθ
    with hwdef
  have hwm : Measurable w :=
    ((bm_fisherW hG1 hG0 hGm hθ hlam hL hT k i).1.comp (measurable_update X)).div_const _
  have hw0 : ∀ z, 0 ≤ w z := fun z => div_nonneg (fisherW_nonneg hθ _ _ _ _ _ _) hC1.le
  have hq : ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qp :=
    Eventually.of_forall fun x => ⟨hqb i x, hs.qle i x⟩
  have h := coulomb_bounded_source hFm (fun z => (sourceF_bounds hG0 hlam hL hT k X i z).1)
    (fun z => (sourceF_bounds hG0 hlam hL hT k X i z).2)
    (sourcePair_nonneg_fisher hG1 hG0 hGm hθ hlam hL hT hK0 k X i hK hKF)
    (isSmoothTest_sitePot hG1 β X i) hKU (hs.qm i) hqlo hq hwm hw0
    (fisher_source hG1 hG0 hGm hθ hlam hL hT hK0 k X i hK hKF) u hu
  have e : (fun Y : Config d 1 => fisherW θ G (β / N) L T k (Function.update X i (Y 0)) i *
      u Y ^ 2) = fun Y => fisherC Cθ * (w (Y 0) * u Y ^ 2) := by
    funext Y
    rw [hwdef]
    field_simp
  rw [e, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h hC1.le

include hG1 hG0 hGm in
/-- **Fisher mean** on the slice. -/
theorem fisher_mean (hs : Std G β q qp) (hθ : IsSelCutoff θ Cθ) {L T T₀ D K KF : ℝ}
    (hL : 0 ≤ L) (hD : Doubling G D) {k : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀)
    (hTT₀ : T₀ < T / D) (hA₀ : 0 < T - D * T₀) (hK0 : 0 ≤ K)
    (hK : ∀ (x : Torus d) (Y : Config d 1), covLap (fun Y : Config d 1 => G (Y 0 - x)) Y ≤ K)
    (X : Config d N) (i : Fin N)
    (hKF : ((Finset.univ.erase i).card : ℝ) * (β / N * K / (2 * T)) ≤ KF) :
    ∫ Y, fisherW θ G (β / N) L T k (Function.update X i (Y 0)) i ∂siteCond G β q X i ≤
      fisherC Cθ * qp * Real.exp (-(T / 2)) / (1 - Real.exp (-1)) ^ 2 *
        (2 * (β / N * (marked G (β / N) k T₀ X i).card * K / (2 * (T - D * T₀))) +
          (2 * KF + 1 / 2 * (β / N * ((Finset.univ.erase i).card * K))) *
            (β / N * (marked G (β / N) k T₀ X i).card * (∫ x, G x ∂torusHaar d) /
              (T - D * T₀))) / siteZ G β q X i := by
  have hlam : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  have hT0 : 0 < T := by linarith
  set lam := β / N with hlamdef
  set A₀ := T - D * T₀ with hA₀def
  set Mk := marked G lam k T₀ X i with hMk
  set ψ := psiF G lam Mk X A₀ with hψdef
  have hψs : IsSmoothTest ψ := isSmoothTest_psiF hG1 lam Mk X A₀
  set Ut : Config d 1 → ℝ := fun Y => 1 / 2 * sitePot G β X i (Y 0) with hUt
  have hUts : IsSmoothTest Ut := by
    show ContDiff ℝ ∞ (fun y => 1 / 2 * ((fun Y : Config d 1 => sitePot G β X i (Y 0)) ∘
      coverProj) y)
    exact contDiff_const.mul (isSmoothTest_sitePot hG1 β X i)
  have hU0 : ∀ Y, 0 ≤ Ut Y := fun Y =>
    mul_nonneg (by norm_num) (sitePot_nonneg hs.g0 hs.β0 X i (Y 0))
  have hUL : ∀ Y, covLap Ut Y ≤ 1 / 2 * (lam * ((Finset.univ.erase i).card * K)) := fun Y => by
    rw [hUt, covLap_const_mul (isSmoothTest_sitePot hG1 β X i)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact covLap_sum_translate_le hG1 hlam hK _ X Y
  set φ : Config d 1 → ℝ := fun Y => ψ Y ^ 2 * Real.exp (-Ut Y) with hφdef
  have hφs : IsSmoothTest φ := isSmoothTest_sq_mul_exp hψs hUts
  have hφ0 : ∀ Y, 0 ≤ φ Y := fun Y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hKj : ∀ j, ∀ Y, covLap (fun Y : Config d 1 => G (Y 0 - X j)) Y ≤ K := fun j => hK (X j)
  -- the source tested against `φ`
  have hsrc := fisher_source hG1 hG0 hGm hθ hlam hL hT0 hK0 k X i hKj hKF φ hφs hφ0
  have hFm : Measurable fun z => 1 - Real.exp (-seedScore G lam L T k (Function.update X i z) i) :=
    measurable_const.sub ((measurable_seedScore hGm lam L hT0 k i).comp
      (measurable_update X)).neg.exp
  have hfresh := coulomb_source_fresh_nonneg hFm
    (fun z => (sourceF_bounds hG0 hlam hL hT0 k X i z).1)
    (fun z => (sourceF_bounds hG0 hlam hL hT0 k X i z).2)
    (sourcePair_nonneg_fisher hG1 hG0 hGm hθ hlam hL hT0 hK0 k X i hKj hKF) hUts hU0 hUL ψ hψs
  have hg := integral_grad_psi_le hG1 hG0 hlam hK0 hK Mk X hA₀
  have hp2 := integral_psi_sq_le hG1 hG0 hs.gi hlam Mk X hA₀
  -- the comparison on the torus
  set c₀ : ℝ := 1 - Real.exp (-1) with hc₀def
  have hc₀ : 0 < c₀ := by
    have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0); linarith
  have hC1 := fisherC_pos Cθ
  set cst : ℝ := qp * Real.exp (-(T / 2)) * fisherC Cθ / c₀ ^ 2 with hcst
  have hqp0 : ∀ z, 0 ≤ qp := fun z => (hs.q0 i z).trans (hs.qle i z)
  have hcst0 : 0 ≤ cst := by
    have := hqp0 0
    positivity
  have hBW := bm_fisherW hG1 hG0 hGm hθ hlam hL hT0 k i
  have hwB : BM (fun z => fisherW θ G lam L T k (Function.update X i z) i) :=
    hBW.comp (measurable_update X)
  have hφB : BM (fun z : Torus d => φ (fun _ => z)) :=
    ⟨(measurable_of_isSmoothTest hφs).comp (measurable_pi_iff.2 fun _ => measurable_id),
      (exists_bound_of_isSmoothTest hφs).imp fun C hC z => hC _⟩
  have hRHSi : Integrable (fun z => cst * (fisherW θ G lam L T k (Function.update X i z) i /
      fisherC Cθ * φ (fun _ => z))) (torusHaar d) :=
    (((hwB.mul (BM.const (1 / fisherC Cθ))).mul hφB).const_mul cst).integrable.congr
      (Eventually.of_forall fun z => by simp only; ring)
  have hcmp : ∫ z, siteWeight G β q X i z * fisherW θ G lam L T k (Function.update X i z) i
      ∂torusHaar d ≤ ∫ z, cst * (fisherW θ G lam L T k (Function.update X i z) i /
        fisherC Cθ * φ (fun _ => z)) ∂torusHaar d := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg
      (siteWeight_nonneg hs.q0 X i z) (fisherW_nonneg hθ _ _ _ _ _ _)) hRHSi
      (Eventually.of_forall fun z => ?_)
    simp only
    set fw := fisherW θ G lam L T k (Function.update X i z) i with hfw
    have hfw0 : 0 ≤ fw := fisherW_nonneg hθ _ _ _ _ _ _
    rcases hfw0.lt_or_eq with hpos | hzero
    · -- the seed probability is positive
      have hp : 0 < seedProb θ G lam L T k (Function.update X i z) i := by
        rcases (hθ.nonneg (seedScore G lam L T k (Function.update X i z) i)).lt_or_eq with h | h
        · exact h
        · exfalso
          have : fw = 0 := by
            rw [hfw]; unfold fisherW
            rw [show seedProb θ G lam L T k (Function.update X i z) i = 0 from h.symm, zero_mul,
              div_zero]
          linarith
      obtain ⟨hU, hW⟩ := seed_support hs.g0 hθ hs.β0 hD hk hT hT₀ hTT₀ X i z hp
      have hψz : c₀ ≤ ψ (fun _ => z) := by
        show c₀ ≤ 1 - Real.exp (-(markPot G lam k T₀ X i z / A₀))
        have h1 : 1 < markPot G lam k T₀ X i z / A₀ := by rw [lt_div_iff₀ hA₀]; linarith
        have := Real.exp_le_exp.2 (by linarith : -(markPot G lam k T₀ X i z / A₀) ≤ -1)
        rw [hc₀def]; linarith
      have hψ2 : 1 ≤ ψ (fun _ => z) ^ 2 / c₀ ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hc₀.le hψz 2
      have hsw : siteWeight G β q X i z ≤
          qp * Real.exp (-(T / 2)) * Real.exp (-Ut (fun _ => z)) := by
        unfold siteWeight
        rw [mul_assoc]
        have he : Real.exp (-sitePot G β X i z) ≤
            Real.exp (-(T / 2)) * Real.exp (-Ut (fun _ => z)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          simp only [hUt]
          linarith
        exact mul_le_mul (hs.qle i z) he (Real.exp_pos _).le (hqp0 z)
      have hE : 0 ≤ qp * Real.exp (-(T / 2)) * Real.exp (-Ut (fun _ => z)) := by
        have := hqp0 z; positivity
      calc siteWeight G β q X i z * fw
          ≤ qp * Real.exp (-(T / 2)) * Real.exp (-Ut (fun _ => z)) * fw :=
            mul_le_mul_of_nonneg_right hsw hfw0
        _ ≤ qp * Real.exp (-(T / 2)) * Real.exp (-Ut (fun _ => z)) * fw *
              (ψ (fun _ => z) ^ 2 / c₀ ^ 2) :=
            le_mul_of_one_le_right (mul_nonneg hE hfw0) hψ2
        _ = cst * (fw / fisherC Cθ * φ (fun _ => z)) := by
            rw [hcst, hφdef]; simp only
            field_simp
    · rw [← hzero]
      simp
  -- back to the slice
  have hconf : ∫ z, cst * (fisherW θ G lam L T k (Function.update X i z) i /
      fisherC Cθ * φ (fun _ => z)) ∂torusHaar d =
      cst * ∫ Y, fisherW θ G lam L T k (Function.update X i (Y 0)) i / fisherC Cθ * φ Y
        ∂configHaar d 1 := by
    rw [integral_const_mul, ← integral_config_one (fun z => fisherW θ G lam L T k
      (Function.update X i z) i / fisherC Cθ * φ (fun _ => z))]
    congr 1
  rw [integral_siteCond hs X i (fun z => fisherW θ G lam L T k (Function.update X i z) i)]
  refine div_le_div_of_nonneg_right ?_ (hs.siteZ_pos X i).le
  refine hcmp.trans ?_
  rw [hconf]
  have hKF0 : 0 ≤ KF := le_trans (by positivity) hKF
  have hbound : sourcePair (fun z => 1 - Real.exp (-seedScore G lam L T k
      (Function.update X i z) i)) KF φ ≤
      2 * (lam * Mk.card * K / (2 * A₀)) +
        (2 * KF + 1 / 2 * (lam * ((Finset.univ.erase i).card * K))) *
          (lam * Mk.card * (∫ x, G x ∂torusHaar d) / A₀) := by
    refine hfresh.trans ?_
    have hc : 0 ≤ 2 * KF + 1 / 2 * (lam * ((Finset.univ.erase i).card * K)) := by positivity
    have h1 : ∫ Y, ‖labeledGradient ψ hψs Y‖ ^ 2 ∂configHaar d 1 ≤ lam * Mk.card * K / (2 * A₀) :=
      hg
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left hp2 hc)
  calc cst * ∫ Y, fisherW θ G lam L T k (Function.update X i (Y 0)) i / fisherC Cθ * φ Y
        ∂configHaar d 1
      ≤ cst * (2 * (lam * Mk.card * K / (2 * A₀)) +
        (2 * KF + 1 / 2 * (lam * ((Finset.univ.erase i).card * K))) *
          (lam * Mk.card * (∫ x, G x ∂torusHaar d) / A₀)) :=
        mul_le_mul_of_nonneg_left (hsrc.trans hbound) hcst0
    _ = _ := by rw [hcst]; ring

end SiteFisher

end

end UniformLSI.Lib.SelSeeds

end
