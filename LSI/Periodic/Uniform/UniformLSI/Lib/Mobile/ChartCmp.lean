module

public import Mathlib
public import UniformLSI.Lib.Mobile.RemainderC2
public import UniformLSI.Lib.Mobile.NewtonInt
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Lib.Kernel.Fubini

/-!
# Comparison of the torus kernel with the Newton heat potential in the chart
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- The kernel at `s = d - 2`. -/
def gKernel (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (x : Torus d) : ℝ :=
  kernel d ((d : ℝ) - 2) a (by omega)
    (by have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
    (by linarith) ha ε x

theorem integrableOn_shift {f : ℝ → ℝ} {c : ℝ} :
    IntegrableOn (fun u => f (u + c)) (Ioi 0) ↔ IntegrableOn f (Ioi c) := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) c
  have hme := measurableEmbedding_addRight c
  have h := hp.integrableOn_comp_preimage hme (s := Ioi c) (f := f)
  have hpre : (fun u : ℝ => u + c) ⁻¹' Ioi c = Ioi 0 := by
    ext u; simp
  rw [hpre] at h
  exact h

theorem integral_shift (f : ℝ → ℝ) (c : ℝ) :
    ∫ u in Ioi 0, f (u + c) = ∫ τ in Ioi c, f τ := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) c
  have hme := measurableEmbedding_addRight c
  have h := hp.setIntegral_preimage_emb hme f (Ioi c)
  have hpre : (fun u : ℝ => u + c) ⁻¹' Ioi c = Ioi 0 := by
    ext u; simp
  rw [hpre] at h
  exact h

theorem gKernel_rep (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) {x : Torus d}
    (hx : ε ≠ 0 ∨ x ≠ 0) :
    IntegrableOn (fun τ : ℝ => Lib.Kernel.hk d τ x - 1) (Ioi (ε : ℝ)) ∧
      gKernel d hd a ha ε x = a * ∫ τ in Ioi (ε : ℝ), (Lib.Kernel.hk d τ x - 1) := by
  have hd2 : 2 ≤ d := by omega
  have hsd : ((d : ℝ) - 2) < d := by linarith
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hint : ∀ u : ℝ, Lib.Kernel.integrand d ((d : ℝ) - 2) ε x u =
      Lib.Kernel.hk d (u + ε) x - 1 := by
    intro u
    unfold Lib.Kernel.integrand
    have : ((d : ℝ) - ((d : ℝ) - 2)) / 2 - 1 = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  have hI := Lib.Kernel.integrableOn_integrand d hsd ε x hx
  have hI' : IntegrableOn (fun u : ℝ => Lib.Kernel.hk d (u + ε) x - 1) (Ioi 0) := by
    refine hI.congr_fun (fun u _ => hint u) measurableSet_Ioi
  refine ⟨integrableOn_shift.mp hI', ?_⟩
  have hx' : ¬ (ε = 0 ∧ x = 0) := fun h => by
    rcases hx with h1 | h1
    · exact h1 h.1
    · exact h1 h.2
  unfold gKernel
  rw [Lib.Kernel.kernel_eq_integral d _ a hd2 hs0 hsd ha ε hx']
  have hG : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
  rw [hG, Real.Gamma_one, div_one]
  congr 1
  simp_rw [hint]
  exact integral_shift (fun τ => Lib.Kernel.hk d τ x - 1) ε

theorem gaussE_le_rpow {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (w : Eucl d) :
    gaussE d τ w ≤ gC d * τ ^ (-((d : ℝ) / 2)) := by
  rw [gaussE_eq hτ]
  have h1 : Real.exp (-(‖w‖ ^ 2 / (4 * τ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖w‖ ^ 2 / (4 * τ) := by positivity
    linarith
  have h2 : 0 ≤ τ ^ (-((d : ℝ) / 2)) := Real.rpow_nonneg hτ.le _
  have h3 : 0 ≤ gC d := by unfold gC; positivity
  calc gC d * (τ ^ (-((d : ℝ) / 2)) * Real.exp (-(‖w‖ ^ 2 / (4 * τ))))
      ≤ gC d * (τ ^ (-((d : ℝ) / 2)) * 1) := by gcongr
    _ = _ := by ring

theorem gauss_integrable_newton (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {e : ℝ} (he : 0 ≤ e) {w : Eucl d}
    (hw : 0 < e ∨ w ≠ 0) :
    IntegrableOn (fun τ : ℝ => gaussE d τ w) (Ioi e) ∧
      newtonHeat d a e w = a * ∫ τ in Ioi e, gaussE d τ w := by
  by_cases he0 : 0 < e
  · refine ⟨?_, by simp [newtonHeat, he0]⟩
    have hI : IntegrableOn (fun τ : ℝ => τ ^ (-((d : ℝ) / 2))) (Ioi e) := by
      refine integrableOn_Ioi_rpow_of_lt ?_ he0
      have := one_lt_half hd
      linarith
    have hI' : IntegrableOn (fun τ : ℝ => gC d * τ ^ (-((d : ℝ) / 2))) (Ioi e) := hI.const_mul _
    refine Integrable.mono' hI' ?_ ?_
    · exact ((continuousOn_gaussE_tau d w).mono (fun τ hτ => he0.trans hτ)).aestronglyMeasurable
        measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => ?_
      have hτ0 : 0 < τ := he0.trans hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussE_nonneg d hτ0 w)]
      exact gaussE_le_rpow hτ0 w
  · have h0 : e = 0 := le_antisymm (not_lt.mp he0) he
    have hw0 : w ≠ 0 := hw.resolve_left he0
    subst h0
    obtain ⟨h1, h2⟩ := newtonPot_eq_integral d hd a hw0
    refine ⟨h1, ?_⟩
    simp [newtonHeat, h2]

theorem liftE_ne_zero {d : ℕ} {w : Eucl d} (hw : ‖w‖ ≤ 1 / 2) (hw0 : w ≠ 0) :
    liftE d w ≠ 0 := by
  intro h
  have := torusDist_liftE hw
  rw [h] at this
  have h0 : torusDist (0 : Torus d) = 0 := by simp [torusDist]
  rw [h0] at this
  exact hw0 (norm_eq_zero.mp this.symm)

theorem gKernel_sub_newton (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (he1 : (ε : ℝ) ≤ 1)
    {w : Eucl d} (hw : ‖w‖ < 3 / 8) (hε : ε ≠ 0 ∨ w ≠ 0) :
    gKernel d hd a ha ε (liftE d w) - newtonHeat d a ε w = a * Phi d ε w := by
  have hx : ε ≠ 0 ∨ liftE d w ≠ 0 := by
    rcases hε with h | h
    · exact Or.inl h
    · exact Or.inr (liftE_ne_zero (by linarith) h)
  obtain ⟨hI1, hK⟩ := gKernel_rep d hd a ha ε hx
  have hpos : 0 < (ε : ℝ) ∨ w ≠ 0 := by
    rcases hε with h | h
    · exact Or.inl (by positivity)
    · exact Or.inr h
  obtain ⟨hI2, hN⟩ := gauss_integrable_newton d hd a (NNReal.coe_nonneg ε) hpos
  have hR : IntegrableOn (fun τ : ℝ => Rfun d τ w) (Ioi (ε : ℝ)) :=
    (hI1.sub hI2).congr_fun (fun τ _ => rfl) measurableSet_Ioi
  have hsub : ∫ τ in Ioi (ε : ℝ), Rfun d τ w =
      (∫ τ in Ioi (ε : ℝ), (Lib.Kernel.hk d τ (liftE d w) - 1)) -
        ∫ τ in Ioi (ε : ℝ), gaussE d τ w := integral_sub hI1 hI2
  have hsplit : ∫ τ in Ioi (ε : ℝ), Rfun d τ w = Phi d ε w := by
    have hU : Ioc (ε : ℝ) 1 ∪ Ioi 1 = Ioi (ε : ℝ) := Ioc_union_Ioi_eq_Ioi he1
    have hdis : Disjoint (Ioc (ε : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun τ h1 h2 => absurd h1.2 (not_le.mpr h2)
    rw [← hU]
    exact setIntegral_union hdis measurableSet_Ioi
      (hR.mono_set (by rw [← hU]; exact subset_union_left))
      (hR.mono_set (by rw [← hU]; exact subset_union_right))
  rw [hK, hN, ← hsplit, hsub]
  ring

theorem chart_comparison (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ≥0, (ε : ℝ) ≤ 1 → ∀ y : Eucl d, ‖y‖ ≤ 1 / 4 → (ε ≠ 0 ∨ y ≠ 0) →
      |gKernel d hd a ha ε (liftE d y) - newtonHeat d a ε y| ≤ C ∧
      ‖fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z)) y‖
        ≤ C := by
  obtain ⟨C1, hC1, hC⟩ := remainder_c2 d hd
  refine ⟨|a| * C1, by positivity, fun ε he1 y hy hε => ?_⟩
  set D : Eucl d → ℝ := fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z with hDdef
  have hy' : ‖y‖ < 3 / 8 := by linarith
  have hε0 : (0 : ℝ) ≤ ε := NNReal.coe_nonneg ε
  have hev1 : ∀ᶠ w in 𝓝 y, ‖w‖ < 3 / 8 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hy'
  have hev2 : ∀ᶠ w in 𝓝 y, ε ≠ 0 ∨ w ≠ 0 := by
    by_cases h0 : ε = 0
    · have hy0 : y ≠ 0 := hε.resolve_left (not_not.mpr h0)
      filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
      exact Or.inr hw
    · exact Eventually.of_forall fun _ => Or.inl h0
  have hD : D =ᶠ[𝓝 y] fun w => a * Phi d ε w := by
    filter_upwards [hev1, hev2] with w h1 h2
    exact gKernel_sub_newton d hd a ha ε he1 h1 h2
  have hP : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ (Phi d ε) w := by
    filter_upwards [hev1] with w h1
    exact (hC ε hε0 he1 w h1).1
  have hP' : DifferentiableAt ℝ (fderiv ℝ (Phi d ε)) y := (hC ε hε0 he1 y hy').2.1
  have hg : fderiv ℝ (fun w => a * Phi d ε w) =ᶠ[𝓝 y] fun w => a • fderiv ℝ (Phi d ε) w := by
    filter_upwards [hP] with w hw
    exact fderiv_const_mul hw a
  have hf1 : fderiv ℝ D y = a • fderiv ℝ (Phi d ε) y := by
    rw [hD.fderiv_eq]
    exact fderiv_const_mul (hC ε hε0 he1 y hy').1 a
  have hf2 : fderiv ℝ (fderiv ℝ D) y = a • fderiv ℝ (fderiv ℝ (Phi d ε)) y := by
    rw [(hD.fderiv.trans hg).fderiv_eq]
    exact fderiv_const_smul hP' a
  obtain ⟨_, _, c0, c1, c2⟩ := hC ε hε0 he1 y hy'
  refine ⟨?_, ?_, ?_⟩
  · have h := hD.self_of_nhds
    show |D y| ≤ _
    rw [h, abs_mul]
    rw [Real.norm_eq_abs] at c0
    gcongr
  · rw [hf1]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    gcongr
  · rw [hf2]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    gcongr

end

end UniformLSI.Lib.Mobile
