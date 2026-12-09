module

public import Mathlib
public import UniformLSI.Lib.Mobile.RangeBounds
public import UniformLSI.Lib.Kernel.Integrable

/-!
# The time integral of the remainder is `C²` near the origin, uniformly in the cutoff
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- The time integral of the remainder over `(e, 1] ∪ (1, ∞)`. -/
def Phi (d : ℕ) (e : ℝ) (w : Eucl d) : ℝ :=
  (∫ τ in Ioc e 1, Rfun d τ w) + ∫ τ in Ioi 1, Rfun d τ w

theorem continuousOn_gaussE_tau (d : ℕ) (w : Eucl d) :
    ContinuousOn (fun τ : ℝ => gaussE d τ w) (Ioi 0) := by
  intro τ hτ
  have hτ0 : 0 < τ := hτ
  refine ContinuousAt.continuousWithinAt ?_
  unfold gaussE
  refine ContinuousAt.mul ?_ ?_
  · exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))
  · refine Real.continuous_exp.continuousAt.comp ?_
    refine ContinuousAt.neg (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity))

theorem continuousOn_Rfun_tau (d : ℕ) (w : Eucl d) :
    ContinuousOn (fun τ : ℝ => Rfun d τ w) (Ioi 0) := by
  intro τ hτ
  have hτ0 : 0 < τ := hτ
  refine ContinuousAt.continuousWithinAt ?_
  unfold Rfun
  have h1 : ContinuousAt (fun τ : ℝ => Lib.Kernel.hk d τ (liftE d w)) τ :=
    (Lib.Kernel.continuousAt_hk hτ0 (liftE d w)).comp (f := fun τ : ℝ => (τ, liftE d w))
      (by fun_prop : Continuous fun τ : ℝ => (τ, liftE d w)).continuousAt
  exact (h1.sub continuousAt_const).sub ((continuousOn_gaussE_tau d w τ hτ).continuousAt
    (Ioi_mem_nhds hτ0))

theorem aemeasurable_Rfun_tau (d : ℕ) (w : Eucl d) {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : s ⊆ Ioi 0) : AEMeasurable (fun τ : ℝ => Rfun d τ w) (volume.restrict s) :=
  ((continuousOn_Rfun_tau d w).mono hs0).aemeasurable hs

theorem c2_conclusions {d : ℕ} {U : Set (Eucl d)} (hU : IsOpen U) {F : Eucl d → ℝ}
    {G : Eucl d → (Eucl d →L[ℝ] ℝ)} {H : Eucl d → (Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ)}
    (h : ∀ z ∈ U, HasFDerivAt F (G z) z ∧ HasFDerivAt G (H z) z) :
    ∀ z ∈ U, DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ (fderiv ℝ F) z ∧
      fderiv ℝ F z = G z ∧ fderiv ℝ (fderiv ℝ F) z = H z := by
  intro z hz
  have hF : fderiv ℝ F =ᶠ[𝓝 z] G := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (h w hw).1.fderiv
  have h2 : HasFDerivAt (fderiv ℝ F) (H z) z := (h z hz).2.congr_of_eventuallyEq hF
  exact ⟨(h z hz).1.differentiableAt, h2.differentiableAt, (h z hz).1.fderiv, h2.fderiv⟩

theorem remainder_c2 (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 ≤ e → e ≤ 1 → ∀ z : Eucl d, ‖z‖ < 3 / 8 →
      DifferentiableAt ℝ (Phi d e) z ∧ DifferentiableAt ℝ (fderiv ℝ (Phi d e)) z ∧
      ‖Phi d e z‖ ≤ C ∧ ‖fderiv ℝ (Phi d e) z‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (Phi d e)) z‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := Rfun_small_c2 d
  obtain ⟨Cf, hCf0, hCf⟩ := Rfun_big_c2 d
  set Mb : ℝ → ℝ := fun τ => Cf * Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) +
    (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) with hMb
  have hI1 : IntegrableOn (fun τ : ℝ => Real.exp (-(4 * Real.pi ^ 2 * (τ - 1)))) (Ioi 1) := by
    have h : IntegrableOn (fun x : ℝ => Real.exp (4 * Real.pi ^ 2) *
        Real.exp (-(4 * Real.pi ^ 2) * x)) (Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 (b := 4 * Real.pi ^ 2) (by positivity)).const_mul
        (Real.exp (4 * Real.pi ^ 2))
    refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only
    rw [← Real.exp_add]; congr 1; ring
  have hI2 : IntegrableOn (fun τ : ℝ => τ ^ (-((d : ℝ) / 2))) (Ioi 1) := by
    refine integrableOn_Ioi_rpow_of_lt ?_ (by norm_num)
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hMint : IntegrableOn Mb (Ioi 1) :=
    (hI1.const_mul Cf).add (hI2.const_mul _)
  have hMb0 : ∀ τ, 1 ≤ τ → 0 ≤ Mb τ := fun τ hτ => by
    have : 0 < τ := by linarith
    simp only [hMb]; positivity
  set IM := ∫ τ in Ioi 1, Mb τ with hIM
  have hIM0 : 0 ≤ IM := setIntegral_nonneg measurableSet_Ioi fun τ hτ => hMb0 τ (le_of_lt hτ)
  refine ⟨B + IM, by linarith, fun e he0 he1 z hz => ?_⟩
  set U : Set (Eucl d) := Metric.ball 0 (3 / 8) with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by simpa [hU] using hz
  have hUn : ∀ w ∈ U, ‖w‖ < 3 / 8 := fun w hw => by simpa [hU] using hw
  -- the short range
  have hA := c2_param_integral (volume.restrict (Ioc e 1)) hUo (fun τ w => Rfun d τ w)
    (fun _ => B) (integrable_const B)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ w hw =>
      (hB τ (he0.trans_lt hτ.1) hτ.2 w (hUn w hw)).1)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ w hw =>
      (hB τ (he0.trans_lt hτ.1) hτ.2 w (hUn w hw)).2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ w hw =>
      (hB τ (he0.trans_lt hτ.1) hτ.2 w (hUn w hw)).2.2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ w hw =>
      (hB τ (he0.trans_lt hτ.1) hτ.2 w (hUn w hw)).2.2.2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ w hw =>
      (hB τ (he0.trans_lt hτ.1) hτ.2 w (hUn w hw)).2.2.2.2)
    (fun w _ => aemeasurable_Rfun_tau d w measurableSet_Ioc
      (fun τ hτ => he0.trans_lt hτ.1))
  -- the long range
  have hw1 : ∀ w ∈ U, ‖w‖ ≤ 1 := fun w hw => by have := hUn w hw; linarith
  have hBg := c2_param_integral (volume.restrict (Ioi 1)) hUo (fun τ w => Rfun d τ w)
    Mb hMint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ w hw =>
      (hCf τ (le_of_lt hτ) w (hw1 w hw)).1)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ w hw =>
      (hCf τ (le_of_lt hτ) w (hw1 w hw)).2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ w hw =>
      (hCf τ (le_of_lt hτ) w (hw1 w hw)).2.2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ w hw =>
      (hCf τ (le_of_lt hτ) w (hw1 w hw)).2.2.2.1)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ w hw =>
      (hCf τ (le_of_lt hτ) w (hw1 w hw)).2.2.2.2)
    (fun w _ => aemeasurable_Rfun_tau d w measurableSet_Ioi
      (fun τ hτ => lt_trans zero_lt_one hτ))
  have hF := c2_conclusions (F := Phi d e)
    (G := fun w => (∫ τ in Ioc e 1, fderiv ℝ (Rfun d τ) w) + ∫ τ in Ioi 1, fderiv ℝ (Rfun d τ) w)
    (H := fun w => (∫ τ in Ioc e 1, fderiv ℝ (fderiv ℝ (Rfun d τ)) w) +
      ∫ τ in Ioi 1, fderiv ℝ (fderiv ℝ (Rfun d τ)) w) hUo
    (fun w hw => ⟨(hA w hw).1.add (hBg w hw).1, (hA w hw).2.1.add (hBg w hw).2.1⟩) z hzU
  obtain ⟨hd1, hd2, he1, he2⟩ := hF
  have hAI : ∫ τ in Ioc e 1, B ≤ B := by
    rw [setIntegral_const, smul_eq_mul]
    have : volume.real (Ioc e 1) = 1 - e := by
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    rw [this]
    nlinarith
  obtain ⟨_, _, a0, a1, a2⟩ := hA z hzU
  obtain ⟨_, _, b0, b1, b2⟩ := hBg z hzU
  refine ⟨hd1, hd2, ?_, ?_, ?_⟩
  · calc ‖Phi d e z‖ ≤ ‖∫ τ in Ioc e 1, Rfun d τ z‖ + ‖∫ τ in Ioi 1, Rfun d τ z‖ :=
        norm_add_le _ _
      _ ≤ _ := by linarith
  · rw [he1]
    refine (norm_add_le _ _).trans ?_
    linarith
  · rw [he2]
    refine (norm_add_le (∫ τ in Ioc e 1, fderiv ℝ (fderiv ℝ (Rfun d τ)) z)
      (∫ τ in Ioi 1, fderiv ℝ (fderiv ℝ (Rfun d τ)) z)).trans ?_
    linarith

end

end UniformLSI.Lib.Mobile
