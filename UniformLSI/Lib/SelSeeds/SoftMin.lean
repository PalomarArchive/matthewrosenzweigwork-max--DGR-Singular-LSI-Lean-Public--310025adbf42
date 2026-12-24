module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Lap
public import UniformLSI.Lib.Seeds.SourceSmooth
public import UniformLSI.Lib.UpperLap.Lift

/-!
# The minimum of smooth branches carries their gradient densities

If `u_b` are smooth with `Δu_b ≤ K_F - g_b`, `g_b ≥ 0`, and `w ≤ g_b` wherever the branch `b`
attains the minimum `F = min_b u_b`, then `∫ w φ ≤ K_F ∫ φ - ∫ F Δφ` for all nonnegative smooth
`φ` (`softmin_source`).  The proof smooths the minimum by `F_δ = -δ log ∑_b e^{-u_b/δ}`, whose
Laplacian is at most `∑_b π_b Δu_b`, and lets `δ ↓ 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap UniformLSI.Lib.Seeds

noncomputable section

section SoftMin

variable {d : ℕ}

/-- The soft minimum at scale `δ`. -/
def softMin {ι : Type*} (s : Finset ι) (u : ι → Config d 1 → ℝ) (δ : ℝ) (Y : Config d 1) : ℝ :=
  -δ * Real.log (∑ b ∈ s, Real.exp (-(u b Y / δ)))

/-- The soft-min weights. -/
def softW {ι : Type*} (s : Finset ι) (u : ι → Config d 1 → ℝ) (δ : ℝ) (b : ι) (Y : Config d 1) :
    ℝ :=
  Real.exp (-(u b Y / δ)) / ∑ c ∈ s, Real.exp (-(u c Y / δ))

variable {ι : Type*} (s : Finset ι) {u : ι → Config d 1 → ℝ}

theorem sum_exp_pos (hs : s.Nonempty) (δ : ℝ) (Y : Config d 1) : 0 < ∑ b ∈ s, Real.exp (-(u b Y / δ)) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

theorem softW_nonneg (δ : ℝ) (b : ι) (Y : Config d 1) : 0 ≤ softW s u δ b Y :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem sum_softW (hs : s.Nonempty) (δ : ℝ) (Y : Config d 1) : ∑ b ∈ s, softW s u δ b Y = 1 := by
  unfold softW
  rw [← Finset.sum_div, div_self (sum_exp_pos s hs δ Y).ne']

theorem isSmoothTest_softMin (hs : s.Nonempty) (hu : ∀ b ∈ s, IsSmoothTest (u b)) (δ : ℝ) :
    IsSmoothTest (softMin s u δ) := by
  show ContDiff ℝ ∞ (fun y => -δ * Real.log (∑ b ∈ s, Real.exp (-((u b ∘ coverProj) y / δ))))
  refine contDiff_const.mul (ContDiff.log ?_ fun y => (sum_exp_pos s hs δ (coverProj y)).ne')
  exact ContDiff.sum fun b hb => (((hu b hb).div_const δ).neg).exp

theorem covLap_softMin_le (hs : s.Nonempty) (hu : ∀ b ∈ s, IsSmoothTest (u b)) {δ : ℝ} (hδ : 0 < δ)
    (Y : Config d 1) :
    covLap (softMin s u δ) Y ≤ ∑ b ∈ s, softW s u δ b Y * covLap (u b) Y := by
  have h := laplacian_softmin_le s hs (u := fun b => u b ∘ coverProj)
    (fun b hb => contDiff_two_of_infty (hu b hb)) hδ (coverRep Y)
  simp only [Function.comp_apply, Calculus.coverProj_coverRep] at h
  exact h

/-- `F - δ log |s| ≤ F_δ ≤ F`. -/
theorem softMin_le (hs : s.Nonempty) (δ : ℝ) (hδ : 0 < δ) (Y : Config d 1) :
    softMin s u δ Y ≤ s.inf' hs (fun c => u c Y) := by
  obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_inf' hs (fun c => u c Y)
  unfold softMin
  have h1 : Real.exp (-(u b Y / δ)) ≤ ∑ c ∈ s, Real.exp (-(u c Y / δ)) :=
    Finset.single_le_sum (f := fun c => Real.exp (-(u c Y / δ))) (fun c _ => (Real.exp_pos _).le) hb
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  rw [hbe]
  have : -δ * Real.log (∑ c ∈ s, Real.exp (-(u c Y / δ))) ≤ -δ * (-(u b Y / δ)) :=
    mul_le_mul_of_nonpos_left h2 (by linarith)
  rw [show -δ * (-(u b Y / δ)) = u b Y by field_simp] at this
  exact this

theorem le_softMin (hs : s.Nonempty) (δ : ℝ) (hδ : 0 < δ) (Y : Config d 1) :
    s.inf' hs (fun c => u c Y) - δ * Real.log s.card ≤ softMin s u δ Y := by
  set F := s.inf' hs (fun c => u c Y)
  unfold softMin
  have h1 : ∑ c ∈ s, Real.exp (-(u c Y / δ)) ≤ s.card * Real.exp (-(F / δ)) := by
    have : ∀ c ∈ s, Real.exp (-(u c Y / δ)) ≤ Real.exp (-(F / δ)) := fun c hc => by
      refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hδ.le))
      exact Finset.inf'_le _ hc
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h2 := Real.log_le_log (sum_exp_pos s hs δ Y) h1
  rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  have : -δ * (Real.log s.card + -(F / δ)) ≤ -δ * Real.log (∑ c ∈ s, Real.exp (-(u c Y / δ))) :=
    mul_le_mul_of_nonpos_left h2 (by linarith)
  rw [show -δ * (Real.log s.card + -(F / δ)) = F - δ * Real.log s.card by field_simp; ring] at this
  exact this

/-- The weight of a branch above the minimum is at most `e^{-(u_b - F)/δ}`. -/
theorem softW_le (hs : s.Nonempty) (δ : ℝ) (hδ : 0 < δ) (b : ι) (Y : Config d 1) :
    softW s u δ b Y ≤ Real.exp (-((u b Y - s.inf' hs (fun c => u c Y)) / δ)) := by
  obtain ⟨c, hc, hce⟩ := Finset.exists_mem_eq_inf' hs (fun c => u c Y)
  unfold softW
  have h1 : Real.exp (-(u c Y / δ)) ≤ ∑ c ∈ s, Real.exp (-(u c Y / δ)) :=
    Finset.single_le_sum (f := fun c => Real.exp (-(u c Y / δ))) (fun c _ => (Real.exp_pos _).le) hc
  rw [div_le_iff₀ (sum_exp_pos s hs δ Y), hce]
  calc Real.exp (-(u b Y / δ)) = Real.exp (-((u b Y - u c Y) / δ)) * Real.exp (-(u c Y / δ)) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- **Soft-min source bound.** -/
theorem softmin_source (hs : s.Nonempty) (hu : ∀ b ∈ s, IsSmoothTest (u b))
    {g : ι → Config d 1 → ℝ} (hg0 : ∀ b ∈ s, ∀ Y, 0 ≤ g b Y) (KF : ℝ)
    (hL : ∀ b ∈ s, ∀ Y, covLap (u b) Y ≤ KF - g b Y)
    {F : Config d 1 → ℝ} (hFm : Measurable F) (hF : ∀ Y, F Y = s.inf' hs (fun c => u c Y))
    {w : Config d 1 → ℝ} (hwm : Measurable w) (hw0 : ∀ Y, 0 ≤ w Y) {Cw : ℝ}
    (hwb : ∀ Y, w Y ≤ Cw)
    (hw : ∀ Y, ∀ b ∈ s, u b Y = F Y → w Y ≤ g b Y)
    (φ : Config d 1 → ℝ) (hφ : IsSmoothTest φ) (hφ0 : ∀ Y, 0 ≤ φ Y) :
    ∫ Y, w Y * φ Y ∂configHaar d 1 ≤
      KF * ∫ Y, φ Y ∂configHaar d 1 - ∫ Y, F Y * covLap φ Y ∂configHaar d 1 := by
  classical
  set δn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδn
  have hδpos : ∀ n, 0 < δn n := fun n => by positivity
  have hδle : ∀ n, δn n ≤ 1 := fun n => by
    rw [hδn]; simp only
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hδlim : Tendsto δn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the active mass
  set A : ℕ → Config d 1 → ℝ := fun n Y =>
    ∑ b ∈ s, if u b Y = F Y then softW s u (δn n) b Y else 0 with hAdef
  have hA0 : ∀ n Y, 0 ≤ A n Y := fun n Y =>
    Finset.sum_nonneg fun b _ => by split_ifs <;> simp [softW_nonneg]
  have hA1 : ∀ n Y, A n Y ≤ 1 := fun n Y => by
    rw [← sum_softW s hs (u := u) (δn n) Y]
    exact Finset.sum_le_sum fun b _ => by split_ifs <;> simp [softW_nonneg]
  have hum : ∀ b ∈ s, Measurable (u b) := fun b hb => measurable_of_isSmoothTest (hu b hb)
  have hsWm : ∀ n, ∀ b ∈ s, Measurable (softW s u (δn n) b) := fun n b hb => by
    unfold softW
    refine ((hum b hb).div_const _).neg.exp.div ?_
    exact Finset.measurable_sum _ fun c hc => ((hum c hc).div_const _).neg.exp
  have hAm : ∀ n, Measurable (A n) := fun n => by
    refine Finset.measurable_sum _ fun b hb => ?_
    exact Measurable.ite (measurableSet_eq_fun (hum b hb) hFm) (hsWm n b hb) measurable_const
  -- the pointwise inequality at each scale
  have hpt : ∀ n Y, covLap (softMin s u (δn n)) Y ≤ KF - A n Y * w Y := fun n Y => by
    refine (covLap_softMin_le s hs hu (hδpos n) Y).trans ?_
    have h1 : ∑ b ∈ s, softW s u (δn n) b Y * covLap (u b) Y ≤
        ∑ b ∈ s, softW s u (δn n) b Y * (KF - g b Y) :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hL b hb Y) (softW_nonneg s _ b Y)
    have h2 : ∑ b ∈ s, softW s u (δn n) b Y * (KF - g b Y) =
        KF - ∑ b ∈ s, softW s u (δn n) b Y * g b Y := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softW s hs, one_mul]
    have h3 : A n Y * w Y ≤ ∑ b ∈ s, softW s u (δn n) b Y * g b Y := by
      rw [hAdef]; simp only
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b hb => ?_
      split_ifs with hbF
      · exact mul_le_mul_of_nonneg_left (hw Y b hb hbF) (softW_nonneg s _ b Y)
      · rw [zero_mul]; exact mul_nonneg (softW_nonneg s _ b Y) (hg0 b hb Y)
    linarith
  -- integrated form at each scale
  obtain ⟨Cφ, hCφ⟩ := exists_bound_of_isSmoothTest hφ
  have hφm := measurable_of_isSmoothTest hφ
  have hφi : Integrable φ (configHaar d 1) := (liftCont_of_isSmoothTest hφ).integrable
  have hsm : ∀ n, IsSmoothTest (softMin s u (δn n)) := fun n => isSmoothTest_softMin s hs hu _
  have hstep : ∀ n, ∫ Y, A n Y * w Y * φ Y ∂configHaar d 1 ≤
      KF * ∫ Y, φ Y ∂configHaar d 1 -
        ∫ Y, softMin s u (δn n) Y * covLap φ Y ∂configHaar d 1 := by
    intro n
    rw [integral_mul_covLap_swap (hsm n) hφ, ← integral_const_mul,
      ← integral_sub (hφi.const_mul KF)
        ((liftCont_of_isSmoothTest hφ).mul (liftCont_covLap (hsm n))).integrable]
    have hi1 : Integrable (fun Y => A n Y * w Y * φ Y) (configHaar d 1) := by
      refine integrable_of_bound (((hAm n).mul hwm).mul hφm) (C := 1 * Cw * Cφ) fun Y => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hA0 n Y), abs_of_nonneg (hw0 Y)]
      have hCw : 0 ≤ Cw := (hw0 Y).trans (hwb Y)
      exact mul_le_mul (mul_le_mul (hA1 n Y) (hwb Y) (hw0 Y) zero_le_one) (hCφ Y) (abs_nonneg _)
        (mul_nonneg zero_le_one hCw)
    refine integral_mono hi1 ((hφi.const_mul KF).sub
      ((liftCont_of_isSmoothTest hφ).mul (liftCont_covLap (hsm n))).integrable) fun Y => ?_
    have := mul_le_mul_of_nonneg_left (hpt n Y) (hφ0 Y)
    simp only
    nlinarith [this]
  -- limits
  have hlimA : ∀ Y, Tendsto (fun n => A n Y) atTop (𝓝 1) := by
    intro Y
    have hcomp : ∀ n, A n Y = 1 - ∑ b ∈ s, if u b Y = F Y then 0 else softW s u (δn n) b Y := by
      intro n
      rw [hAdef]; simp only
      rw [← sum_softW s hs (u := u) (δn n) Y, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    simp_rw [hcomp]
    have hT : ∀ b ∈ s, Tendsto (fun n => if u b Y = F Y then (0 : ℝ) else softW s u (δn n) b Y)
        atTop (𝓝 0) := by
      intro b hb
      split_ifs with hbF
      · exact tendsto_const_nhds
      · have hgap : 0 < u b Y - s.inf' hs (fun c => u c Y) := by
          rw [← hF Y]
          have := (hF Y).symm ▸ Finset.inf'_le (fun c => u c Y) hb
          exact sub_pos.2 (lt_of_le_of_ne this (Ne.symm hbF))
        have hexp : Tendsto (fun n => Real.exp (-((u b Y - s.inf' hs (fun c => u c Y)) / δn n)))
            atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          refine tendsto_neg_atTop_atBot.comp ?_
          have : (fun n => (u b Y - s.inf' hs (fun c => u c Y)) / δn n) =
              fun n : ℕ => (u b Y - s.inf' hs (fun c => u c Y)) * ((n : ℝ) + 1) := by
            funext n; rw [hδn]; simp only; field_simp
          rw [this]
          refine Tendsto.const_mul_atTop hgap ?_
          exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        refine squeeze_zero (fun n => softW_nonneg s _ b Y)
          (fun n => softW_le s hs _ (hδpos n) b Y) hexp
    have h2 := tendsto_finsetSum s hT
    simp only [Finset.sum_const_zero] at h2
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    simp only [sub_zero] at h3
    exact h3
  obtain ⟨Cs, hCs⟩ : ∃ C, ∀ b ∈ s, ∀ Y, |u b Y| ≤ C := by
    choose! C hC using fun b (hb : b ∈ s) => exists_bound_of_isSmoothTest (hu b hb)
    refine ⟨∑ b ∈ s, |C b|, fun b hb Y => (hC b hb Y).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun b => |C b|) (fun _ _ => abs_nonneg _) hb
  have hFb : ∀ Y, |F Y| ≤ Cs := fun Y => by
    obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_inf' hs (fun c => u c Y)
    rw [hF Y, hbe]; exact hCs b hb Y
  obtain ⟨CL, hCL⟩ : ∃ C, ∀ Y, |covLap φ Y| ≤ C := by
    obtain ⟨h, hhc, hh⟩ := liftCont_covLap hφ
    obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hhc
    exact ⟨C, fun Y => by rw [hh Y, ← Real.norm_eq_abs]; exact hC Y⟩
  have hLm : Measurable (covLap φ) := by
    obtain ⟨h, hhc, hh⟩ := liftCont_covLap hφ
    have : covLap φ = h ∘ coverRep := funext hh
    rw [this]
    exact hhc.measurable.comp Calculus.measurable_coverRep
  have hlim1 : Tendsto (fun n => ∫ Y, A n Y * w Y * φ Y ∂configHaar d 1) atTop
      (𝓝 (∫ Y, w Y * φ Y ∂configHaar d 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Cw * Cφ)
      (fun n => (((hAm n).mul hwm).mul hφm).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun Y => ?_) (Eventually.of_forall fun Y => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hA0 n Y), abs_of_nonneg (hw0 Y)]
      have hCw : 0 ≤ Cw := (hw0 Y).trans (hwb Y)
      calc A n Y * w Y * |φ Y| ≤ 1 * Cw * Cφ :=
            mul_le_mul (mul_le_mul (hA1 n Y) (hwb Y) (hw0 Y) zero_le_one) (hCφ Y) (abs_nonneg _)
              (mul_nonneg zero_le_one hCw)
        _ = Cw * Cφ := by ring
    · have := ((hlimA Y).mul_const (w Y)).mul_const (φ Y)
      simpa using this
  have hlim2 : Tendsto (fun n => ∫ Y, softMin s u (δn n) Y * covLap φ Y ∂configHaar d 1) atTop
      (𝓝 (∫ Y, F Y * covLap φ Y ∂configHaar d 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (Cs + |Real.log s.card|) * CL)
      (fun n => ((measurable_of_isSmoothTest (hsm n)).mul hLm).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun Y => ?_)
      (Eventually.of_forall fun Y => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := softMin_le s hs (u := u) (δn n) (hδpos n) Y
      have h2 := le_softMin s hs (u := u) (δn n) (hδpos n) Y
      rw [← hF Y] at h1 h2
      have h3 : |δn n * Real.log s.card| ≤ |Real.log s.card| := by
        rw [abs_mul, abs_of_pos (hδpos n)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hδle n)
      have h4 : |softMin s u (δn n) Y| ≤ Cs + |Real.log s.card| := by
        have := hFb Y
        rw [abs_le] at this h3 ⊢
        constructor <;> linarith [h3.1, h3.2]
      exact mul_le_mul h4 (hCL Y) (abs_nonneg _)
        (add_nonneg ((abs_nonneg _).trans (hFb Y)) (abs_nonneg _))
    · refine Tendsto.mul_const _ ?_
      have hlow : Tendsto (fun n => F Y - δn n * Real.log s.card) atTop (𝓝 (F Y)) := by
        have := (hδlim.mul_const (Real.log s.card)).const_sub (F Y)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n => ?_) (fun n => ?_)
      · have := le_softMin s hs (u := u) (δn n) (hδpos n) Y
        rwa [← hF Y] at this
      · have := softMin_le s hs (u := u) (δn n) (hδpos n) Y
        rwa [← hF Y] at this
  exact le_of_tendsto_of_tendsto' hlim1 ((tendsto_const_nhds).sub hlim2) hstep

end SoftMin

end

end UniformLSI.Lib.SelSeeds

end
