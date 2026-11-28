import RieszPoincare.Providers.WholeFTR.Steps
import RieszPoincare.Providers.WholeMain.ConfinementTail

set_option autoImplicit false

/-!
# `eq:wellbounds#reference-density-bounds` for the centred well family (L2265–L2269)

For `V` smooth in the class with `V(0) = 0`, `eq:wellbounds` (`EuclidMacro.WellBounds`) gives
`λ|y|²/2 − K|y| ≤ V(y) ≤ G|y| + Λ|y|²/2` (`K = C₀+Λ`, `G = (2Λ A₁)^{1/2}`) and `|∇V| ≤ L⟨x⟩`, all
constants depending only on `λ, Λ, C₀`.  The radial integration of `sec:confstart` then gives
`Z_lo ≤ Z_V ≤ Z_hi`, the common density bound, Gaussian tails (hence `N q(Ω_N^c) → 0` uniformly,
`R_N ≥ log²(N+2)`), `|∇ log q| = |∇V| ≤ L(1+|x|)`, and `q((-1,1)^d) ≥ q(B₁) ≥ Z_lo/Z_hi`.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.EuclidMacro (refDensity zLow zLow_pos zLow_le qMax refDensity_le
  integral_refDensity exp_neg_le_gauss integrable_exp_neg integrable_exp_neg_mul_sq_norm
  ray_lower_bound le_quadratic wellA1 norm_gradient_le wellGradConst)

variable {d : ℕ}

theorem norm_gradient_eq_norm_fderiv' (f : OneParticle d → ℝ) (x : OneParticle d) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

theorem measurableSet_openCube (R : ℝ) : MeasurableSet (openCube d R) := by
  have : openCube d R = ⋂ k, (fun x : OneParticle d => x k) ⁻¹' Set.Ioo (-R) R := by
    ext x; simp [openCube, abs_lt]
  rw [this]
  exact MeasurableSet.iInter fun k =>
    ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable) measurableSet_Ioo

theorem ball_subset_openCube (R : ℝ) : ball (0 : OneParticle d) R ⊆ openCube d R := by
  intro x hx k
  have h1 : |x k| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x k
    rwa [Real.norm_eq_abs] at this
  have : ‖x‖ < R := by simpa using hx
  linarith

theorem le_norm_of_notMem_openCube {R : ℝ} {x : OneParticle d} (hx : x ∉ openCube d R) :
    R ≤ ‖x‖ := by
  simp only [openCube, Set.mem_ofPred_eq, not_forall, not_lt] at hx
  obtain ⟨k, hk⟩ := hx
  have h1 : |x k| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x k
    rwa [Real.norm_eq_abs] at this
  linarith

theorem referenceLaw_real_eq {V : OneParticle d → ℝ}
    (hint : Integrable fun x => Real.exp (-V x)) {S : Set (OneParticle d)}
    (hS : MeasurableSet S) :
    (ReferenceLaw V (fun _ => 1)).real S = ∫ x in S, refDensity V x := by
  have hq : Integrable (refDensity V) := hint.const_mul _
  have hq0 : ∀ x, 0 ≤ refDensity V x := fun x =>
    mul_nonneg (inv_nonneg.2 (integral_nonneg fun y => (Real.exp_pos _).le)) (Real.exp_pos _).le
  have e : (fun x => ENNReal.ofReal ((ReferencePartition V (fun _ => 1))⁻¹ *
      ((fun _ => (1 : ℝ)) x * Real.exp (-V x)))) = fun x => ENNReal.ofReal (refDensity V x) := by
    funext x; simp [ReferencePartition, refDensity]
  rw [measureReal_def, ReferenceLaw, withDensity_apply _ hS, e,
    ← ofReal_integral_eq_lintegral_ofReal hq.restrict (ae_of_all _ hq0),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ => hq0 x)]

/-- The common constants of `eq:wellbounds` for the centred class. -/
structure WellConsts (lam Lam C₀ : ℝ) where
  hlam : 0 < lam
  hLam : 0 < Lam
  hC₀ : 0 ≤ C₀

section Bounds

variable {lam Lam C₀ : ℝ} {V : OneParticle d → ℝ}

/-- `λ|y|²/2 − K|y| ≤ V(y)` with `K = C₀ + Λ`. -/
theorem class_lower (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) (y : OneParticle d) :
    lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ ≤ V y := by
  have := ray_lower_bound hV.1 hlam.le hLam.le hC₀ hV.2.1 hV.2.2 y
  rw [h0] at this; linarith

/-- `V(y) ≤ G|y| + Λ|y|²/2`. -/
theorem class_upper (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) (y : OneParticle d) :
    V y ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖y‖ + Lam / 2 * ‖y‖ ^ 2 :=
  le_quadratic hV.1 hlam hLam hC₀ hV.2.1 hV.2.2 h0 y

/-- `Z_hi = e^{K²/λ} ∫ e^{−λ|y|²/4}`. -/
noncomputable def zHigh (d : ℕ) (lam Lam C₀ : ℝ) : ℝ :=
  Real.exp ((C₀ + Lam) ^ 2 / lam) * ∫ y : OneParticle d, Real.exp (-(lam / 4) * ‖y‖ ^ 2)

theorem partition_le_zHigh (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) :
    ∫ y, Real.exp (-V y) ≤ zHigh d lam Lam C₀ := by
  have hlow := class_lower hlam hLam hC₀ hV h0
  unfold zHigh
  rw [← integral_const_mul]
  refine integral_mono (integrable_exp_neg hV.1.continuous hlam hlow)
    ((integrable_exp_neg_mul_sq_norm (by positivity)).const_mul _) fun y => ?_
  exact exp_neg_le_gauss hlam hlow y

theorem zLow_le_partition (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) :
    zLow d Lam (Real.sqrt (2 * Lam * wellA1 lam Lam C₀)) ≤ ∫ y, Real.exp (-V y) :=
  zLow_le hV.1.continuous hlam hLam.le (Real.sqrt_nonneg _) (class_lower hlam hLam hC₀ hV h0)
    (class_upper hlam hLam hC₀ hV h0)

end Bounds

/-- `x − a x⁴ → −∞`. -/
theorem tendsto_sub_quartic {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t - a * t ^ 4) atTop atBot := by
  refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
  have h3 : Tendsto (fun t : ℝ => a * t ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
  filter_upwards [h3.eventually_ge_atTop 2, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  have : t - a * t ^ 4 = t * (1 - a * t ^ 3) := by ring
  rw [this]
  nlinarith

/-- `N e^{−c R_N²} → 0` for `R_N = 1 + ⌈log²(N+2)⌉`. -/
theorem tendsto_mul_exp_neg_bulkRadius {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-c * (bulkRadius N : ℝ) ^ 2)) atTop (𝓝 0) := by
  set L : ℕ → ℝ := fun N => Real.log ((N : ℝ) + 2)
  have hLtop : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hup : Tendsto (fun N => Real.exp (L N - c * L N ^ 4)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_sub_quartic hc).comp hLtop)
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) hup
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hL0 : 0 ≤ L N := Real.log_nonneg (by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith)
  have hR : L N ^ 2 ≤ (bulkRadius N : ℝ) := by
    unfold bulkRadius
    push_cast
    have := Nat.le_ceil (Real.log ((N : ℝ) + 2) ^ 2)
    simp only [L]
    linarith
  have hR4 : L N ^ 4 ≤ (bulkRadius N : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hR 2
    rw [← pow_mul] at this
    exact this
  have hNle : (N : ℝ) ≤ Real.exp (L N) := by
    rw [Real.exp_log hN2]; linarith
  calc (N : ℝ) * Real.exp (-c * (bulkRadius N : ℝ) ^ 2)
      ≤ Real.exp (L N) * Real.exp (-c * L N ^ 4) := by
        refine mul_le_mul hNle (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        nlinarith
    _ = Real.exp (L N - c * L N ^ 4) := by rw [← Real.exp_add]; ring_nf

/-- **`eq:wellbounds#reference-density-bounds`** for the centred family. -/
theorem referenceDensityBounds : ReferenceDensityBoundsStmt := by
  intro d lam Lam C₀ hd hlam hLam hC₀
  have hd1 : 1 ≤ d := by omega
  set K := C₀ + Lam with hK
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀) with hG
  set zl := zLow d Lam G with hzl
  have hzl0 : 0 < zl := zLow_pos hd1 Lam G
  set zh := zHigh d lam Lam C₀ with hzh
  set I8 := ∫ y : OneParticle d, Real.exp (-(lam / 8) * ‖y‖ ^ 2) with hI8
  set c₁ := zl⁻¹ * Real.exp (K ^ 2 / lam) with hc₁
  -- membership data
  have hmem : ∀ q ∈ wellFamily d lam Lam C₀, ∃ V : OneParticle d → ℝ,
      SmoothWellClass d lam Lam C₀ V ∧ V 0 = 0 ∧ q = refDensity V := fun q hq => hq
  have hZ : ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
      zl ≤ ∫ y, Real.exp (-V y) ∧ ∫ y, Real.exp (-V y) ≤ zh := fun V hV h0 =>
    ⟨zLow_le_partition hlam hLam hC₀ hV h0, partition_le_zHigh hlam hLam hC₀ hV h0⟩
  have hint : ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
      Integrable fun x => Real.exp (-V x) := fun V hV h0 =>
    integrable_exp_neg_of_class hlam hLam hC₀ hV h0
  -- Gaussian majorant of `q`
  have hgauss : ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
      ∀ x, refDensity V x ≤ c₁ * Real.exp (-(lam / 4) * ‖x‖ ^ 2) := by
    intro V hV h0 x
    have hlow := class_lower hlam hLam hC₀ hV h0
    have hZV := (hZ V hV h0).1
    unfold refDensity
    calc (∫ y, Real.exp (-V y))⁻¹ * Real.exp (-V x)
        ≤ zl⁻¹ * (Real.exp (K ^ 2 / lam) * Real.exp (-(lam / 4) * ‖x‖ ^ 2)) :=
          mul_le_mul (inv_anti₀ hzl0 hZV) (exp_neg_le_gauss hlam hlow x) (by positivity)
            (by positivity)
      _ = c₁ * Real.exp (-(lam / 4) * ‖x‖ ^ 2) := by rw [hc₁]; ring
  have hzh0 : 0 < zh := mul_pos (Real.exp_pos _)
    (integral_exp_pos (integrable_exp_neg_mul_sq_norm (d := d) (by positivity : 0 < lam / 4)))
  have hZpos : ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
      0 < ∫ y, Real.exp (-V y) := fun V hV h0 => lt_of_lt_of_le hzl0 (hZ V hV h0).1
  have hlogq : ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
      (fun x => Real.log (refDensity V x)) =
        fun x => Real.log (∫ y, Real.exp (-V y))⁻¹ - V x := by
    intro V hV h0
    funext x
    unfold refDensity
    rw [Real.log_mul (inv_ne_zero (hZpos V hV h0).ne') (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine ⟨qMax d lam Lam K G, wellGradConst lam Lam C₀, zl / zh, div_pos hzl0 hzh0,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- positivity, normalization, locally Lipschitz logarithm
    rintro q ⟨V, hV, h0, rfl⟩
    refine ⟨fun x => mul_pos (inv_pos.2 (hZpos V hV h0)) (Real.exp_pos _), ?_, ?_⟩
    · exact integral_refDensity hd1 hV.1.continuous hlam hLam.le (Real.sqrt_nonneg _)
        (class_lower hlam hLam hC₀ hV h0) (class_upper hlam hLam hC₀ hV h0)
    · rw [hlogq V hV h0]
      exact (contDiff_const.sub (hV.1.of_le (by simp))).locallyLipschitz
  · -- common density bound
    rintro q ⟨V, hV, h0, rfl⟩ x
    exact refDensity_le hd1 hV.1.continuous hlam hLam.le (Real.sqrt_nonneg _)
      (class_lower hlam hLam hC₀ hV h0) (class_upper hlam hLam hC₀ hV h0) x
  · -- `N q(Ω_N^c) → 0` uniformly
    intro ε hε
    have hlim := (tendsto_mul_exp_neg_bulkRadius (c := lam / 8) (by positivity)).const_mul
      (c₁ * I8)
    rw [mul_zero] at hlim
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε))
    refine ⟨N₀, fun N hN q hq => ?_⟩
    obtain ⟨V, hV, h0, rfl⟩ := hq
    have hI8i : Integrable fun y : OneParticle d => Real.exp (-(lam / 8) * ‖y‖ ^ 2) :=
      integrable_exp_neg_mul_sq_norm (by positivity)
    set R : ℝ := (bulkRadius N : ℝ)
    have hmeas := (measurableSet_openCube (d := d) R).compl
    have hqi : Integrable (refDensity V) := (hint V hV h0).const_mul _
    have hc0 : 0 ≤ c₁ := mul_nonneg (inv_nonneg.2 hzl0.le) (Real.exp_pos _).le
    have hbound : (refLaw (refDensity V)).real (openCube d R)ᶜ ≤
        c₁ * I8 * Real.exp (-(lam / 8) * R ^ 2) := by
      rw [refLaw_refDensity, referenceLaw_real_eq (hint V hV h0) hmeas]
      calc ∫ x in (openCube d R)ᶜ, refDensity V x
          ≤ ∫ x in (openCube d R)ᶜ, c₁ * Real.exp (-(lam / 8) * R ^ 2) *
              Real.exp (-(lam / 8) * ‖x‖ ^ 2) := by
            refine setIntegral_mono_on hqi.integrableOn (hI8i.const_mul _).integrableOn hmeas
              fun x hx => ?_
            have hR := le_norm_of_notMem_openCube hx
            have hR0 : (0 : ℝ) ≤ R := by positivity
            refine (hgauss V hV h0 x).trans ?_
            have hexp : Real.exp (-(lam / 4) * ‖x‖ ^ 2) ≤
                Real.exp (-(lam / 8) * R ^ 2) * Real.exp (-(lam / 8) * ‖x‖ ^ 2) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.2
              have : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR0 hR 2
              nlinarith
            calc c₁ * Real.exp (-(lam / 4) * ‖x‖ ^ 2)
                ≤ c₁ * (Real.exp (-(lam / 8) * R ^ 2) * Real.exp (-(lam / 8) * ‖x‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hexp hc0
              _ = _ := by ring
        _ ≤ ∫ x, c₁ * Real.exp (-(lam / 8) * R ^ 2) * Real.exp (-(lam / 8) * ‖x‖ ^ 2) :=
            setIntegral_le_integral (hI8i.const_mul _)
              (ae_of_all _ fun x => mul_nonneg (mul_nonneg hc0 (Real.exp_pos _).le)
                (Real.exp_pos _).le)
        _ = c₁ * I8 * Real.exp (-(lam / 8) * R ^ 2) := by
            rw [integral_const_mul, hI8]; ring
    have hN := hN₀ N hN
    have hNn : (0 : ℝ) ≤ N := N.cast_nonneg
    calc (N : ℝ) * (refLaw (refDensity V)).real (openCube d R)ᶜ
        ≤ N * (c₁ * I8 * Real.exp (-(lam / 8) * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hbound hNn
      _ = c₁ * I8 * (N * Real.exp (-(lam / 8) * R ^ 2)) := by ring
      _ ≤ ε := hN
  · -- `|∇ log q| ≤ L (1 + |x|)`
    rintro q ⟨V, hV, h0, rfl⟩
    refine ae_of_all _ fun x => ?_
    rw [hlogq V hV h0, norm_gradient_eq_norm_fderiv', fderiv_const_sub, norm_neg,
      ← norm_gradient_eq_norm_fderiv']
    have hL := norm_gradient_le hV.1 hlam hLam hC₀ hV.2.1 hV.2.2 h0 x
    have hbr : RieszPoincare.WholeTail.bracket x ≤ 1 + ‖x‖ := by
      unfold RieszPoincare.WholeTail.bracket
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg x]
    exact hL.trans (mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _))
  · -- common mass of `(-1,1)^d`
    rintro q ⟨V, hV, h0, rfl⟩
    have hZV := hZ V hV h0
    have hqi : Integrable (refDensity V) := (hint V hV h0).const_mul _
    have hball : zl ≤ ∫ y in ball (0 : OneParticle d) 1, Real.exp (-V y) := by
      have hup := class_upper hlam hLam hC₀ hV h0
      calc zl = ∫ _ in ball (0 : OneParticle d) 1, Real.exp (-(G + Lam / 2)) := by
            rw [setIntegral_const, smul_eq_mul, hzl, zLow, mul_comm, measureReal_def]
        _ ≤ ∫ y in ball (0 : OneParticle d) 1, Real.exp (-V y) := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              (hint V hV h0).integrableOn measurableSet_ball fun y hy => ?_
            rw [Real.exp_le_exp, neg_le_neg_iff]
            have hy1 : ‖y‖ < 1 := by simpa using hy
            have h1 : G * ‖y‖ ≤ G := by
              have := Real.sqrt_nonneg (2 * Lam * wellA1 lam Lam C₀)
              nlinarith [norm_nonneg y]
            have h2 : Lam / 2 * ‖y‖ ^ 2 ≤ Lam / 2 := by
              have : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
              nlinarith
            linarith [hup y]
    rw [refLaw_refDensity]
    calc zl / zh ≤ (∫ y, Real.exp (-V y))⁻¹ * ∫ y in ball (0 : OneParticle d) 1,
          Real.exp (-V y) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul (inv_anti₀ (hZpos V hV h0) hZV.2) hball hzl0.le
            (inv_nonneg.2 (hZpos V hV h0).le)
      _ = (ReferenceLaw V (fun _ => 1)).real (ball 0 1) := by
          rw [referenceLaw_real_eq (hint V hV h0) measurableSet_ball, ← integral_const_mul]
          rfl
      _ ≤ (ReferenceLaw V (fun _ => 1)).real (openCube d 1) := by
          have : IsProbabilityMeasure (ReferenceLaw V (fun _ => 1)) :=
            (Norm.gibbsLaw_isProbability (N := 2) (by omega) one_pos le_rfl V
              (hint V hV h0)).2.2.2.1
          exact measureReal_mono (ball_subset_openCube 1)

end RieszPoincare.Providers.WholeFTR
