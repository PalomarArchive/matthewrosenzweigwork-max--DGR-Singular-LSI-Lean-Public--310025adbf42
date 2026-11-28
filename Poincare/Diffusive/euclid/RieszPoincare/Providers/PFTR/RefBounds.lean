import RieszPoincare.Providers.PFTR.Steps
import RieszPoincare.Providers.WholeFTR.RefBounds

set_option autoImplicit false

/-!
# `eq:wellbounds#reference-density-bounds` for the quadratic-bounds family (L2265–L2269)

The WholeFTR proof uses the well class only through `class_lower`/`class_upper`
(`ray_lower_bound`/`le_quadratic`) and `norm_gradient_le`; these are now fields of
`QuadBoundsWell` (same constant expressions), so the proof transfers verbatim otherwise.


same root. Blocks and their ONLY substitutions:

* `WholeFTR/RefBounds.lean` L97–L112 (file sha256 `3b55097d79fb9555a641c70ad99bae77c8f691a69005804116f9911556bdeb5a`):
  * `theorem partition_le_zHigh (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)⏎ (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) :` ↦ `theorem qb_partition_le_zHigh (hlam : 0 < lam)⏎ (hV : QuadBoundsWell d lam Lam C₀ V) :`
  * `have hlow := class_lower hlam hLam hC₀ hV h0` ↦ `have hlow := hV.2.2.1`
  * `theorem zLow_le_partition (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)⏎ (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) :` ↦ `theorem qb_zLow_le_partition (hlam : 0 < lam) (hLam : 0 < Lam)⏎ (hV : QuadBoundsWell d lam Lam C₀ V) :`
  * `(class_lower hlam hLam hC₀ hV h0)⏎ (class_upper hlam hLam hC₀ hV h0)` ↦ `hV.2.2.1⏎ hV.2.2.2.1`
* `WholeFTR/RefBounds.lean` L155–L305 (file sha256 `3b55097d79fb9555a641c70ad99bae77c8f691a69005804116f9911556bdeb5a`):
  * `theorem referenceDensityBounds : ReferenceDensityBoundsStmt` ↦ `theorem qbReferenceDensityBounds : QBReferenceDensityBoundsStmt`
  * `wellFamily d lam Lam C₀` ↦ `qbFamily d lam Lam C₀`
  * `SmoothWellClass d lam Lam C₀ V ∧ V 0 = 0 ∧ q = refDensity V` ↦ `QuadBoundsWell d lam Lam C₀ V ∧ q = refDensity V`
  * `SmoothWellClass d lam Lam C₀ V → V 0 = 0 →` ↦ `QuadBoundsWell d lam Lam C₀ V →`
  * `zLow_le_partition hlam hLam hC₀ hV h0` ↦ `qb_zLow_le_partition hlam hLam hV`
  * `partition_le_zHigh hlam hLam hC₀ hV h0` ↦ `qb_partition_le_zHigh hlam hV`
  * `integrable_exp_neg_of_class hlam hLam hC₀ hV h0` ↦ `integrable_exp_neg_of_qb hlam hV`
  * `class_lower hlam hLam hC₀ hV h0` ↦ `hV.2.2.1`
  * `class_upper hlam hLam hC₀ hV h0` ↦ `hV.2.2.2.1`
  * `norm_gradient_le hV.1 hlam hLam hC₀ hV.2.1 hV.2.2 h0 x` ↦ `hV.2.2.2.2.2 x`
  * regex `\b(hZ|hint|hgauss|hZpos|hlogq) V hV h0\b` ↦ `\1 V hV`
  * `fun V hV h0 =>` ↦ `fun V hV =>`
  * `intro V hV h0` ↦ `intro V hV`
  * `⟨V, hV, h0, rfl⟩` ↦ `⟨V, hV, rfl⟩`
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.WholeFTR
open RieszPoincare.EuclidMacro (refDensity zLow zLow_pos zLow_le qMax refDensity_le
  integral_refDensity exp_neg_le_gauss integrable_exp_neg integrable_exp_neg_mul_sq_norm
  wellA1 wellGradConst)

variable {d : ℕ}

section Bounds

variable {lam Lam C₀ : ℝ} {V : OneParticle d → ℝ}


theorem qb_partition_le_zHigh (hlam : 0 < lam)
    (hV : QuadBoundsWell d lam Lam C₀ V) :
    ∫ y, Real.exp (-V y) ≤ zHigh d lam Lam C₀ := by
  have hlow := hV.2.2.1
  unfold zHigh
  rw [← integral_const_mul]
  refine integral_mono (integrable_exp_neg hV.1.continuous hlam hlow)
    ((integrable_exp_neg_mul_sq_norm (by positivity)).const_mul _) fun y => ?_
  exact exp_neg_le_gauss hlam hlow y

theorem qb_zLow_le_partition (hlam : 0 < lam) (hLam : 0 < Lam)
    (hV : QuadBoundsWell d lam Lam C₀ V) :
    zLow d Lam (Real.sqrt (2 * Lam * wellA1 lam Lam C₀)) ≤ ∫ y, Real.exp (-V y) :=
  zLow_le hV.1.continuous hlam hLam.le (Real.sqrt_nonneg _) hV.2.2.1
    hV.2.2.2.1

end Bounds


/-- **`eq:wellbounds#reference-density-bounds`** for the centred family. -/
theorem qbReferenceDensityBounds : QBReferenceDensityBoundsStmt := by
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
  have hmem : ∀ q ∈ qbFamily d lam Lam C₀, ∃ V : OneParticle d → ℝ,
      QuadBoundsWell d lam Lam C₀ V ∧ q = refDensity V := fun q hq => hq
  have hZ : ∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →
      zl ≤ ∫ y, Real.exp (-V y) ∧ ∫ y, Real.exp (-V y) ≤ zh := fun V hV =>
    ⟨qb_zLow_le_partition hlam hLam hV, qb_partition_le_zHigh hlam hV⟩
  have hint : ∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →
      Integrable fun x => Real.exp (-V x) := fun V hV =>
    integrable_exp_neg_of_qb hlam hV
  -- Gaussian majorant of `q`
  have hgauss : ∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →
      ∀ x, refDensity V x ≤ c₁ * Real.exp (-(lam / 4) * ‖x‖ ^ 2) := by
    intro V hV x
    have hlow := hV.2.2.1
    have hZV := (hZ V hV).1
    unfold refDensity
    calc (∫ y, Real.exp (-V y))⁻¹ * Real.exp (-V x)
        ≤ zl⁻¹ * (Real.exp (K ^ 2 / lam) * Real.exp (-(lam / 4) * ‖x‖ ^ 2)) :=
          mul_le_mul (inv_anti₀ hzl0 hZV) (exp_neg_le_gauss hlam hlow x) (by positivity)
            (by positivity)
      _ = c₁ * Real.exp (-(lam / 4) * ‖x‖ ^ 2) := by rw [hc₁]; ring
  have hzh0 : 0 < zh := mul_pos (Real.exp_pos _)
    (integral_exp_pos (integrable_exp_neg_mul_sq_norm (d := d) (by positivity : 0 < lam / 4)))
  have hZpos : ∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →
      0 < ∫ y, Real.exp (-V y) := fun V hV => lt_of_lt_of_le hzl0 (hZ V hV).1
  have hlogq : ∀ V : OneParticle d → ℝ, QuadBoundsWell d lam Lam C₀ V →
      (fun x => Real.log (refDensity V x)) =
        fun x => Real.log (∫ y, Real.exp (-V y))⁻¹ - V x := by
    intro V hV
    funext x
    unfold refDensity
    rw [Real.log_mul (inv_ne_zero (hZpos V hV).ne') (Real.exp_pos _).ne', Real.log_exp]
    ring
  refine ⟨qMax d lam Lam K G, wellGradConst lam Lam C₀, zl / zh, div_pos hzl0 hzh0,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- positivity, normalization, locally Lipschitz logarithm
    rintro q ⟨V, hV, rfl⟩
    refine ⟨fun x => mul_pos (inv_pos.2 (hZpos V hV)) (Real.exp_pos _), ?_, ?_⟩
    · exact integral_refDensity hd1 hV.1.continuous hlam hLam.le (Real.sqrt_nonneg _)
        (hV.2.2.1) (hV.2.2.2.1)
    · rw [hlogq V hV]
      exact (contDiff_const.sub (hV.1.of_le (by simp))).locallyLipschitz
  · -- common density bound
    rintro q ⟨V, hV, rfl⟩ x
    exact refDensity_le hd1 hV.1.continuous hlam hLam.le (Real.sqrt_nonneg _)
      (hV.2.2.1) (hV.2.2.2.1) x
  · -- `N q(Ω_N^c) → 0` uniformly
    intro ε hε
    have hlim := (tendsto_mul_exp_neg_bulkRadius (c := lam / 8) (by positivity)).const_mul
      (c₁ * I8)
    rw [mul_zero] at hlim
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε))
    refine ⟨N₀, fun N hN q hq => ?_⟩
    obtain ⟨V, hV, rfl⟩ := hq
    have hI8i : Integrable fun y : OneParticle d => Real.exp (-(lam / 8) * ‖y‖ ^ 2) :=
      integrable_exp_neg_mul_sq_norm (by positivity)
    set R : ℝ := (bulkRadius N : ℝ)
    have hmeas := (measurableSet_openCube (d := d) R).compl
    have hqi : Integrable (refDensity V) := (hint V hV).const_mul _
    have hc0 : 0 ≤ c₁ := mul_nonneg (inv_nonneg.2 hzl0.le) (Real.exp_pos _).le
    have hbound : (refLaw (refDensity V)).real (openCube d R)ᶜ ≤
        c₁ * I8 * Real.exp (-(lam / 8) * R ^ 2) := by
      rw [refLaw_refDensity, referenceLaw_real_eq (hint V hV) hmeas]
      calc ∫ x in (openCube d R)ᶜ, refDensity V x
          ≤ ∫ x in (openCube d R)ᶜ, c₁ * Real.exp (-(lam / 8) * R ^ 2) *
              Real.exp (-(lam / 8) * ‖x‖ ^ 2) := by
            refine setIntegral_mono_on hqi.integrableOn (hI8i.const_mul _).integrableOn hmeas
              fun x hx => ?_
            have hR := le_norm_of_notMem_openCube hx
            have hR0 : (0 : ℝ) ≤ R := by positivity
            refine (hgauss V hV x).trans ?_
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
    rintro q ⟨V, hV, rfl⟩
    refine ae_of_all _ fun x => ?_
    rw [hlogq V hV, norm_gradient_eq_norm_fderiv', fderiv_const_sub, norm_neg,
      ← norm_gradient_eq_norm_fderiv']
    have hL := hV.2.2.2.2.2 x
    have hbr : RieszPoincare.WholeTail.bracket x ≤ 1 + ‖x‖ := by
      unfold RieszPoincare.WholeTail.bracket
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg x]
    exact hL.trans (mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _))
  · -- common mass of `(-1,1)^d`
    rintro q ⟨V, hV, rfl⟩
    have hZV := hZ V hV
    have hqi : Integrable (refDensity V) := (hint V hV).const_mul _
    have hball : zl ≤ ∫ y in ball (0 : OneParticle d) 1, Real.exp (-V y) := by
      have hup := hV.2.2.2.1
      calc zl = ∫ _ in ball (0 : OneParticle d) 1, Real.exp (-(G + Lam / 2)) := by
            rw [setIntegral_const, smul_eq_mul, hzl, zLow, mul_comm, measureReal_def]
        _ ≤ ∫ y in ball (0 : OneParticle d) 1, Real.exp (-V y) := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              (hint V hV).integrableOn measurableSet_ball fun y hy => ?_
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
          exact mul_le_mul (inv_anti₀ (hZpos V hV) hZV.2) hball hzl0.le
            (inv_nonneg.2 (hZpos V hV).le)
      _ = (ReferenceLaw V (fun _ => 1)).real (ball 0 1) := by
          rw [referenceLaw_real_eq (hint V hV) measurableSet_ball, ← integral_const_mul]
          rfl
      _ ≤ (ReferenceLaw V (fun _ => 1)).real (openCube d 1) := by
          have : IsProbabilityMeasure (ReferenceLaw V (fun _ => 1)) :=
            (Norm.gibbsLaw_isProbability (N := 2) (by omega) one_pos le_rfl V
              (hint V hV)).2.2.2.1
          exact measureReal_mono (ball_subset_openCube 1)

end RieszPoincare.Providers.PFTR
