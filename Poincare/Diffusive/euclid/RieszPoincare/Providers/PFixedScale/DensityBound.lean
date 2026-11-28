import RieszPoincare.Providers.PFixedScale.Interfaces
import RieszPoincare.Providers.EuclidMacro.Reduction
import RieszPoincare.Providers.EuclidMacro.UpperBound

set_option autoImplicit false

/-!
# Lane (d): `cor:Rperturb#uniform-density-bound` (L3558–L3601)

`pUniformDensityBound : PUniformDensityBoundStmt`.

Route (source L3567–L3601): the limit well `V₀` satisfies the closed bounds
`λ|y|²/2 − (C₀+Λ)|y| ≤ V₀(y) ≤ G|y| + Λ|y|²/2` (`EuclidMacro.limitWell_bounds`); with
`|Ψ(y)| ≤ L|y|` the well `V₀ − Ψ` (so `q_Ψ = refDensity (V₀ − Ψ)`) satisfies the same bounds with
`C₀+Λ+L`, `G+L`.  The audited `EuclidMacro.QBounds` lemmas then give `Z_Ψ ≥ zLow`,
`q_Ψ ≤ qMax` (the source's `C₂`), `g*q_Ψ ≤ convBound` (`C₃`), and
`EuclidMacro.fixedPoint_le_exp_mul` (Jensen in tangent-line form + Tonelli, the source's
L3590–L3599) gives `ρ ≤ e^{B·convBound} q_Ψ ≤ e^{B·convBound} qMax`.  The constants depend only
on `d,s,b,B,λ,Λ,C₀,L`.  This mirrors the closing part of `EuclidMacro.macroEu_of_core`
(`Reduction.lean`) with `V` replaced by `V₀ − Ψ` and the constants enlarged by `L`; no code is
copied verbatim.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFixedScale

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.Rperturb RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- `|Ψ(y)| ≤ L|y|` for an `L`-Lipschitz `Ψ` with `Ψ(0) = 0`. -/
lemma abs_le_of_lipschitz_zero {L : ℝ} (hL : 0 ≤ L) {Ψ : OneParticle d → ℝ}
    (hΨ : LipschitzWith (Real.toNNReal L) Ψ) (hΨ0 : Ψ 0 = 0) (y : OneParticle d) :
    |Ψ y| ≤ L * ‖y‖ := by
  have h := hΨ.dist_le_mul y 0
  rw [Real.dist_eq, hΨ0, sub_zero, dist_zero_right, Real.coe_toNNReal _ hL] at h
  exact h

/-- **`cor:Rperturb#uniform-density-bound`** (L3558–L3601). -/
theorem pUniformDensityBound : PUniformDensityBoundStmt := by
  intro d s b B lam Lam C₀ L α hP
  obtain ⟨⟨hd, hs, hsd, hb, hlam, hLam, hC₀⟩, hL, -, -, -⟩ := hP
  set Kc := C₀ + Lam + L with hKc
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀) + L with hGdef
  set S := convBound d s b lam Lam Kc G
  set qm := qMax d lam Lam Kc G
  refine ⟨Real.exp (B * S) * qm, ?_⟩
  intro β hβ0 hβB V₀s V₀ hW hVlim Ψ hΨ hΨ0 ρ hsol x
  obtain ⟨hV₀c, -, hlow₀, hup₀⟩ := limitWell_bounds hlam hLam hC₀ (fun k => (hW k).1.1)
    (fun k => (hW k).1.2.1) (fun k => (hW k).1.2.2) (fun k => (hW k).2) hVlim
  set V := pertWell V₀ Ψ with hVdef
  have hVc : Continuous V := hV₀c.sub hΨ.continuous
  have hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - Kc * ‖y‖ ≤ V y := by
    intro y
    have h1 := hlow₀ y
    have h2 := (abs_le.1 (abs_le_of_lipschitz_zero hL hΨ hΨ0 y)).2
    have e : Kc * ‖y‖ = (C₀ + Lam) * ‖y‖ + L * ‖y‖ := by rw [hKc]; ring
    simp only [hVdef, pertWell]
    linarith
  have hup : ∀ y, V y ≤ G * ‖y‖ + Lam / 2 * ‖y‖ ^ 2 := by
    intro y
    have h1 := hup₀ y
    have h2 := (abs_le.1 (abs_le_of_lipschitz_zero hL hΨ hΨ0 y)).1
    have e : G * ‖y‖ = Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖y‖ + L * ‖y‖ := by
      rw [hGdef]; ring
    simp only [hVdef, pertWell]
    linarith
  have hd1 : 1 ≤ d := by omega
  have hG : 0 ≤ G := add_nonneg (Real.sqrt_nonneg _) hL
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqm := measurable_refDensity hVc
  have hq0 := refDensity_nonneg V
  have hqi := integrable_refDensity hVc hlam hlow
  have hq1 := integral_refDensity hd1 hVc hlam hLam.le hG hlow hup
  have hcq := fun x => rieszConv_refDensity_le hd1 hs0 hsd hb.le hVc hlam hLam.le hG hlow hup x
  obtain ⟨hρm, hρ0, hρi, hρ1, hiρ, hfix⟩ := hsol
  have hρb : ρ x ≤ Real.exp (B * S) * refDensity V x :=
    fixedPoint_le_exp_mul hb.le hβ0 hβB hqm hq0 hqi hq1 hρm hρ0 hρi hρ1 hiρ
      (fun x => (hcq x).1) (fun x => (hcq x).2) hfix x
  exact hρb.trans (mul_le_mul_of_nonneg_left
    (refDensity_le hd1 hVc hlam hLam.le hG hlow hup x) (Real.exp_pos _).le)

end RieszPoincare.Providers.PFixedScale
