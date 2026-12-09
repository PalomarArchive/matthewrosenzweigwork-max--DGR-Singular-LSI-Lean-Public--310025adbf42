module

public import Mathlib
public import UniformLSI.Lib.Replace.Defs
public import UniformLSI.Lib.SelSeeds.HeatSmooth
public import UniformLSI.Lib.GlobalPI.Smooth
public import UniformLSI.Lib.CondPI.Main
public import UniformLSI.Lib.Seeds.ShortLap
public import UniformLSI.Lib.Seeds.Heat
public import UniformLSI.Lib.PosSplit.Main

/-!
# Basic facts for the replacement form

A.e. changes of the references, and the one-site Poincaré inequality for the positive Coulomb
core in the resampling-operator form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds UniformLSI.Lib.GlobalPI

noncomputable section

variable {d N : ℕ}

theorem condRef_congr_ae {q q' : Torus d → ℝ} (U : Torus d → ℝ) (h : q =ᵐ[torusHaar d] q') :
    condRef q U = condRef q' U := by
  have hX : ∀ᵐ X ∂configHaar d 1, q (X 0) = q' (X 0) :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 1 => torusHaar d) (i := 0)).eventually h
  have hZ : condZ q U = condZ q' U := by
    unfold condZ
    refine integral_congr_ae ?_
    filter_upwards [hX] with X hX
    rw [hX]
  unfold condRef
  rw [hZ]
  refine withDensity_congr_ae ?_
  filter_upwards [hX] with X hX
  rw [hX]

theorem siteCond_congr_ae (G : Torus d → ℝ) (β : ℝ) {q q' : Fin N → Torus d → ℝ}
    (h : ∀ i, q i =ᵐ[torusHaar d] q' i) (X : Config d N) (i : Fin N) :
    siteCond G β q X i = siteCond G β q' X i :=
  condRef_congr_ae _ (h i)

theorem jumpForm_congr_ae (G : Torus d → ℝ) (β : ℝ) {q q' : Fin N → Torus d → ℝ}
    (h : ∀ i, q i =ᵐ[torusHaar d] q' i) (b : Fin N → Config d N → ℝ) (f : Config d N → ℝ) :
    jumpForm G β q b f = jumpForm G β q' b f := by
  unfold jumpForm
  rw [repLaw_congr_ae G β h]
  simp_rw [siteCond_congr_ae G β h]

/-- Regularity facts of the positive Coulomb core at `s = d - 2`. -/
theorem short_facts (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (ε : ℝ≥0) :
    Measurable (shortKernel d ((d : ℝ) - 2) a p R ε) ∧
      (∀ x, 0 ≤ shortKernel d ((d : ℝ) - 2) a p R ε x) ∧
      (∀ x, shortKernel d ((d : ℝ) - 2) a p R ε (-x) = shortKernel d ((d : ℝ) - 2) a p R ε x) ∧
      Integrable (shortKernel d ((d : ℝ) - 2) a p R ε) (torusHaar d) ∧
      ∫ x, shortKernel d ((d : ℝ) - 2) a p R ε x ∂torusHaar d = shortMass d ((d : ℝ) - 2) a p R := by
  have hd2 : 2 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  exact shortKernel_regular d ((d : ℝ) - 2) a hd2 hs0 hsd ha p hpR hR ε

theorem isSmoothTest_short (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < ε) :
    IsSmoothTest (fun Y : Config d 1 => shortKernel d ((d : ℝ) - 2) a p R ε (Y 0)) := by
  have hd1 : 1 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  exact SelSeeds.isSmoothTest_shortKernel hd1 hsd hpR hR (by exact_mod_cast hε)

/-- The standing hypotheses for the positive Coulomb core with pointwise bounded references. -/
theorem std_short (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (ε : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} {qlo qH : ℝ}
    (hqlo : 0 < qlo) (hqm : ∀ i, Measurable (q i)) (hqb : ∀ i z, qlo ≤ q i z ∧ q i z ≤ qH)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    Std (shortKernel d ((d : ℝ) - 2) a p R ε) β q qH := by
  obtain ⟨h1, h2, h3, h4, -⟩ := short_facts d hd ha hp hR ε
  exact Std.of h1 h2 h3 h4 hβ hqm (fun i z => ⟨hqlo.le.trans (hqb i z).1, (hqb i z).2⟩) hq1

/-- **One-site Poincaré inequality** for the positive Coulomb core, uniformly in `N, β ≤ B`,
`ε > 0` and references in `[qlo, qH]`. -/
theorem core_site_pi (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (B qlo qH : ℝ) (hqlo : 0 < qlo) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) → (∀ i z, qlo ≤ q i z ∧ q i z ≤ qH) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f) (X : Config d N) (i : Fin N),
        siteVar (shortKernel d ((d : ℝ) - 2) a p R ε) β q f X i ≤
          Cc * siteOp (shortKernel d ((d : ℝ) - 2) a p R ε) β q i
            (fun Z => blk (labeledGradient f hf Z) i) X := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  have hreg := short_facts d hd ha hp hR
  obtain ⟨K₀, hK₀⟩ := short_lapBound hd2 a ha p hp hR
  have hΔG : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, shortKernel d ((d : ℝ) - 2) a p R 0 (X 0) * covLap φ X ∂configHaar d 1 ≤
        K₀ * ∫ X, φ X ∂configHaar d 1 := by
    intro φ hφ hφ0
    have h1 := hK₀ 0 φ hφ hφ0
    have h2 := mul_nonneg ha.le
      (heatSmooth_nonneg (G := fun w : Torus d => φ (fun _ => w)) (fun w => hφ0 _) 0 0)
    linarith
  obtain ⟨Cc, hCc0, hCc⟩ := torus_conditional_pi d (shortKernel d ((d : ℝ) - 2) a p R 0)
    (hreg 0).1 (hreg 0).2.1 (hreg 0).2.2.2.1 K₀ hΔG B qlo qH hqlo
  refine ⟨Cc, hCc0, ?_⟩
  intro N β hβ0 hβB ε hε q hqm hqb hq1 f hf X i
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hs := std_short d hd ha hp hR ε hβ0 hqlo hqm hqb hq1
  have hGeq : shortKernel d ((d : ℝ) - 2) a p R ε =
      heatSmooth (shortKernel d ((d : ℝ) - 2) a p R 0) ε :=
    funext fun x => shortKernel_eq_heatSmooth hd1 hsd hpR hR hε' x
  have hsH : Std (heatSmooth (shortKernel d ((d : ℝ) - 2) a p R 0) ε) β q qH := by
    rw [← hGeq]; exact hs
  have h := siteVar_le_siteOp hCc hβ0 hβB ε hsH hqb hf X i
  rwa [← hGeq] at h

end

end UniformLSI.Lib.Replace

end
