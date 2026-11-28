import RieszPoincare.Providers.EuclidMacro.QBounds
import RieszPoincare.Providers.EuclidMacro.WellBounds

/-!
# Reduction of `pr:macroeu` to its analytic core

`macroEu_of_core : MacroEuCore → MacroEuStmt`.

`MacroEuCore` (NOT proved; an explicit premise, never presented as the source node) has the
same binders and premises as `MacroEuStmt`, and concludes only: there is a probability
density `ρ` with `g*ρ` a genuine integral, solving the fixed-point equation, such that
`μ_N → ρ dx` in probability under `ν_N`.  This is the content of the graph nodes
`eq:eumoment`, `eq:eumult`, `pr:macroeu#fourier-regularity`, `#limit-density-regularity`,
`#finite-n-first-order-identity`, `#marked-limit`, `#cylinder-localization`, `eq:eufirst`,
`#beta-zero-density`, `#gradient-mark-identification`, `#desymmetrized-equation`,
`#anchored-ball-poincare`, `#log-density-fixed-point`, `#uniqueness`,
`#existence-and-point-mass` and the Prokhorov half of `#tightness`.


consumes `eq:whole-softmax-pair` at `a = 0` (L2574).  In Lean that bound exists only in
finite-cutoff form with an explicit vanishing high-frequency error (`softmaxPair_trunc`); it
must be used through the same finite-`M` route with a limit passage, never assumed in a
full-frequency pointwise form.  No file in this area states or assumes the pointwise form.

Everything else in `MacroEuStmt` is proved here from the premises:
`pr:macroeu#well-extraction` (closed limit bounds: continuity, Gaussian lower bound,
quadratic upper bound), `Z_V`-integrability, the near/far bound `g*q ≤ S` with `g*q`
integrable at every point, `ρ ≤ e^{B‖g*q‖_∞} q` (`pr:macroeu#density-upper-bound`), and
the uniform bound `ρ ≤ K(d,s,b,B,λ,Λ,C₀)`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.EuclidMacro

open RieszPoincare.WholeTail

/-- **Residual analytic core of `pr:macroeu`** (NOT proved; explicit premise of
`macroEu_of_core`).  Same binders and premises as `MacroEuStmt`. -/
def MacroEuCore : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ),
    2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < lam → 0 < Lam → 0 ≤ C₀ →
  ∀ (N : ℕ → ℕ), StrictMono N →
  ∀ (βs : ℕ → ℝ) (β : ℝ), (∀ k, 0 ≤ βs k ∧ βs k ≤ B) → Tendsto βs atTop (𝓝 β) →
  ∀ (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ),
    (∀ k, ContDiff ℝ ∞ (Vs k)) →
    (∀ k x u, fderiv ℝ (fderiv ℝ (Vs k)) x u u ≤ Lam * ‖u‖ ^ 2) →
    (∀ k x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient (Vs k) x⟫) →
    (∀ k, Vs k 0 = 0) →
    TendstoLocallyUniformly Vs V atTop →
  ∀ (f : ∀ k, ParticleConfig d (N k) → ℝ),
    (∀ k, ContDiff ℝ ∞ (f k)) → (∀ k, HasCompactSupport (f k)) →
    (∀ k, ∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (Vs k)) = 1) →
    Tendsto (fun k => PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k))
      atTop (𝓝 0) →
  ∃ ρ : OneParticle d → ℝ,
    Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ ∫ x, ρ x = 1 ∧
    (∀ x, Integrable (fun y => rieszG s b (x - y) * ρ y)) ∧
    (∀ x, ρ x = refDensity V x * Real.exp (-β * rieszConv s b ρ x) /
        ∫ y, refDensity V y * Real.exp (-β * rieszConv s b ρ y)) ∧
    (∀ (φ : BoundedContinuousFunction (OneParticle d) ℝ) (ε : ℝ), 0 < ε →
      Tendsto (fun k =>
        ((macroLaw d (N k) s b (βs k) (Vs k)).withDensity
            (fun X => ENNReal.ofReal (f k X ^ 2)))
          {X | ε < |empiricalPairing X φ - ∫ x, φ x * ρ x|})
        atTop (𝓝 0))

/-- **`pr:macroeu#well-extraction`, closed limit bounds** (L2524–L2526): the locally uniform
limit of the normalised wells is continuous and satisfies
`λ|y|²/2 − (C₀+Λ)|y| ≤ V(y) ≤ G|y| + Λ|y|²/2`. -/
theorem limitWell_bounds {d : ℕ} {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hVs : ∀ k, ContDiff ℝ ∞ (Vs k))
    (hH : ∀ k x u, fderiv ℝ (fderiv ℝ (Vs k)) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ k x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient (Vs k) x⟫) (h0 : ∀ k, Vs k 0 = 0)
    (hVlim : TendstoLocallyUniformly Vs V atTop) :
    Continuous V ∧ V 0 = 0 ∧
      (∀ y, lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ ≤ V y) ∧
      (∀ y, V y ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖y‖ + Lam / 2 * ‖y‖ ^ 2) := by
  have hVc : Continuous V :=
    hVlim.continuous (Eventually.of_forall fun k => (hVs k).continuous).frequently
  have hpt : ∀ y, Tendsto (fun k => Vs k y) atTop (𝓝 (V y)) := fun y =>
    hVlim.tendsto_comp hVc.continuousAt tendsto_const_nhds
  refine ⟨hVc, ?_, fun y => ?_, fun y => ?_⟩
  · exact tendsto_nhds_unique (hpt 0) (by simp [h0])
  · refine ge_of_tendsto' (hpt y) fun k => ?_
    have := ray_lower_bound (hVs k) hlam.le hLam.le hC₀ (hH k) (hrad k) y
    rw [h0 k] at this
    linarith
  · exact le_of_tendsto' (hpt y) fun k => le_quadratic (hVs k) hlam hLam hC₀ (hH k) (hrad k) (h0 k) y

/-- **Reduction**: the residual analytic core implies the source statement. -/
theorem macroEu_of_core (hcore : MacroEuCore) : MacroEuStmt := by
  intro d s b B lam Lam C₀ hd hs hsd hb hlam hLam hC₀
  set Kc := C₀ + Lam
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀)
  set S := convBound d s b lam Lam Kc G
  set qm := qMax d lam Lam Kc G
  refine ⟨Real.exp (B * S) * qm, ?_⟩
  intro N hN βs β hβs hβ Vs V hVs hH hrad h0 hVlim f hf hfc hf1 hE
  obtain ⟨ρ, hρm, hρ0, hρi, hρ1, hiρ, hfix, hconv⟩ :=
    hcore d s b B lam Lam C₀ hd hs hsd hb hlam hLam hC₀ N hN βs β hβs hβ Vs V hVs hH hrad h0
      hVlim f hf hfc hf1 hE
  have hB : 0 ≤ B := (hβs 0).1.trans (hβs 0).2
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun k => (hβs k).1
  have hβB : β ≤ B := le_of_tendsto' hβ fun k => (hβs k).2
  obtain ⟨hVc, -, hlow, hup⟩ := limitWell_bounds hlam hLam hC₀ hVs hH hrad h0 hVlim
  have hd1 : 1 ≤ d := by omega
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqm := measurable_refDensity hVc
  have hq0 := refDensity_nonneg V
  have hqi := integrable_refDensity hVc hlam hlow
  have hq1 := integral_refDensity hd1 hVc hlam hLam.le hG hlow hup
  have hcq := fun x => rieszConv_refDensity_le hd1 hs0 hsd hb.le hVc hlam hLam.le hG hlow hup x
  have hbdd : BddAbove (Set.range (rieszConv s b (refDensity V))) :=
    ⟨S, by rintro _ ⟨x, rfl⟩; exact (hcq x).2⟩
  have hsup : (⨆ z, rieszConv s b (refDensity V) z) ≤ S := ciSup_le fun x => (hcq x).2
  have hρb : ∀ x, ρ x ≤ Real.exp (B * ⨆ z, rieszConv s b (refDensity V) z) * refDensity V x :=
    fun x => fixedPoint_le_exp_mul hb.le hβ0 hβB hqm hq0 hqi hq1 hρm hρ0 hρi hρ1 hiρ
      (fun x => (hcq x).1) (fun x => le_ciSup hbdd x) hfix x
  refine ⟨ρ, hρm, hρ0, hρi, hρ1, integrable_exp_neg hVc hlam hlow, hiρ, hfix,
    fun x => (hcq x).1, hbdd, hρb, fun x => ?_, hconv⟩
  refine (hρb x).trans (mul_le_mul ?_ (refDensity_le hd1 hVc hlam hLam.le hG hlow hup x)
    (hq0 x) (Real.exp_pos _).le)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsup hB)

end RieszPoincare.EuclidMacro
