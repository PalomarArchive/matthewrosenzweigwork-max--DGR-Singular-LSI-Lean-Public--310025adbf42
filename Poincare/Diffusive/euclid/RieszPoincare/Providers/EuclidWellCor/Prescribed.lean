import RieszPoincare.Providers.EuclidWellCor.ThWhole
import RieszPoincare.Providers.EuclidWellCor.Wells
set_option autoImplicit false

/-!
# `cor:prescribed#well` conditional on `MicroExclusionStmt` only

`cor_prescribed_well_of_micro`: the frozen `cor_prescribed_well_DRAFT` type (script-copied
verbatim) from `MicroExclusionStmt`, via `th_whole_of_micro` applied to the effective potential
`V_β = V - β g*μ` (`cor:prescribed#well-apply`, source L1862–L1887).

Route.  With `μ = Z_V⁻¹ e^{-V}` (`Z_V > 0`; if `Z_V = 0` then `μ ≡ 0` and the modulated law is the
zero measure, so the inequality is `0 ≤ 0`):
* `μ ≤ (∫ e^{-Λ‖z‖²/2})⁻¹` (midpoint inequality), hence `0 ≤ g*μ ≤ K` (`#K-bound-well`);
* second differences of `g*μ` are `≥ -ΛK‖v‖²` (`#convolution-hessian`), so `g*μ` is continuous,
  locally Lipschitz, has `D(g*μ)(x) r ≤ (K + ΛK/2)‖r‖` where differentiable, and
  `D²(g*μ) ≥ -ΛK` distributionally;
* hence `V_β` satisfies `eq:wellassumptions` with `(λ/2, Λ + |B|ΛK, C₀ + B²G²/(2λ))`
  (`#well-effective-potential`, source L1882–L1885);
* `Q = P^{q_{β,μ}}` with `q_{β,μ} ∝ e^{-V_β}` (`eq:effective`, `eq:modulated-canonical-law`,
  via `Norm.euclidModulatedLaw_eq_gibbsLaw`, with `Z_ref > 0` from `0 ≤ g*μ ≤ K`).
Proof-route deviations: (1) the uniform gradient bound on `g*μ` is obtained from semiconvexity and
`0 ≤ g*μ ≤ K` instead of `‖∇μ‖₁ + ‖∇μ‖_∞` (source L1871–L1878); (2) only the sup bound of `μ`
is used (no Gaussian decay); (3) `agree-well` is not needed: the frozen law is the expanded form.
-/

open MeasureTheory ProbabilityTheory Metric Set
open scoped ContDiff

namespace RieszPoincare.Providers.EuclidWellCor

open RieszPoincare.Providers RieszPoincare RieszPoincareDraft

/-- The constant `K = b (M ∫_{B₁} ‖z‖^{-s} + 1)`, `M = (∫ e^{-Λ‖z‖²/2})⁻¹`, bounding `g*μ`. -/
noncomputable def wellK (d : ℕ) (s bds Lam : ℝ) : ℝ :=
  bds * ((gaussMass d Lam)⁻¹ * ballRieszMass d s + 1)

theorem wellK_nonneg {d : ℕ} {s bds Lam : ℝ} (hb : 0 ≤ bds) (hLam : 0 < Lam) :
    0 ≤ wellK d s bds Lam :=
  mul_nonneg hb (add_nonneg (mul_nonneg (inv_nonneg.2 (gaussMass_pos hLam).le)
    (ballRieszMass_nonneg s)) zero_le_one)

theorem cor_prescribed_well_of_micro (h : WholeMain.MicroExclusionStmt) (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
        let Q := EuclidModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance Q f ≤ C * PhysicalEnergy Q f := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : 1 ≤ d := by omega
  set K := wellK d s bds Lam with hKdef
  have hK0 : 0 ≤ K := wellK_nonneg hb.le hLam
  set Cc := Lam * K with hCc
  have hCc0 : 0 ≤ Cc := mul_nonneg hLam.le hK0
  set Gh := K + Cc / 2 with hGh
  obtain ⟨C, hC0, hC⟩ := th_whole_of_micro h d hd s bds B (lam / 2) (Lam + |B| * Cc)
    (C0 + B ^ 2 * Gh ^ 2 / (2 * lam)) hs hsd hb (by positivity) (by positivity) (by positivity)
  refine ⟨C, hC0, ?_⟩
  intro N hN β hβ hβB V hV x₀ hHess hconf Q f hf hfs
  have hZ0 : 0 ≤ ReferencePartition V (fun _ => 1) := integral_nonneg fun x => by
    simp only [one_mul]; exact (Real.exp_pos _).le
  rcases hZ0.eq_or_lt with hZ | hZpos
  · -- zero mass: `e^{-V}` not integrable, the modulated law is `0`
    have hQ : Q = 0 := by
      show EuclidModulatedLaw (N := N)
        (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β = 0
      rw [← hZ]
      simp only [inv_zero, zero_mul]
      exact euclidModulatedLaw_zero (by omega) s bds β
    rw [hQ]
    simp [LawVariance, PhysicalEnergy]
  -- positive mass
  set Z := ReferencePartition V (fun _ => 1) with hZdef
  have hVc := hV.continuous
  have hint : Integrable fun x => Real.exp (-V x) := by
    have : Integrable fun x => (1 : ℝ) * Real.exp (-V x) :=
      Integrable.of_integral_ne_zero hZpos.ne'
    simpa using this
  have hZint : Z = ∫ x, Real.exp (-V x) := by simp [hZdef, ReferencePartition]
  set μ : OneParticle d → ℝ := fun x => Z⁻¹ * Real.exp (-V x) with hμdef
  have hμc : Continuous μ := continuous_const.mul (Real.continuous_exp.comp hVc.neg)
  have hμ0 : ∀ y, 0 ≤ μ y := fun y => mul_nonneg (inv_nonneg.2 hZpos.le) (Real.exp_pos _).le
  have hμi : Integrable μ := hint.const_mul _
  have hμ1 : ∫ y, μ y = 1 := by
    simp only [hμdef]
    rw [integral_const_mul, ← hZint, inv_mul_cancel₀ hZpos.ne']
  have hμM : ∀ y, μ y ≤ (gaussMass d Lam)⁻¹ := by
    intro y
    have h1 := exp_neg_mul_gaussMass_le hVc hHess hLam hint y
    rw [← hZint] at h1
    have hG := gaussMass_pos (d := d) hLam
    simp only [hμdef]
    rw [inv_mul_le_iff₀ hZpos, ← div_eq_mul_inv, le_div_iff₀ hG]
    exact h1
  have hμ2 : ∀ y v, 2 * μ y - Lam * ‖v‖ ^ 2 * μ y ≤ μ (y + v) + μ (y - v) :=
    fun y v => density_second_diff hVc hHess hZpos.le y v
  set u := rieszPot s bds μ with hudef
  have hu0 : ∀ x, 0 ≤ u x := rieszPot_nonneg hb.le hμ0
  have huK : ∀ x, u x ≤ K := fun x =>
    rieszPot_le hd1 hs0.le hsd hb.le hμc hμ0 hμM hμi hμ1 x
  have huc : Continuous u := continuous_rieszPot hd1 hs0 hsd hμc hμ0 hμM hμi
  have hu2 : ∀ x v, -(Cc * ‖v‖ ^ 2) ≤ u (x + v) + u (x - v) - 2 * u x := by
    intro x v
    have h1 := rieszPot_second_diff hd1 hs0.le hsd hb.le hμc hμ0 hμi hμ2 x v
    have h2 : Lam * ‖v‖ ^ 2 * u x ≤ Lam * ‖v‖ ^ 2 * K :=
      mul_le_mul_of_nonneg_left (huK x) (by positivity)
    have h3 : Cc * ‖v‖ ^ 2 = Lam * ‖v‖ ^ 2 * K := by rw [hCc]; ring
    rw [h3]
    linarith
  have huLL : LocallyLipschitz u := locallyLipschitz_of_second_diff huc hu2
  -- the effective potential `V_β = V - β g*μ`
  set V' : OneParticle d → ℝ := fun x => V x - β * u x with hV'def
  have hV'LL : LocallyLipschitz V' := by
    have h1 : LocallyLipschitz fun x => β * u x :=
      (ContDiff.locallyLipschitz (𝕂 := ℝ)
        (contDiff_const.mul contDiff_id : ContDiff ℝ 1 fun r : ℝ => β * r)).comp huLL
    exact hV.sub h1
  have hHess' : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → ∀ ξ : OneParticle d,
      ∫ x, V' x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤
        (Lam + |B| * Cc) * ‖ξ‖ ^ 2 * ∫ x, φ x := by
    intro φ hφ hφs hφ0 ξ
    have hDc : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ :=
      (Well.contDiff_infty_fderiv_apply (Well.contDiff_infty_fderiv_apply hφ ξ) ξ).continuous
    have hDs : HasCompactSupport fun x => fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ :=
      Well.hasCompactSupport_fderiv_apply (Well.hasCompactSupport_fderiv_apply hφs ξ) ξ
    have hIV : Integrable fun x => V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ :=
      (hVc.mul hDc).integrable_of_hasCompactSupport hDs.mul_left
    have hIu : Integrable fun x => β * (u x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) :=
      ((huc.mul hDc).integrable_of_hasCompactSupport hDs.mul_left).const_mul β
    have e : ∫ x, V' x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ =
        (∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) -
          β * ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ := by
      rw [← integral_const_mul, ← integral_sub hIV hIu]
      congr 1; funext x; simp only [hV'def]; ring
    rw [e]
    have h1 := hHess φ hφ hφs hφ0 ξ
    have h2 := hessian_ge_of_second_diff huc hu2 φ hφ hφs hφ0 ξ
    have hφI : 0 ≤ ∫ x, φ x := integral_nonneg hφ0
    have hX : 0 ≤ Cc * ‖ξ‖ ^ 2 * ∫ x, φ x := by positivity
    have h3 : β * (Cc * ‖ξ‖ ^ 2 * ∫ x, φ x) ≤ |B| * (Cc * ‖ξ‖ ^ 2 * ∫ x, φ x) :=
      mul_le_mul_of_nonneg_right (hβB.trans (le_abs_self B)) hX
    have h4 := mul_le_mul_of_nonneg_left h2 hβ
    have h5 : (Lam + |B| * Cc) * ‖ξ‖ ^ 2 * ∫ x, φ x =
        Lam * ‖ξ‖ ^ 2 * (∫ x, φ x) + |B| * (Cc * ‖ξ‖ ^ 2 * ∫ x, φ x) := by ring
    rw [h5]
    linarith
  have hconf' : ∀ᵐ x, lam / 2 * ‖x - x₀‖ ^ 2 - (C0 + B ^ 2 * Gh ^ 2 / (2 * lam)) ≤
      inner ℝ (x - x₀) (gradient V' x) := by
    filter_upwards [hconf, WholeMain.ae_differentiableAt_of_locallyLipschitz huLL] with x hx hdx
    set r := x - x₀ with hr
    have hextra : 0 ≤ B ^ 2 * Gh ^ 2 / (2 * lam) := by positivity
    by_cases hVx : DifferentiableAt ℝ V x
    · have e1 : ∀ F : OneParticle d → ℝ, inner ℝ r (gradient F x) = fderiv ℝ F x r := fun F => by
        rw [real_inner_comm, EuclidMacro.fderiv_apply_eq_inner_gradient]
      have hg : inner ℝ r (gradient V' x) = inner ℝ r (gradient V x) - β * fderiv ℝ u x r := by
        have hfd : HasFDerivAt (fun y => V y - β * u y) (fderiv ℝ V x - β • fderiv ℝ u x) x :=
          hVx.hasFDerivAt.sub (hdx.hasFDerivAt.const_mul β)
        rw [e1, e1, hV'def, hfd.fderiv]
        simp
      rw [hg]
      have hgr := fderiv_le_mul_norm_of_second_diff huc hu2 hu0 huK hdx r
      have hβg : β * fderiv ℝ u x r ≤ β * (Gh * ‖r‖) := mul_le_mul_of_nonneg_left hgr hβ
      have hB2 : β ^ 2 ≤ B ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hβB) (add_nonneg hβ (hβ.trans hβB))]
      have hamgm : lam / 2 * ‖r‖ ^ 2 + β ^ 2 * Gh ^ 2 / (2 * lam) - β * (Gh * ‖r‖) =
          (lam * ‖r‖ - β * Gh) ^ 2 / (2 * lam) := by
        field_simp; ring
      have hsq : 0 ≤ (lam * ‖r‖ - β * Gh) ^ 2 / (2 * lam) := by positivity
      have hB2' : β ^ 2 * Gh ^ 2 / (2 * lam) ≤ B ^ 2 * Gh ^ 2 / (2 * lam) := by gcongr
      linarith
    · have hV'x : ¬ DifferentiableAt ℝ V' x := fun h' => hVx (by
        have h3 : DifferentiableAt ℝ (fun y => V' y + β * u y) x := h'.add (hdx.const_mul β)
        have e : (fun y => V' y + β * u y) = V := by funext y; simp [hV'def]
        rwa [e] at h3)
      rw [gradient_eq_zero_of_not_differentiableAt hV'x, inner_zero_right]
      rw [gradient_eq_zero_of_not_differentiableAt hVx, inner_zero_right] at hx
      have := mul_nonneg hlam.le (sq_nonneg ‖r‖)
      linarith
  have hQ : Q = GibbsLaw (N := N) (ReferenceLaw V' (fun _ => 1)) s (s * bds * β) 0 := by
    show EuclidModulatedLaw (N := N) μ s bds β = _
    have hZ' : 0 < ∫ x, μ x * Real.exp (β * ∫ y, bds * ‖x - y‖ ^ (-s) * μ y) := by
      refine Norm.refPartition_pos μ s bds β hμ0 hμ1 ?_
      refine (hμi.mul_const (Real.exp (β * K))).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (hμc.mul (Real.continuous_exp.comp (continuous_const.mul huc))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hμ0 x) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (huK x) hβ)) (hμ0 x)
    rw [Norm.euclidModulatedLaw_eq_gibbsLaw μ s bds β hμc.measurable hμ0 hZ']
    congr 1
    refine referenceLaw_eq_of_mul (inv_pos.2 hZpos) fun x => ?_
    show μ x * Real.exp (-(-(β * u x))) = Z⁻¹ * (1 * Real.exp (-(V x - β * u x)))
    simp only [hμdef]
    rw [neg_neg, show -(V x - β * u x) = -V x + β * u x by ring, Real.exp_add]
    ring
  rw [hQ]
  exact hC N hN β hβ hβB V' hV'LL x₀ hHess' hconf' f hf hfs

end RieszPoincare.Providers.EuclidWellCor
