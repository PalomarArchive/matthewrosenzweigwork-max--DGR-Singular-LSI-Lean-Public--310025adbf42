import RieszPoincare.Providers.CPGap.Potential
import RieszPoincare.Providers.BoundedProfile.Main

set_option autoImplicit false

/-!
# `cor:prescribed` (gap case) from `thm:boundedprofile`

`cor_prescribed_gap_of_remaining`: the frozen `cor_prescribed_gap_DRAFT` type (script-copied
verbatim) from the five open node `Prop`s of `thm:boundedprofile`
(`BoundedProfile.thm_boundedprofile_of_remaining`).

Route (source proof of `cor:prescribed`, L1849–L1885, second assertion).  With `μ = e^m`,
`u = g * μ`, `Z = ∫ μ e^{β u}`, the modulated law is the Gibbs law of the effective reference
`q_{β,μ} = μ e^{β u} / Z = e^{b'}`, `b' = m + β u − log Z` (`eq:effective`,
`eq:modulated-canonical-law`; Lean: `Norm.euclidModulatedLaw_exp_eq_gibbsLaw`).  Then
* `0 ≤ u ≤ K` and `1 ≤ Z ≤ e^{βK}` give `|b' − m| ≤ βK`, hence `C_P(q_{β,μ}) ≤ e^{2βK} C_P(μ)`
  and conversely (bounded comparison, `BoundedProfile.oneBodyPI_transfer`);
* `b'` is `(L + βLK)`-Lipschitz, `D²b' ≥ −(κ + β max(κ,0) K)` under alternative (1), and
  `[∇b']_α ≤ L + β K (2L + L² e^L)` under alternative (2) (`CPGap.Potential`);
* `thm:boundedprofile` applied to `b'` (constants uniform in `β ∈ [0, B]` via `|B|`) gives
  sufficiency; its converse applied to `b'` (at the fixed `β`) gives the zero-gap converse.
Proof-route deviation: the source's `e^{-BK} C_P(μ) ≤ C_P(q) ≤ e^{BK} C_P(μ)` is used with the
cruder factor `e^{2BK}`; the Hölder bound for `|h| > 1` uses `‖∇u‖ ≤ LK` (as in the source).
The sealed `euclidModulatedLaw_agree_gap` is not needed: the frozen anchor uses the expanded law.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.CPGap

open RieszPoincare.Providers RieszPoincareDraft
open RieszPoincare.Providers.EuclidWellCor (rieszPot referenceLaw_eq_of_mul)
open RieszPoincare.Providers.BoundedProfile (bpRef bpLaw HessLowerAlt ModulusAlt OneBodyPI
  oneBodyPI_transfer hessLowerAlt_sub_const integrable_exp_of_integral_eq_one
  WholeSpaceBulkStmt FixedNGapStmt BPFixedLevelExclusionStmt BPIntermediateExclusionStmt
  BPMicroExclusionStmt thm_boundedprofile_of_remaining)

variable {d : ℕ}

/-- The reference mass `Z = ∫ e^m e^{β u}`. -/
noncomputable def refMass (s bds β : ℝ) (m : OneParticle d → ℝ) : ℝ :=
  ∫ x, Real.exp (m x) * Real.exp (β * rieszPot s bds (fun y => Real.exp (m y)) x)

/-- The effective log-density `log q_{β,μ} = m + β u − log Z` (`eq:effective`). -/
noncomputable def effPot (s bds β : ℝ) (m : OneParticle d → ℝ) (x : OneParticle d) : ℝ :=
  (m x + β * rieszPot s bds (fun y => Real.exp (m y)) x) - Real.log (refMass s bds β m)

theorem hessLowerAlt_mono {κ κ' : ℝ} {b : OneParticle d → ℝ} (h : HessLowerAlt κ b)
    (hκ : κ ≤ κ') : HessLowerAlt κ' b := by
  intro φ hφ hφs hφ0 ξ
  have h1 := h φ hφ hφs hφ0 ξ
  have h2 : 0 ≤ ‖ξ‖ ^ 2 * ∫ x, φ x := mul_nonneg (sq_nonneg _) (integral_nonneg hφ0)
  have h3 : -κ' * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ -κ * ‖ξ‖ ^ 2 * ∫ x, φ x := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hκ) h2
  exact h3.trans h1

theorem modulusAlt_mono {s L L' α : ℝ} {b : OneParticle d → ℝ} (h : ModulusAlt s L α b)
    (hL : L ≤ L') : ModulusAlt s L' α b := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, h2, fun hα => ?_⟩
  obtain ⟨hd, hH⟩ := h3 hα
  exact ⟨hd, fun x y => (hH x y).trans
    (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))⟩

section Effective

variable {s bds L β : ℝ} {m : OneParticle d → ℝ}
  (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
  (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal m) (hint : ∫ x, Real.exp (m x) = 1)
  (hβ : 0 ≤ β)

include hd hs hsd hb hL hLip hint hβ

theorem refMass_integrable :
    Integrable fun x => Real.exp (m x) * Real.exp (β * rieszPot s bds (fun y => Real.exp (m y)) x) := by
  have huc := pot_continuous (bds := bds) hd hs hsd hL hLip hint
  refine ((integrable_exp_of_integral_eq_one hint).mul_const
    (Real.exp (β * potK d s bds L))).mono'
    ((Real.continuous_exp.comp hLip.continuous).mul
      (Real.continuous_exp.comp (continuous_const.mul huc))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (pot_le hd hs hsd hb hL hLip hint x) hβ)) (Real.exp_pos _).le

theorem refMass_bounds :
    1 ≤ refMass s bds β m ∧ refMass s bds β m ≤ Real.exp (β * potK d s bds L) := by
  have hI := refMass_integrable hd hs hsd hb hL hLip hint hβ
  have hμi := integrable_exp_of_integral_eq_one hint
  constructor
  · rw [← hint]
    refine integral_mono hμi hI fun x => ?_
    have h0 : 0 ≤ β * rieszPot s bds (fun y => Real.exp (m y)) x :=
      mul_nonneg hβ (pot_nonneg hb x)
    have := Real.one_le_exp h0
    have he := Real.exp_pos (m x)
    show Real.exp (m x) ≤ Real.exp (m x) * Real.exp (β * rieszPot s bds (fun y => Real.exp (m y)) x)
    nlinarith
  · have h2 : ∫ x, Real.exp (m x) * Real.exp (β * potK d s bds L) =
        Real.exp (β * potK d s bds L) := by
      rw [integral_mul_const, hint, one_mul]
    rw [← h2]
    refine integral_mono hI (hμi.mul_const _) fun x => ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (pot_le hd hs hsd hb hL hLip hint x) hβ)) (Real.exp_pos _).le

theorem refMass_pos : 0 < refMass s bds β m :=
  lt_of_lt_of_le one_pos (refMass_bounds hd hs hsd hb hL hLip hint hβ).1

theorem abs_effPot_sub_le (x : OneParticle d) :
    |effPot s bds β m x - m x| ≤ β * potK d s bds L := by
  obtain ⟨h1, h2⟩ := refMass_bounds hd hs hsd hb hL hLip hint hβ
  have hZ := refMass_pos hd hs hsd hb hL hLip hint hβ
  have hl0 : 0 ≤ Real.log (refMass s bds β m) := Real.log_nonneg h1
  have hl1 : Real.log (refMass s bds β m) ≤ β * potK d s bds L :=
    (Real.log_le_iff_le_exp hZ).2 h2
  have hu0 : 0 ≤ β * rieszPot s bds (fun y => Real.exp (m y)) x :=
    mul_nonneg hβ (pot_nonneg hb x)
  have hu1 : β * rieszPot s bds (fun y => Real.exp (m y)) x ≤ β * potK d s bds L :=
    mul_le_mul_of_nonneg_left (pot_le hd hs hsd hb hL hLip hint x) hβ
  unfold effPot
  rw [abs_le]
  constructor <;> linarith

omit hb hβ in
theorem effPot_continuous : Continuous (effPot s bds β m) :=
  (hLip.continuous.add (continuous_const.mul
    (pot_continuous (bds := bds) hd hs hsd hL hLip hint))).sub continuous_const

theorem integral_exp_effPot : ∫ x, Real.exp (effPot s bds β m x) = 1 := by
  have hZ := refMass_pos hd hs hsd hb hL hLip hint hβ
  have e : (fun x => Real.exp (effPot s bds β m x)) = fun x =>
      Real.exp (m x) * Real.exp (β * rieszPot s bds (fun y => Real.exp (m y)) x) /
        refMass s bds β m := by
    funext x
    unfold effPot
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hZ]
  rw [e, integral_div]
  exact div_self hZ.ne'

theorem effPot_lipschitz :
    LipschitzWith (L + β * (L * potK d s bds L)).toNNReal (effPot s bds β m) := by
  have hK0 := potK_nonneg (s := s) hd hb hL hLip hint
  have hLK : 0 ≤ L * potK d s bds L := mul_nonneg hL hK0
  have hu := pot_lipschitz (bds := bds) hd hs hsd hb hL hLip hint
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 := abs_sub_le_of_lipschitz hL hLip x y
  have h2 := abs_sub_le_of_lipschitz hLK hu x y
  have e : effPot s bds β m x - effPot s bds β m y = (m x - m y) +
      β * (rieszPot s bds (fun z => Real.exp (m z)) x - rieszPot s bds (fun z => Real.exp (m z)) y) := by
    unfold effPot; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hβ]
  have := mul_le_mul_of_nonneg_left h2 hβ
  nlinarith

theorem effPot_hess {κ : ℝ} (h : HessLowerAlt κ m) :
    HessLowerAlt (κ + β * (max κ 0 * potK d s bds L)) (effPot s bds β m) := by
  have huc := pot_continuous (bds := bds) hd hs hsd hL hLip hint
  have h' : HessLowerAlt (κ + β * (max κ 0 * potK d s bds L))
      (fun x => m x + β * rieszPot s bds (fun y => Real.exp (m y)) x) := by
    intro φ hφ hφs hφ0 ξ
    have hDc : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ :=
      (Well.contDiff_infty_fderiv_apply (Well.contDiff_infty_fderiv_apply hφ ξ) ξ).continuous
    have hDs : HasCompactSupport fun x => fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ :=
      Well.hasCompactSupport_fderiv_apply (Well.hasCompactSupport_fderiv_apply hφs ξ) ξ
    have hIm : Integrable fun x => m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ :=
      (hLip.continuous.mul hDc).integrable_of_hasCompactSupport hDs.mul_left
    have hIu : Integrable fun x => β * (rieszPot s bds (fun y => Real.exp (m y)) x *
        fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) :=
      ((huc.mul hDc).integrable_of_hasCompactSupport hDs.mul_left).const_mul β
    have e : ∫ x, (m x + β * rieszPot s bds (fun y => Real.exp (m y)) x) *
          fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ =
        (∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) +
          β * ∫ x, rieszPot s bds (fun y => Real.exp (m y)) x *
            fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ := by
      rw [← integral_const_mul, ← integral_add hIm hIu]
      congr 1; funext x; ring
    rw [e]
    have h1 := h φ hφ hφs hφ0 ξ
    have h2 := pot_hessian (bds := bds) hd hs hsd hb hL hLip hint h φ hφ hφs hφ0 ξ
    have h3 := mul_le_mul_of_nonneg_left h2 hβ
    have e2 : -(κ + β * (max κ 0 * potK d s bds L)) * ‖ξ‖ ^ 2 * ∫ x, φ x =
        -κ * ‖ξ‖ ^ 2 * (∫ x, φ x) +
          β * -(max κ 0 * potK d s bds L * ‖ξ‖ ^ 2 * ∫ x, φ x) := by ring
    rw [e2]
    linarith
  exact hessLowerAlt_sub_const (hLip.continuous.add (continuous_const.mul huc)) h' _

theorem effPot_modulus {α : ℝ} (h : ModulusAlt s L α m) :
    ModulusAlt s (L + β * (potK d s bds L * (2 * L + L ^ 2 * Real.exp L))) α
      (effPot s bds β m) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, h2, fun hα => ?_⟩
  obtain ⟨hdm, hH⟩ := h3 hα
  have hD : ∀ x, HasFDerivAt (effPot s bds β m)
      (fderiv ℝ m x + β • potGrad s bds m x) x := by
    intro x
    have := ((hdm x).hasFDerivAt.add
      ((pot_hasFDerivAt hd hs hsd hb hL hLip hint hdm x).const_mul β)).sub_const
      (Real.log (refMass s bds β m))
    exact this
  refine ⟨fun x => (hD x).differentiableAt, fun x y => ?_⟩
  rw [(hD x).fderiv, (hD y).fderiv]
  have e : fderiv ℝ m x + β • potGrad s bds m x - (fderiv ℝ m y + β • potGrad s bds m y) =
      (fderiv ℝ m x - fderiv ℝ m y) + β • (potGrad s bds m x - potGrad s bds m y) := by
    rw [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hβ]
  have hA := hH x y
  have hB := mul_le_mul_of_nonneg_left
    (potGrad_holder hd hs hsd hb hL hLip hint hα h1 hH x y) hβ
  have e2 : (L + β * (potK d s bds L * (2 * L + L ^ 2 * Real.exp L))) * ‖x - y‖ ^ α =
      L * ‖x - y‖ ^ α + β * (potK d s bds L * (2 * L + L ^ 2 * Real.exp L) * ‖x - y‖ ^ α) := by
    ring
  rw [e2]
  exact add_le_add hA hB

/-- `eq:modulated-canonical-law` with the normalized effective log-density. -/
theorem euclidModulatedLaw_eq_bpLaw (N : ℕ) :
    RieszPoincareDraft.EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β =
      bpLaw d N s bds β (effPot s bds β m) := by
  have hZ := refMass_pos hd hs hsd hb hL hLip hint hβ
  rw [Norm.euclidModulatedLaw_exp_eq_gibbsLaw m s bds β hLip.continuous.measurable hZ]
  unfold bpLaw bpRef
  congr 1
  refine referenceLaw_eq_of_mul hZ fun x => ?_
  unfold effPot
  rw [one_mul, one_mul, neg_neg, Real.exp_sub, Real.exp_log hZ, mul_div_cancel₀ _ hZ.ne']
  congr 1
  unfold rieszPot
  ring

end Effective

/-- **`cor:prescribed`, gap case** (frozen `cor_prescribed_gap_DRAFT` type) from the five open
nodes of `thm:boundedprofile`. -/
theorem cor_prescribed_gap_of_remaining
    (hWSB : WholeSpaceBulkStmt) (hFN : FixedNGapStmt) (hFL : BPFixedLevelExclusionStmt)
    (hIE : BPIntermediateExclusionStmt) (hME : BPMicroExclusionStmt)
    (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    (∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m → ∫ x, Real.exp (m x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ m ∧
              ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
        let ρ := ReferenceLaw (fun x => -m x) (fun _ => 1)
        (∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ρ h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂ρ) →
        let Q := EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance Q f ≤ C * PhysicalEnergy Q f) ∧
    (∀ L κ α : ℝ, ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m →
        ∫ x, Real.exp (m x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ m ∧
              ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
        let ρ := ReferenceLaw (fun x => -m x) (fun _ => 1)
        (¬ ∃ C₁ : ℝ, ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ρ h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂ρ) →
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
          ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            LawVariance (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f ≤
              C * PhysicalEnergy (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f) := by
  have hBP := thm_boundedprofile_of_remaining hWSB hFN hFL hIE hME d hd s bds hs hsd hb
  have hd0 : 0 < d := by omega
  refine ⟨fun B L C₁ κ α => ?_, ?_⟩
  · -- sufficiency, uniformly in `β ∈ [0, B]` through `|B|`
    set K := potK d s bds L with hKdef
    set H := K * (2 * L + L ^ 2 * Real.exp L) with hHdef
    obtain ⟨C, hC0, hC⟩ := hBP.1 B (L + |B| * H) (Real.exp (2 * (|B| * K)) * max C₁ 0)
      (κ + |B| * (max κ 0 * K)) α
    refine ⟨C, hC0, ?_⟩
    intro N hN β hβ hβB m hL hLip hint halt ρ hPI Q f hf hfs
    have hββ : β ≤ |B| := hβB.trans (le_abs_self B)
    have hK0 : 0 ≤ K := potK_nonneg (s := s) hd hb hL hLip hint
    have hH0 : 0 ≤ H := mul_nonneg hK0 (by positivity)
    have hLKH : L * K ≤ H := by
      have : 0 ≤ K * (L + L ^ 2 * Real.exp L) := mul_nonneg hK0 (by positivity)
      rw [hHdef]; nlinarith
    have hB0 : 0 ≤ |B| := abs_nonneg B
    set b' := effPot s bds β m with hb'
    have hL' : 0 ≤ L + |B| * H := add_nonneg hL (mul_nonneg hB0 hH0)
    have hLip' : LipschitzWith (L + |B| * H).toNNReal b' :=
      (effPot_lipschitz hd hs hsd hb hL hLip hint hβ).weaken
        (Real.toNNReal_le_toNNReal (by
          have := mul_le_mul hββ hLKH (mul_nonneg hL hK0) hB0
          linarith))
    have hint' := integral_exp_effPot hd hs hsd hb hL hLip hint hβ
    have halt' : HessLowerAlt (κ + |B| * (max κ 0 * K)) b' ∨
        ModulusAlt s (L + |B| * H) α b' := by
      rcases halt with h | h
      · refine Or.inl (hessLowerAlt_mono (effPot_hess hd hs hsd hb hL hLip hint hβ h) ?_)
        have : 0 ≤ max κ 0 * K := mul_nonneg (le_max_right _ _) hK0
        nlinarith
      · refine Or.inr (modulusAlt_mono (effPot_modulus hd hs hsd hb hL hLip hint hβ h) ?_)
        nlinarith
    have hab := abs_effPot_sub_le hd hs hsd hb hL hLip hint hβ
    have hβK : β * K ≤ |B| * K := mul_le_mul_of_nonneg_right hββ hK0
    have hPI' : OneBodyPI (Real.exp (2 * (|B| * K)) * max C₁ 0) b' :=
      oneBodyPI_transfer hd0 hLip.continuous (effPot_continuous hd hs hsd hL hLip hint)
        hint hint' (fun x => by have := (abs_le.1 (hab x)).2; linarith)
        (fun x => by have := (abs_le.1 (hab x)).1; linarith) hPI
    show LawVariance (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f ≤
      C * PhysicalEnergy (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f
    rw [euclidModulatedLaw_eq_bpLaw hd hs hsd hb hL hLip hint hβ N]
    exact hC N hN β hβ hβB b' hL' hLip' hint' halt' hPI' f hf hfs
  · -- converse at each fixed `N ≥ 2`, `β ≥ 0`
    intro L κ α m hL hLip hint halt ρ hnoPI N hN β hβ
    set K := potK d s bds L with hKdef
    set H := K * (2 * L + L ^ 2 * Real.exp L) with hHdef
    have hK0 : 0 ≤ K := potK_nonneg (s := s) hd hb hL hLip hint
    have hH0 : 0 ≤ H := mul_nonneg hK0 (by positivity)
    have hLKH : L * K ≤ H := by
      have : 0 ≤ K * (L + L ^ 2 * Real.exp L) := mul_nonneg hK0 (by positivity)
      rw [hHdef]; nlinarith
    set b' := effPot s bds β m with hb'
    have hL' : 0 ≤ L + β * H := add_nonneg hL (mul_nonneg hβ hH0)
    have hLip' : LipschitzWith (L + β * H).toNNReal b' :=
      (effPot_lipschitz hd hs hsd hb hL hLip hint hβ).weaken
        (Real.toNNReal_le_toNNReal (by
          have := mul_le_mul_of_nonneg_left hLKH hβ
          linarith))
    have hint' := integral_exp_effPot hd hs hsd hb hL hLip hint hβ
    have halt' : HessLowerAlt (κ + β * (max κ 0 * K)) b' ∨ ModulusAlt s (L + β * H) α b' := by
      rcases halt with h | h
      · exact Or.inl (effPot_hess hd hs hsd hb hL hLip hint hβ h)
      · exact Or.inr (effPot_modulus hd hs hsd hb hL hLip hint hβ h)
    have hab := abs_effPot_sub_le hd hs hsd hb hL hLip hint hβ
    have hnoPI' : ¬ ∃ C₁ : ℝ, OneBodyPI C₁ b' := by
      rintro ⟨C₁, hC₁⟩
      exact hnoPI ⟨_, oneBodyPI_transfer hd0 (effPot_continuous hd hs hsd hL hLip hint)
        hLip.continuous hint' hint (a := β * K)
        (fun x => by have := (abs_le.1 (hab x)).1; linarith)
        (fun x => by have := (abs_le.1 (hab x)).2; linarith) hC₁⟩
    rw [euclidModulatedLaw_eq_bpLaw hd hs hsd hb hL hLip hint hβ N]
    exact hBP.2 (L + β * H) (κ + β * (max κ 0 * K)) α b' hL' hLip' hint' halt' hnoPI' N hN β hβ

end RieszPoincare.Providers.CPGap
