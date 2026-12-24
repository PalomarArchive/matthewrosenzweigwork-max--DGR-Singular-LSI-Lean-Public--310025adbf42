module

public import RieszPoincare.Providers.Mollify.Torus
public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusProj

@[expose] public section

set_option autoImplicit false

/-!
# Mollification step of `thm:scoreextension` (node `thm:scoreextension#mollification`)

Source L1567–L1576: "For general summands, convolve each one periodically with a nonnegative
approximate identity. Convolution preserves its Lipschitz bound and its respective trace,
upper-Hessian, or Hölder condition, and each summand converges uniformly. […] Normalize the
exponential of the sum. At fixed `N, β`, the normalized Gibbs density ratios then converge
uniformly to one […]. Passing to the limit for smooth tests […] proves the assertion with the same
uniform constants."

* `ScoreExtensionSmooth`: the smooth-summand case (node `thm:scoreextension#smooth-case`, NOT
  proved here) — exactly the conclusion and quantifier order of the frozen
  `thm_scoreextension_DRAFT`, restricted to `C^∞` lifts of the summands, with the pointwise forms
  `Δ b̃₁ ≥ -κ`, `D² b̃₂ ≤ κ I` used by the audited `TorusPair/Reg*` results.
* `scoreExtension_of_smooth : ScoreExtensionSmooth → <type of thm_scoreextension_DRAFT>`, with the
  same constant `C` (chosen before `N, β` and the reference data, independent of the
  mollification scale).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff NNReal
open RieszPoincareDraft

namespace RieszPoincare.Providers.Mollify

/-- **Smooth-summand case of `thm:scoreextension`** (graph node
`thm:scoreextension#smooth-case`; a `Prop`, not proved here).  The frozen conclusion and
quantifier order of `thm_scoreextension_DRAFT`, for `C^∞` lifted summands with the pointwise
bounds `Δ b̃₁ ≥ -κ` and `D² b̃₂ ≤ κ I`. -/
def ScoreExtensionSmooth : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
        ∫ x, Real.exp (b x) = 1 →
        (∀ x, b x = b₁ x + b₂ x + b₃ x + c₀) →
        ContDiff ℝ ∞ (b₁ ∘ torusProj d) →
        ContDiff ℝ ∞ (b₂ ∘ torusProj d) →
        ContDiff ℝ ∞ (b₃ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₁ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₂ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₃ ∘ torusProj d) →
        -- `Δ b₁ ≥ -κ` pointwise (on the smooth periodic lift)
        (∀ z, -κ ≤ ∑ k, fderiv ℝ (fderiv ℝ (b₁ ∘ torusProj d)) z
            (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) →
        -- `D² b₂ ≤ κ I` pointwise (on the smooth periodic lift)
        (∀ z ξ, fderiv ℝ (fderiv ℝ (b₂ ∘ torusProj d)) z ξ ξ ≤ κ * ‖ξ‖ ^ 2) →
        -- third term: `b₃ = 0`, or the `α` alternative
        (b₃ = 0 ∨
          (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ (b₃ ∘ torusProj d) ∧
              ∀ x y, ‖fderiv ℝ (b₃ ∘ torusProj d) x - fderiv ℝ (b₃ ∘ torusProj d) y‖
                ≤ L * ‖x - y‖ ^ α))) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P

/-! ### Auxiliary identities -/

theorem abs_exp_sub_one_le {A m : ℝ} (h : |A| ≤ m) : |Real.exp A - 1| ≤ Real.exp m - 1 := by
  have h1 := Real.add_one_le_exp A
  have h2 := Real.add_one_le_exp m
  have h3 : Real.exp A ≤ Real.exp m := Real.exp_le_exp.mpr (le_of_abs_le h)
  have h4 := (abs_le.mp h).1
  rw [abs_le]
  constructor <;> linarith

theorem abs_prod_exp_sub_one_le {d N : ℕ} {δ : UnitAddTorus (Fin d) → ℝ} {m : ℝ}
    (hδ : ∀ x, |δ x| ≤ m) (X : Configuration d N) :
    |∏ i, Real.exp (δ (X i)) - 1| ≤ Real.exp (N * m) - 1 := by
  rw [← Real.exp_sum]
  refine abs_exp_sub_one_le ?_
  calc |∑ i, δ (X i)| ≤ ∑ i, |δ (X i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, m := Finset.sum_le_sum fun i _ => hδ _
    _ = N * m := by simp

/-- Shifting the log-reference by `δ` and a constant multiplies the Gibbs density by
`∏ e^{δ(X_i)}`, up to normalization. -/
theorem canonicalLaw_exp_add {d N : ℕ} (g : UnitAddTorus (Fin d) → ℝ) (β : ℝ)
    (b δ : UnitAddTorus (Fin d) → ℝ) (c : ℝ) :
    CanonicalLaw (N := N) g (fun x => Real.exp (b x + δ x + c)) β =
      NormalizedTilt volume (fun X => GibbsWeight (N := N) g (fun x => Real.exp (b x)) β X *
        ∏ i, Real.exp (δ (X i))) := by
  have hw : GibbsWeight (N := N) g (fun x => Real.exp (b x + δ x + c)) β = fun X =>
      Real.exp c ^ N * (GibbsWeight (N := N) g (fun x => Real.exp (b x)) β X *
        ∏ i, Real.exp (δ (X i))) := by
    funext X
    simp only [GibbsWeight, ProductDensity, Real.exp_add, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [CanonicalLaw, hw, TorusKernel.normalizedTilt_const_mul _ _ (pow_pos (Real.exp_pos _) _)]

/-! ### The mollified, renormalized reference -/

/-- Sum of the three periodically mollified summands at scale `mollScale n`. -/
noncomputable def mollSum {d : ℕ} (n : ℕ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) :
    UnitAddTorus (Fin d) → ℝ :=
  fun x => mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x + mollT (rhoN d n) b₃ x

/-- The normalizing constant of the mollified reference. -/
noncomputable def mollConst {d : ℕ} (n : ℕ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  -Real.log (∫ x, Real.exp (mollSum n b₁ b₂ b₃ x))

/-- **Mollification step of `thm:scoreextension`.**  The smooth-summand case implies the frozen
statement `thm_scoreextension_DRAFT` (exactly its type), with the same constant `C`. -/
theorem scoreExtension_of_smooth (hS : ScoreExtensionSmooth) :
    ∀ (d : ℕ) (hd : 2 ≤ d) (s a B L κ α : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (hL : 0 ≤ L),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
        ∫ x, Real.exp (b x) = 1 →
        (∀ x, b x = b₁ x + b₂ x + b₃ x + c₀) →
        LipschitzWith L.toNNReal (b₁ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₂ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₃ ∘ torusProj d) →
        -- `Δ b₁ ≥ -κ` in distributions (tested on the periodic lift)
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) →
          -κ * ∫ x, φ x ≤ ∫ x, b₁ (torusProj d x) *
            ∑ k, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single k 1)) →
        -- `D² b₂ ≤ κ I` in distributions (tested on the periodic lift, every direction)
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) → ∀ ξ : EuclideanSpace ℝ (Fin d),
          ∫ x, b₂ (torusProj d x) * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ
            ≤ κ * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        -- third term: `b₃ = 0`, or the `α` alternative
        (b₃ = 0 ∨
          (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ (b₃ ∘ torusProj d) ∧
              ∀ x y, ‖fderiv ℝ (b₃ ∘ torusProj d) x - fderiv ℝ (b₃ ∘ torusProj d) y‖
                ≤ L * ‖x - y‖ ^ α))) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by
  intro d hd s a B L κ α hs hsd ha hL
  obtain ⟨C, hC0, hC⟩ := hS d hd s a B L κ α hs hsd ha hL
  refine ⟨C, hC0, ?_⟩
  intro N hN β hβ hβB b b₁ b₂ b₃ c₀ hnorm hsum hL₁ hL₂ hL₃ hΔ hD2 h3 P f hf
  have := TorusKernel.torus_volume_isProbability d
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hρ : ∀ n : ℕ, IsMollifier (rhoN d n) (mollScale n) := fun n => isMollifier_rhoN n
  -- the summands: continuity of lifts, measurability on the torus
  have hc₁ := hL₁.continuous
  have hc₂ := hL₂.continuous
  have hc₃ := hL₃.continuous
  have hbm : Measurable b := by
    have : b = fun x => b₁ x + b₂ x + b₃ x + c₀ := funext hsum
    rw [this]
    exact (((measurable_of_continuous_lift hc₁).add (measurable_of_continuous_lift hc₂)).add
      (measurable_of_continuous_lift hc₃)).add_const c₀
  -- the mollified summands
  have hMc : ∀ (n : ℕ) (bℓ : UnitAddTorus (Fin d) → ℝ), Continuous (bℓ ∘ torusProj d) →
      Continuous (mollT (rhoN d n) bℓ ∘ torusProj d) := fun n bℓ h => by
    rw [mollT_comp]
    exact (contDiff_moll (hρ n) h).continuous
  have hσm : ∀ n, Measurable (mollSum n b₁ b₂ b₃) := fun n =>
    ((measurable_of_continuous_lift (hMc n b₁ hc₁)).add
      (measurable_of_continuous_lift (hMc n b₂ hc₂))).add
      (measurable_of_continuous_lift (hMc n b₃ hc₃))
  have hσb : ∀ n, ∃ K, ∀ x, |mollSum n b₁ b₂ b₃ x| ≤ K := fun n => by
    have hcs : Continuous (mollSum n b₁ b₂ b₃ ∘ torusProj d) :=
      ((hMc n b₁ hc₁).add (hMc n b₂ hc₂)).add (hMc n b₃ hc₃)
    exact exists_bound_of_continuous_lift hcs
  have hZpos : ∀ n, 0 < ∫ x, Real.exp (mollSum n b₁ b₂ b₃ x) := fun n => by
    obtain ⟨K, hK⟩ := hσb n
    apply integral_exp_pos
    refine Integrable.of_bound (hσm n).exp.aestronglyMeasurable (Real.exp K)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hK x))
  -- the renormalized mollified reference `bN n = b₁ⁿ + b₂ⁿ + b₃ⁿ + cₙ`
  have hnormN : ∀ n, ∫ x, Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
      mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃) = 1 := fun n => by
    have e : (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
        mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) =
        fun x => Real.exp (mollSum n b₁ b₂ b₃ x) * Real.exp (mollConst n b₁ b₂ b₃) :=
      funext fun x => by rw [← Real.exp_add]; rfl
    rw [e, integral_mul_const, mollConst, Real.exp_neg, Real.exp_log (hZpos n),
      mul_inv_cancel₀ (hZpos n).ne']
  -- the smooth case applied to the mollified data
  have hsm : ∀ n, variance f (CanonicalLaw (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
        mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β) ≤
      C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
        mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β) := by
    intro n
    have third : (mollT (rhoN d n) b₃ = 0 ∨
        (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
          (0 < α → Differentiable ℝ (mollT (rhoN d n) b₃ ∘ torusProj d) ∧
            ∀ x y, ‖fderiv ℝ (mollT (rhoN d n) b₃ ∘ torusProj d) x -
              fderiv ℝ (mollT (rhoN d n) b₃ ∘ torusProj d) y‖ ≤ L * ‖x - y‖ ^ α))) := by
      rcases h3 with h0 | ⟨hα0, hα1, hαd, hH⟩
      · left
        rw [h0]
        exact mollT_zero _
      · right
        refine ⟨hα0, hα1, hαd, fun hα => ?_⟩
        obtain ⟨hdiff, hhol⟩ := hH hα
        rw [mollT_comp]
        exact ⟨(contDiff_moll (hρ n) hc₃).differentiable (by simp),
          holder_moll (hρ n) hL₃ hdiff hα hhol⟩
    have hCD : ∀ bℓ : UnitAddTorus (Fin d) → ℝ, Continuous (bℓ ∘ torusProj d) →
        ContDiff ℝ ∞ (mollT (rhoN d n) bℓ ∘ torusProj d) := fun bℓ h => by
      rw [mollT_comp]
      exact contDiff_moll (hρ n) h
    have hLip : ∀ bℓ : UnitAddTorus (Fin d) → ℝ, LipschitzWith L.toNNReal (bℓ ∘ torusProj d) →
        LipschitzWith L.toNNReal (mollT (rhoN d n) bℓ ∘ torusProj d) := fun bℓ h => by
      rw [mollT_comp]
      exact lipschitz_moll (hρ n) h
    have htr : ∀ z, -κ ≤ ∑ k, fderiv ℝ (fderiv ℝ (mollT (rhoN d n) b₁ ∘ torusProj d)) z
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := fun z => by
      rw [mollT_comp]
      exact trace_moll_ge (hρ n) hc₁ hΔ z
    have hup : ∀ z ξ, fderiv ℝ (fderiv ℝ (mollT (rhoN d n) b₂ ∘ torusProj d)) z ξ ξ ≤
        κ * ‖ξ‖ ^ 2 := fun z ξ => by
      rw [mollT_comp]
      exact hess_moll_le (hρ n) hc₂ hD2 z ξ
    exact hC N hN β hβ hβB _ (mollT (rhoN d n) b₁) (mollT (rhoN d n) b₂) (mollT (rhoN d n) b₃)
      (mollConst n b₁ b₂ b₃) (hnormN n) (fun x => rfl) (hCD b₁ hc₁) (hCD b₂ hc₂) (hCD b₃ hc₃)
      (hLip b₁ hL₁) (hLip b₂ hL₂) (hLip b₃ hL₃) htr hup third f hf
  /- Passage to the limit `n → ∞` at fixed `N, β`. -/
  -- uniform closeness of the summands
  have hLc : ((L.toNNReal : ℝ≥0) : ℝ) = L := Real.coe_toNNReal L hL
  set δ : ℕ → UnitAddTorus (Fin d) → ℝ := fun n x => mollSum n b₁ b₂ b₃ x - (b x - c₀) with hδdef
  have hδ : ∀ n x, |δ n x| ≤ 3 * L * mollScale n := by
    intro n x
    have h1 := abs_mollT_sub_le (hρ n) hL₁ x
    have h2 := abs_mollT_sub_le (hρ n) hL₂ x
    have h3' := abs_mollT_sub_le (hρ n) hL₃ x
    rw [hLc] at h1 h2 h3'
    have e : δ n x = (mollT (rhoN d n) b₁ x - b₁ x) + (mollT (rhoN d n) b₂ x - b₂ x) +
        (mollT (rhoN d n) b₃ x - b₃ x) := by
      simp only [hδdef, mollSum]
      rw [hsum x]
      ring
    rw [e]
    calc _ ≤ |mollT (rhoN d n) b₁ x - b₁ x| + |mollT (rhoN d n) b₂ x - b₂ x| +
          |mollT (rhoN d n) b₃ x - b₃ x| := abs_add_three _ _ _
      _ ≤ 3 * L * mollScale n := by linarith
  -- the mollified laws are tilts of the original weight by `∏ e^{δ(X_i)}`
  have hlaw : ∀ n, CanonicalLaw (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
        mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β =
      NormalizedTilt volume (fun X => GibbsWeight (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (b x)) β X * ∏ i, Real.exp (δ n (X i))) := fun n => by
    rw [← canonicalLaw_exp_add _ β b (δ n) (mollConst n b₁ b₂ b₃ - c₀)]
    congr 2
    funext x
    congr 1
    simp only [hδdef, mollSum]
    ring
  -- the original weight
  obtain ⟨cK, hcK, hK⟩ := RieszL1Foundation d hd s a hs0 hsd ha
  obtain ⟨hgm, -, -, -, hgl, -⟩ := hK 0 le_rfl
  obtain ⟨hWi, hWpos, hPprob⟩ := Misc.gibbsWeight_normalizer_of_pos (N := N)
    (RieszKernel d s a 0) (fun x => Real.exp (b x)) hgm cK hcK hgl
    (fun x => (Real.exp_pos _).le) (by rw [hnorm]; exact one_pos) β hβ
  have hWm : Measurable (GibbsWeight (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (b x)) β) :=
    (measurable_const.mul (TorusKernel.pairEnergy_measurable _ hgm)).exp.mul
      (Finset.measurable_prod _ fun i _ => hbm.exp.comp (measurable_pi_apply i))
  have hW0 : ∀ X, 0 ≤ GibbsWeight (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β X :=
    fun X => mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
  have hRm : ∀ n, Measurable (fun X : Configuration d N => ∏ i, Real.exp (δ n (X i))) :=
    fun n => Finset.measurable_prod _ fun i _ =>
      (((hσm n).sub (hbm.sub_const c₀)).exp).comp (measurable_pi_apply i)
  have hR0 : ∀ n (X : Configuration d N), 0 ≤ ∏ i, Real.exp (δ n (X i)) :=
    fun n X => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hRη : ∀ n (X : Configuration d N),
      |∏ i, Real.exp (δ n (X i)) - 1| ≤ Real.exp (N * (3 * L * mollScale n)) - 1 :=
    fun n X => abs_prod_exp_sub_one_le (hδ n) X
  have hη : Tendsto (fun n => Real.exp (N * (3 * L * mollScale n)) - 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => (N : ℝ) * (3 * L * mollScale n)) atTop (𝓝 0) := by
      simpa using (tendsto_mollScale.const_mul (3 * L)).const_mul (N : ℝ)
    have := ((Real.continuous_exp.tendsto 0).comp h0).sub_const 1
    simpa using this
  have hconv : ∀ F : Configuration d N → ℝ, Measurable F → (∃ K, ∀ X, |F X| ≤ K) →
      Tendsto (fun n => ∫ X, F X ∂(CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
          mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β)) atTop (𝓝 (∫ X, F X ∂P)) := by
    rintro F hF ⟨K, hK⟩
    simp_rw [hlaw]
    exact tendsto_integral_tilt volume hWm hW0 hWi hWpos hRm hR0 hRη hη hF hK
  -- variances and energies converge
  obtain ⟨hfm, Kf, hKf⟩ := smoothCore_bounded hf
  obtain ⟨hgm', Kg, hKg⟩ := coordinateGradient_sq_bounded hf
  have hvar : ∀ (μ : Measure (Configuration d N)) [IsProbabilityMeasure μ],
      variance f μ = ∫ X, f X ^ 2 ∂μ - (∫ X, f X ∂μ) ^ 2 := by
    intro μ _
    rw [variance_eq_sub (MemLp.of_bound hfm.aestronglyMeasurable Kf
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hKf X))]
    rfl
  have hPn : ∀ n, IsProbabilityMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
        mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β) := fun n =>
    Misc.canonicalLaw_isProbability hd hs0 hsd ha hβ _ (fun x => (Real.exp_pos _).le)
      (by rw [hnormN n]; exact one_pos)
  have : IsProbabilityMeasure P := hPprob
  have hf2 : Tendsto (fun n => ∫ X, f X ^ 2 ∂(CanonicalLaw (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
        mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β)) atTop (𝓝 (∫ X, f X ^ 2 ∂P)) :=
    hconv _ (hfm.pow_const 2) ⟨Kf ^ 2, fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKf X) 2⟩
  have hf1 := hconv f hfm ⟨Kf, hKf⟩
  have hV : Tendsto (fun n => variance f (CanonicalLaw (N := N) (RieszKernel d s a 0)
      (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
        mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β)) atTop (𝓝 (variance f P)) := by
    have e : ∀ n, variance f (CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
          mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β) =
        ∫ X, f X ^ 2 ∂(CanonicalLaw (N := N) (RieszKernel d s a 0)
          (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
            mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β) -
        (∫ X, f X ∂(CanonicalLaw (N := N) (RieszKernel d s a 0)
          (fun x => Real.exp (mollT (rhoN d n) b₁ x + mollT (rhoN d n) b₂ x +
            mollT (rhoN d n) b₃ x + mollConst n b₁ b₂ b₃)) β)) ^ 2 := fun n => by
      have := hPn n
      exact hvar _
    simp_rw [e]
    rw [hvar P]
    exact hf2.sub (hf1.pow 2)
  have hE := hconv _ hgm' ⟨Kg, hKg⟩
  exact le_of_tendsto_of_tendsto' hV (hE.const_mul C) hsm

end RieszPoincare.Providers.Mollify
