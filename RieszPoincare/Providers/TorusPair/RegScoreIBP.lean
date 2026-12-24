module

public import RieszPoincare.Providers.TorusPair.RegBounds
public import RieszPoincare.Providers.TorusPair.CommonIBP

@[expose] public section

/-!
# One-label integration by parts for the background Laplacian and the pair sources
(`eq:score-oneibp` L503–L514, `eq:score-oneibp#one-body-terms` L515–L517,
`sec:pair#b2-pair-source` L519–L524, `sec:pair#b3-pair-source` L524–L526)

* `score_oneibp`: for the field `v = A ∇b_ℓ` (`gradField`),
  `E[f² A ∑_i Δb_ℓ(x_i)] = -2 E[f D_v f] + E[f² D_v U]`, all integrands integrable
  (from `torus_ibp_first` with `Y = (A ∇b_ℓ(x_i))_i`); `D_v U` is expanded by
  `commonDeriv_potential` into the one-body term and the pair term
  `β N⁻¹ ∑_{i<k} A(∇b_ℓ(x_i) - ∇b_ℓ(x_k))·∇g(x_i - x_k)`.
* `b2_pair_source`, `b3_pair_source`: pointwise pair-source bounds.
* `background_lower`: the resulting lower bound on `E[f² A ∑_i Δb(x_i)]`.
Route deviation: the source bounds the first one-body term by `C√(N E(f))`; here the pointwise
AM–GM form `2|f D_v f| ≤ N A²L² f² + |∇f|²` is used (it gives the same final estimates).
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Gradients on the lift -/

lemma inner_gradient_eq (F : (E d) → ℝ) (p u : E d) : ⟪gradient F p, u⟫ = fderiv ℝ F p u := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma norm_gradient_eq (F : (E d) → ℝ) (p : E d) : ‖gradient F p‖ = ‖fderiv ℝ F p‖ := by
  simp [gradient]

lemma norm_gradient_sub (F : (E d) → ℝ) (p q : E d) :
    ‖gradient F p - gradient F q‖ = ‖fderiv ℝ F p - fderiv ℝ F q‖ := by
  simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]

lemma torusRep_torusProj (z : E d) :
    ∃ n : Fin d → ℤ, torusRep d (torusProj d z) = z + WithLp.toLp 2 (fun j => (n j : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_int_of_torusProj_eq (torusProj_torusRep d (torusProj d z))
  exact ⟨n, by ext j; simp only [PiLp.add_apply, PiLp.toLp_apply]; linarith [hn j]⟩

lemma fderiv_lift_torusRep (b : UnitAddTorus (Fin d) → ℝ) (z : E d) :
    fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (torusProj d z)) =
      fderiv ℝ (fun z => b (torusProj d z)) z := by
  obtain ⟨n, hn⟩ := torusRep_torusProj z
  rw [hn]
  exact fderiv_periodic (fun y => lift_periodic b n y) z

lemma gradient_lift_shift (b : UnitAddTorus (Fin d) → ℝ) (z : E d) (n : Fin d → ℤ) :
    gradient (fun z => b (torusProj d z)) (z + WithLp.toLp 2 (fun j => (n j : ℝ))) =
      gradient (fun z => b (torusProj d z)) z := by
  unfold gradient
  rw [fderiv_periodic (fun y => lift_periodic b n y) z]

/-- The torus field `A ∇b` (gradient of the lift, read at the representative). -/
noncomputable def gradField (A : ℝ) (b : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    E d :=
  A • gradient (fun z => b (torusProj d z)) (torusRep d x)

lemma gradField_lift (A : ℝ) (b : UnitAddTorus (Fin d) → ℝ) (z : E d) :
    gradField A b (torusProj d z) = A • gradient (fun z => b (torusProj d z)) z := by
  unfold gradField gradient
  rw [fderiv_lift_torusRep]

lemma contDiff_gradField_lift (A : ℝ) {b : UnitAddTorus (Fin d) → ℝ}
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z))) :
    ContDiff ℝ 1 (fun z => gradField A b (torusProj d z)) := by
  have e : (fun z => gradField A b (torusProj d z)) =
      fun z => A • (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ (fun z => b (torusProj d z)) z) :=
    funext fun z => gradField_lift A b z
  rw [e]
  exact ((InnerProductSpace.toDual ℝ (E d)).symm.contDiff.comp
    (hb.fderiv_right (m := 1) (by norm_cast))).const_smul A

/-- Laplacian of a smooth lift. -/
lemma torusDiv_gradField (A : ℝ) {b : UnitAddTorus (Fin d) → ℝ}
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z))) (x : UnitAddTorus (Fin d)) :
    torusDiv (gradField A b) x = A * lapl (fun z => b (torusProj d z)) (torusRep d x) := by
  set B : (E d) → ℝ := fun z => b (torusProj d z)
  unfold torusDiv lapl
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : (fun z => gradField A b (torusProj d z) j) =
      fun z => A * fderiv ℝ B z (EuclideanSpace.single j 1) := funext fun z => by
    rw [gradField_lift, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq]
  rw [e]
  have hD : DifferentiableAt ℝ (fderiv ℝ B) (torusRep d x) :=
    (hb.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) _
  have h := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ))
    (torusRep d x))).const_mul A
  rw [h.fderiv]
  simp

/-! ### `eq:score-oneibp` -/

/-- **eq:score-oneibp.**  For `v = A∇b_ℓ`:
`E_P[f² A ∑_i Δb_ℓ(x_i)] = -2 E_P[f D_v f] + E_P[f² D_v U]`, all three integrands integrable. -/
theorem score_oneibp (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 1 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (bl : UnitAddTorus (Fin d) → ℝ) (hbl : ContDiff ℝ ∞ (fun z => bl (torusProj d z))) (A : ℝ)
    (f : Configuration d N → ℝ) (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    let v := gradField A bl
    Integrable (fun X => f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z))
      (torusRep d (X i)))) P ∧
    Integrable (fun X => f X * commonDeriv v f X) P ∧
    Integrable (fun X => f X ^ 2 * commonDeriv v U X) P ∧
    ∫ X, f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z)) (torusRep d (X i))) ∂P =
      -2 * ∫ X, f X * commonDeriv v f X ∂P + ∫ X, f X ^ 2 * commonDeriv v U X ∂P := by
  intro P U v
  have hv := contDiff_gradField_lift A hbl
  have hf2 : ContDiff ℝ 1 (fun y => (fun X => f X ^ 2) (ConfigurationLift d N y)) := hf.pow 2
  obtain ⟨i1, i2, i3, heq⟩ := torus_ibp_first (N := N) hd hs hsd ha hβ q hq hq0
    (fun X => f X ^ 2) hf2 (commonField v) (contDiff_commonField_lift hv)
  have hdiv : ∀ X : Configuration d N, ∑ k, CoordinateGradient (fun X => commonField v X k) X k =
      A * ∑ i, lapl (fun z => bl (torusProj d z)) (torusRep d (X i)) := fun X => by
    rw [(commonDeformation (N := N) v (hv.differentiable one_ne_zero)).2 X, commonDiv, mul_sum]
    exact sum_congr rfl fun i _ => torusDiv_gradField A hbl _
  have hsq : ∀ X, inner ℝ (CoordinateGradient (fun X => f X ^ 2) X) (commonField v X) =
      2 * (f X * commonDeriv v f X) := fun X => commonDeriv_sq (hf.differentiable one_ne_zero) v X
  simp only [hdiv, hsq] at i1 i2 i3 heq
  have i1' : Integrable (fun X => f X * commonDeriv v f X) P := by
    have := i1.const_mul (1 / 2)
    refine this.congr (ae_of_all _ fun X => ?_)
    simp only; ring
  refine ⟨i2, i1', i3, ?_⟩
  rw [integral_const_mul] at heq
  have hsplit : ∫ X, f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z)) (torusRep d (X i)) -
      inner ℝ (CoordinateGradient U X) (commonField v X)) ∂P =
      ∫ X, f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z)) (torusRep d (X i))) ∂P -
        ∫ X, f X ^ 2 * commonDeriv v U X ∂P := by
    have hs : ∫ X, (f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z)) (torusRep d (X i))) -
        f X ^ 2 * commonDeriv v U X) ∂P =
        ∫ X, f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z)) (torusRep d (X i))) ∂P -
          ∫ X, f X ^ 2 * commonDeriv v U X ∂P := integral_sub i2 i3
    rw [← hs]
    congr 1; funext X; simp only [commonDeriv]; ring
  rw [hsplit] at heq
  linarith

/-! ### Pointwise bounds -/

lemma two_abs_mul_commonDeriv_le (f : Configuration d N → ℝ) (v : UnitAddTorus (Fin d) → E d)
    {K : ℝ} (hK : ∀ x, ‖v x‖ ≤ K) (X : Configuration d N) :
    2 * |f X * commonDeriv v f X| ≤ N * K ^ 2 * f X ^ 2 + ‖CoordinateGradient f X‖ ^ 2 := by
  have hV : ‖commonField v X‖ ^ 2 ≤ N * K ^ 2 := by
    rw [norm_sq_commonField]
    calc ∑ i, ‖v (X i)‖ ^ 2 ≤ ∑ _i : Fin N, K ^ 2 :=
          sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hK _) 2
      _ = N * K ^ 2 := by simp
  have hD : |commonDeriv v f X| ≤ ‖CoordinateGradient f X‖ * ‖commonField v X‖ :=
    abs_real_inner_le_norm _ _
  rw [abs_mul]
  have h0 : 0 ≤ |f X| := abs_nonneg _
  have h1 : 2 * (|f X| * |commonDeriv v f X|) ≤
      2 * (|f X| * (‖CoordinateGradient f X‖ * ‖commonField v X‖)) := by gcongr
  have h2 : 2 * (|f X| * (‖CoordinateGradient f X‖ * ‖commonField v X‖)) ≤
      f X ^ 2 * ‖commonField v X‖ ^ 2 + ‖CoordinateGradient f X‖ ^ 2 := by
    nlinarith [sq_nonneg (|f X| * ‖commonField v X‖ - ‖CoordinateGradient f X‖), sq_abs (f X)]
  have h3 : f X ^ 2 * ‖commonField v X‖ ^ 2 ≤ f X ^ 2 * (N * K ^ 2) :=
    mul_le_mul_of_nonneg_left hV (sq_nonneg _)
  nlinarith

/-- `⟨z, ∇B(w+z) - ∇B(w)⟩ ≤ κ|z|²` when `D²B ≤ κ` (mean value theorem). -/
lemma inner_gradient_sub_le {B : (E d) → ℝ} (hB : ContDiff ℝ ∞ B) {κ : ℝ}
    (hκ : ∀ p u, fderiv ℝ (fderiv ℝ B) p u u ≤ κ * ‖u‖ ^ 2) (w z : E d) :
    ⟪z, gradient B (w + z) - gradient B w⟫ ≤ κ * ‖z‖ ^ 2 := by
  rw [inner_sub_right, real_inner_comm, inner_gradient_eq, real_inner_comm, inner_gradient_eq]
  have hD : Differentiable ℝ (fderiv ℝ B) :=
    (hB.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  set φ : ℝ → ℝ := fun τ => fderiv ℝ B (w + τ • z) z
  have hφ : ∀ τ, HasDerivAt φ (fderiv ℝ (fderiv ℝ B) (w + τ • z) z z) τ := fun τ => by
    have hl : HasDerivAt (fun τ : ℝ => w + τ • z) z τ := by
      simpa using ((hasDerivAt_id τ).smul_const z).const_add w
    have h1 := (hD (w + τ • z)).hasFDerivAt.comp_hasDerivAt τ hl
    have h2 := h1.clm_apply (hasDerivAt_const τ z)
    simpa using h2
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope φ
    (fun τ => fderiv ℝ (fderiv ℝ B) (w + τ • z) z z) zero_lt_one
    (fun τ _ => (hφ τ).continuousAt.continuousWithinAt) (fun τ _ => hφ τ)
  have e1 : φ 1 = fderiv ℝ B (w + z) z := by simp [φ]
  have e0 : φ 0 = fderiv ℝ B w z := by simp [φ]
  rw [sub_zero, div_one, e1, e0] at hc
  rw [← hc]
  exact hκ _ _

/-- **sec:pair#b2-pair-source** (pointwise, on the shortest-lift cell): if `|∇b₂| ≤ L` and
`D²b₂ ≤ κ`, then `∇g(z)·(∇b₂(w+z) - ∇b₂(w)) ≥ -C(1 + |z|^{-s})`, `C = C(d,s,a,κ,L)`. -/
theorem b2_pair_source (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (κ L : ℝ) (hL : 0 ≤ L) :
    ∃ C, 0 ≤ C ∧ ∀ B : (E d) → ℝ, ContDiff ℝ ∞ B → (∀ p, ‖fderiv ℝ B p‖ ≤ L) →
      (∀ p u, fderiv ℝ (fderiv ℝ B) p u u ≤ κ * ‖u‖ ^ 2) →
      ∀ w z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
        -(C * (1 + ‖z‖ ^ (-s))) ≤
          fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
            (gradient B (w + z) - gradient B w) := by
  set G : (E d) → ℝ := fun y => RieszKernel d s a 0 (torusProj d y)
  obtain ⟨c₀, hc₀, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs0 hsd ha
  have hG := contDiffOn_kernel_nearCell (d := d) (s := s) (a := a) hsd
  obtain ⟨M, hM⟩ := far_bound (F := fun y => ‖fderiv ℝ G y‖)
    (hG.continuousOn_fderiv_of_isOpen isOpen_nearCell (by simp)).norm
  refine ⟨c₀ * s * |κ| + 2 * L * C₀ + 2 * L * |M|, by positivity, ?_⟩
  intro B hB hBL hκ w z hz hc
  set Δ := gradient B (w + z) - gradient B w
  have hΔ : ‖Δ‖ ≤ 2 * L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_gradient_eq, norm_gradient_eq]; linarith [hBL (w + z), hBL w]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrs : 0 < ‖z‖ ^ (-s) := Real.rpow_pos_of_pos hr _
  have hx : 0 ≤ c₀ * s * |κ| * ‖z‖ ^ (-s) := by positivity
  by_cases hnear : ‖z‖ < 1 / 2
  · have hK2 := (hloc z hr hnear).2.1
    set cc := c₀ * s * ‖z‖ ^ (-s - 2)
    have hcc : 0 ≤ cc := by positivity
    have hsplit : fderiv ℝ G z Δ = (fderiv ℝ G z + cc • innerSL ℝ z) Δ - cc * ⟪z, Δ⟫ := by
      simp [ContinuousLinearMap.add_apply, innerSL_apply_apply]
    have h1 : -(C₀ * (2 * L)) ≤ (fderiv ℝ G z + cc • innerSL ℝ z) Δ := by
      have := ((fderiv ℝ G z + cc • innerSL ℝ z).le_opNorm Δ)
      have h' := neg_abs_le ((fderiv ℝ G z + cc • innerSL ℝ z) Δ)
      rw [← Real.norm_eq_abs] at h'
      have : ‖fderiv ℝ G z + cc • innerSL ℝ z‖ * ‖Δ‖ ≤ C₀ * (2 * L) :=
        mul_le_mul hK2 hΔ (norm_nonneg _) hC₀
      linarith
    have h2 : cc * ⟪z, Δ⟫ ≤ c₀ * s * |κ| * ‖z‖ ^ (-s) := by
      have hin := inner_gradient_sub_le hB hκ w z
      have hcr : cc * ‖z‖ ^ 2 = c₀ * s * ‖z‖ ^ (-s) := by
        simp only [cc]
        rw [mul_assoc, show ‖z‖ ^ (-s - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-s) by
          rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring]
      calc cc * ⟪z, Δ⟫ ≤ cc * (κ * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hin hcc
        _ ≤ cc * (|κ| * ‖z‖ ^ 2) := by gcongr; exact le_abs_self κ
        _ = c₀ * s * |κ| * ‖z‖ ^ (-s) := by rw [← mul_assoc, mul_comm cc, mul_assoc, hcr]; ring
    rw [hsplit]
    have e1 : 0 ≤ 2 * L * C₀ * ‖z‖ ^ (-s) := by positivity
    have e2 : 0 ≤ 2 * L * |M| * ‖z‖ ^ (-s) := by positivity
    have e3 : 0 ≤ c₀ * s * |κ| := by positivity
    have e4 : 0 ≤ 2 * L * |M| := by positivity
    have key : (c₀ * s * |κ| + 2 * L * C₀ + 2 * L * |M|) * (1 + ‖z‖ ^ (-s)) -
        (C₀ * (2 * L) + c₀ * s * |κ| * ‖z‖ ^ (-s)) =
        c₀ * s * |κ| + 2 * L * |M| + 2 * L * C₀ * ‖z‖ ^ (-s) + 2 * L * |M| * ‖z‖ ^ (-s) := by
      ring
    linarith
  · push Not at hnear
    have hfar := hM z hnear hc
    rw [abs_of_nonneg (norm_nonneg _)] at hfar
    have := (fderiv ℝ G z).le_opNorm Δ
    have h' := neg_abs_le (fderiv ℝ G z Δ)
    rw [← Real.norm_eq_abs] at h'
    have : ‖fderiv ℝ G z‖ * ‖Δ‖ ≤ |M| * (2 * L) :=
      mul_le_mul (hfar.trans (le_abs_self M)) hΔ (norm_nonneg _) (abs_nonneg _)
    have e1 : 0 ≤ 2 * L * C₀ * (1 + ‖z‖ ^ (-s)) := by positivity
    have e2 : 0 ≤ 2 * L * |M| * ‖z‖ ^ (-s) := by positivity
    have e3 : 0 ≤ c₀ * s * |κ| * (1 + ‖z‖ ^ (-s)) := by positivity
    have key : (c₀ * s * |κ| + 2 * L * C₀ + 2 * L * |M|) * (1 + ‖z‖ ^ (-s)) - |M| * (2 * L) =
        c₀ * s * |κ| * (1 + ‖z‖ ^ (-s)) + 2 * L * C₀ * (1 + ‖z‖ ^ (-s)) +
          2 * L * |M| * ‖z‖ ^ (-s) := by ring
    linarith

/-- **sec:pair#b3-pair-source** (pointwise, on the cell): if `|∇b₃| ≤ L` and, for `α > 0`,
`[∇b₃]_{C^{0,α}} ≤ L`, then `|∇g(z)·(∇b₃(w+z) - ∇b₃(w))| ≤ C |z|^{-(s+1-α)}`. -/
theorem b3_pair_source (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {α : ℝ} (hα0 : 0 ≤ α) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C, 0 ≤ C ∧ ∀ B : (E d) → ℝ, (∀ p, ‖fderiv ℝ B p‖ ≤ L) →
      (0 < α → ∀ p p', ‖fderiv ℝ B p - fderiv ℝ B p'‖ ≤ L * ‖p - p'‖ ^ α) →
      ∀ w z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
        |fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
            (gradient B (w + z) - gradient B w)| ≤ C * ‖z‖ ^ (-(s + 1 - α)) := by
  obtain ⟨C1, hC1, h1⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  refine ⟨C1 * (2 * L), by positivity, fun B hBL hHol w z hz hc => ?_⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hΔ : ‖gradient B (w + z) - gradient B w‖ ≤ 2 * L * ‖z‖ ^ α := by
    rcases hα0.lt_or_eq with hα | hα
    · rw [norm_gradient_sub]
      have := hHol hα (w + z) w
      rw [add_sub_cancel_left] at this
      have h0 : 0 ≤ L * ‖z‖ ^ α := by positivity
      linarith
    · subst hα
      rw [Real.rpow_zero, mul_one]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_gradient_eq, norm_gradient_eq]; linarith [hBL (w + z), hBL w]
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ _ z).le_opNorm _).trans ?_
  calc _ ≤ C1 * ‖z‖ ^ (-(s + 1)) * (2 * L * ‖z‖ ^ α) :=
        mul_le_mul (h1 z hz hc) hΔ (norm_nonneg _) (by positivity)
    _ = C1 * (2 * L) * ‖z‖ ^ (-(s + 1 - α)) := by
        rw [show -(s + 1 - α) = -(s + 1) + α by ring, Real.rpow_add hr]; ring

/-! ### Integrability helpers -/

lemma integrable_pairSum {P : Measure (Configuration d N)}
    {F : Fin N → Fin N → Configuration d N → ℝ} (hF : ∀ i j, i < j → Integrable (F i j) P) :
    Integrable (fun X => ∑ i, ∑ j, if i < j then F i j X else 0) P := by
  refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [h, if_true]; exact hF i j h
  · simp only [h, if_false]; exact integrable_zero _ _ _

lemma integrable_sq_mul {P : Measure (Configuration d N)} {f g : Configuration d N → ℝ}
    (hfm : Measurable f) {Cf : ℝ} (hf : ∀ X, |f X| ≤ Cf) (hg : Integrable g P) :
    Integrable (fun X => f X ^ 2 * g X) P :=
  hg.bdd_mul (c := Cf ^ 2) (hfm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf X) 2)

/-- The pair-power sum `∑_{i<j} (c₁ + ρ_{ij}^{-p})` is Gibbs integrable for `p < d`. -/
lemma integrable_pairPow (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ} (hqQ : ∀ x, q x ≤ Q) {p : ℝ} (hp : p < d) (c₁ : ℝ) :
    Integrable (fun X : Configuration d N => ∑ i, ∑ j,
      if i < j then c₁ + torusDist (X i) (X j) ^ (-p) else 0)
      (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  haveI := isFiniteMeasure_canonicalLaw (N := N) hd hs hsd ha hβ hq0 hqQ
  exact integrable_pairSum fun i j hij => (integrable_const c₁).add
    (integrable_torusDist_rpow hd hs hsd ha hβ hqm hq0 hqQ hp hij.ne)

lemma ae_not_collision_canonical (hd : 1 ≤ d) (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) :
    ∀ᵐ X ∂(CanonicalLaw (N := N) g q β), X ∉ CollisionSet d N := by
  have h := canonicalLaw_collisionSet (N := N) hd g q β
  rw [ae_iff]
  simpa using h

end RieszPoincare.Providers.TorusPair
