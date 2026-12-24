module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Defs

/-!
# The selection cutoff

`θ(x) = sin²(π/2 · s(x))` with `s` the smooth transition from `1/2` to `1 - e⁻¹`: then
`θ'² = 4 g'² θ (1 - θ)` with `g = π s / 2`, so `θ'² ≤ Cθ θ (1 - θ)` (`exists_isSelCutoff`).
Consequences of `IsSelCutoff` used later: `0 ≤ θ ≤ 1`, a bound on `θ'`, the Lipschitz property,
and the support facts.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff NNReal

namespace UniformLSI.Lib.SelSeeds

noncomputable section

/-- The width of the transition band. -/
def cutW : ℝ := 1 - Real.exp (-1) - 1 / 2

/-- `1 - e⁻¹ - 1/2 > 0`. -/
theorem cutW_pos : 0 < cutW := by
  unfold cutW
  have h := Real.exp_one_gt_d9
  have h1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h2 : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num
    linarith
  linarith

/-- The phase `g(x) = π/2 · s((x - 1/2)/w)`. -/
def cutG (x : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition ((x - 1 / 2) / cutW)

/-- The selection cutoff `θ = sin² ∘ g`. -/
def selCut (x : ℝ) : ℝ := Real.sin (cutG x) ^ 2

theorem contDiff_cutG : ContDiff ℝ ∞ cutG :=
  contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem contDiff_selCut : ContDiff ℝ ∞ selCut :=
  (Real.contDiff_sin.comp contDiff_cutG).pow 2

theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)

theorem deriv_smoothTransition_of_lt_zero {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    eventually_of_mem (isOpen_Iio.mem_nhds ht) fun u hu =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
  rw [h.deriv_eq, deriv_const]

theorem deriv_smoothTransition_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu =>
      Real.smoothTransition.one_of_one_le (le_of_lt hu)
  rw [h.deriv_eq, deriv_const]

theorem exists_bound_deriv_smoothTransition :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_smoothTransition.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases h1 : t < 0
  · rw [deriv_smoothTransition_of_lt_zero h1, abs_zero]; exact le_max_right _ _
  by_cases h2 : 1 < t
  · rw [deriv_smoothTransition_of_one_lt h2, abs_zero]; exact le_max_right _ _
  push Not at h1 h2
  have := hC t ⟨h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem hasDerivAt_cutG (x : ℝ) :
    HasDerivAt cutG (Real.pi / 2 *
      (deriv Real.smoothTransition ((x - 1 / 2) / cutW) * (1 / cutW))) x := by
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((x - 1 / 2) / cutW)) ((x - 1 / 2) / cutW) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
  have ha : HasDerivAt (fun x : ℝ => (x - 1 / 2) / cutW) (1 / cutW) x := by
    have := ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).div_const cutW
    simpa using this
  exact (hs.comp x ha).const_mul (Real.pi / 2)

theorem deriv_selCut (x : ℝ) :
    deriv selCut x = 2 * Real.sin (cutG x) * (Real.cos (cutG x) *
      (Real.pi / 2 * (deriv Real.smoothTransition ((x - 1 / 2) / cutW) * (1 / cutW)))) := by
  have h := ((hasDerivAt_cutG x).sin).pow 2
  have h2 : HasDerivAt (fun x => Real.sin (cutG x) ^ 2) _ x := h
  show deriv (fun x => Real.sin (cutG x) ^ 2) x = _
  rw [h2.deriv]
  push_cast
  ring

theorem selCut_mono : Monotone selCut := by
  intro x y hxy
  have hw := cutW_pos
  have hs : Real.smoothTransition ((x - 1 / 2) / cutW) ≤
      Real.smoothTransition ((y - 1 / 2) / cutW) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hw.le)
  have hx0 := Real.smoothTransition.nonneg ((x - 1 / 2) / cutW)
  have hy1 := Real.smoothTransition.le_one ((y - 1 / 2) / cutW)
  have hpi := Real.pi_pos
  have hgx : 0 ≤ cutG x := mul_nonneg (by positivity) hx0
  have hgxy : cutG x ≤ cutG y := mul_le_mul_of_nonneg_left hs (by positivity)
  have hgy : cutG y ≤ Real.pi / 2 := by
    unfold cutG; nlinarith
  have hsin : Real.sin (cutG x) ≤ Real.sin (cutG y) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hgy hgxy
  have hsin0 : 0 ≤ Real.sin (cutG x) := Real.sin_nonneg_of_nonneg_of_le_pi hgx (by linarith)
  exact pow_le_pow_left₀ hsin0 hsin 2

theorem selCut_of_le {x : ℝ} (hx : x ≤ 1 / 2) : selCut x = 0 := by
  have hw := cutW_pos
  have : Real.smoothTransition ((x - 1 / 2) / cutW) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
  rw [selCut, cutG, this]; simp

theorem selCut_of_ge {x : ℝ} (hx : 1 - Real.exp (-1) ≤ x) : selCut x = 1 := by
  have hw := cutW_pos
  have h1 : 1 ≤ (x - 1 / 2) / cutW := by
    rw [le_div_iff₀ hw]; unfold cutW; linarith
  have : Real.smoothTransition ((x - 1 / 2) / cutW) = 1 :=
    Real.smoothTransition.one_of_one_le h1
  rw [selCut, cutG, this]; simp

/-- **The selection cutoff exists.** -/
theorem exists_isSelCutoff : ∃ θ : ℝ → ℝ, ∃ Cθ : ℝ, 0 ≤ Cθ ∧ IsSelCutoff θ Cθ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  have hw := cutW_pos
  refine ⟨selCut, 4 * (Real.pi / 2 * (C * (1 / cutW))) ^ 2, by positivity,
    contDiff_selCut, selCut_mono, fun x hx => selCut_of_le hx, fun x hx => selCut_of_ge hx,
    fun x => ?_⟩
  rw [deriv_selCut]
  set g' := Real.pi / 2 * (deriv Real.smoothTransition ((x - 1 / 2) / cutW) * (1 / cutW))
    with hg'
  have hg'b : g' ^ 2 ≤ (Real.pi / 2 * (C * (1 / cutW))) ^ 2 := by
    have h1 : |g'| ≤ Real.pi / 2 * (C * (1 / cutW)) := by
      rw [hg', abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / cutW)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC _) (by positivity))
        (by positivity)
    have := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
    simpa using this
  have hsc := Real.sin_sq_add_cos_sq (cutG x)
  have e : selCut x * (1 - selCut x) = Real.sin (cutG x) ^ 2 * Real.cos (cutG x) ^ 2 := by
    unfold selCut
    rw [show 1 - Real.sin (cutG x) ^ 2 = Real.cos (cutG x) ^ 2 by linarith]
  rw [e]
  have hsc0 : 0 ≤ Real.sin (cutG x) ^ 2 * Real.cos (cutG x) ^ 2 := by positivity
  calc (2 * Real.sin (cutG x) * (Real.cos (cutG x) * g')) ^ 2
      = 4 * g' ^ 2 * (Real.sin (cutG x) ^ 2 * Real.cos (cutG x) ^ 2) := by ring
    _ ≤ 4 * (Real.pi / 2 * (C * (1 / cutW))) ^ 2 *
        (Real.sin (cutG x) ^ 2 * Real.cos (cutG x) ^ 2) := by
        gcongr

/-! ### Consequences of `IsSelCutoff` -/

section Props

variable {θ : ℝ → ℝ} {Cθ : ℝ}

theorem IsSelCutoff.nonneg (hθ : IsSelCutoff θ Cθ) (x : ℝ) : 0 ≤ θ x := by
  have h := hθ.2.1 (min_le_left x (1 / 2))
  rw [hθ.2.2.1 _ (min_le_right x (1 / 2))] at h
  exact h

theorem IsSelCutoff.le_one (hθ : IsSelCutoff θ Cθ) (x : ℝ) : θ x ≤ 1 := by
  have h := hθ.2.1 (le_max_left x (1 - Real.exp (-1)))
  rw [hθ.2.2.2.1 _ (le_max_right x _)] at h
  exact h

theorem IsSelCutoff.differentiable (hθ : IsSelCutoff θ Cθ) : Differentiable ℝ θ :=
  hθ.1.differentiable (by simp)

theorem IsSelCutoff.half_lt (hθ : IsSelCutoff θ Cθ) {x : ℝ} (h : 0 < θ x) : 1 / 2 < x := by
  by_contra hx
  push Not at hx
  rw [hθ.2.2.1 x hx] at h
  exact lt_irrefl _ h

theorem IsSelCutoff.mul_one_sub_nonneg (hθ : IsSelCutoff θ Cθ) (x : ℝ) :
    0 ≤ θ x * (1 - θ x) :=
  mul_nonneg (hθ.nonneg x) (sub_nonneg.2 (hθ.le_one x))

theorem mul_one_sub_le_quarter (t : ℝ) : t * (1 - t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

theorem IsSelCutoff.deriv_sq_le (hθ : IsSelCutoff θ Cθ) (x : ℝ) :
    deriv θ x ^ 2 ≤ max Cθ 0 / 4 := by
  have h := hθ.2.2.2.2 x
  have h0 := hθ.mul_one_sub_nonneg x
  have h1 := mul_one_sub_le_quarter (θ x)
  calc deriv θ x ^ 2 ≤ Cθ * (θ x * (1 - θ x)) := h
    _ ≤ max Cθ 0 * (θ x * (1 - θ x)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max Cθ 0 * (1 / 4) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max Cθ 0 / 4 := by ring

/-- `|θ'| ≤ Lθ`. -/
theorem IsSelCutoff.abs_deriv_le (hθ : IsSelCutoff θ Cθ) (x : ℝ) :
    |deriv θ x| ≤ Real.sqrt (max Cθ 0 / 4) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hθ.deriv_sq_le x)

theorem IsSelCutoff.lipschitz (hθ : IsSelCutoff θ Cθ) :
    LipschitzWith (Real.toNNReal (Real.sqrt (max Cθ 0 / 4))) θ := by
  refine lipschitzWith_of_nnnorm_deriv_le hθ.differentiable fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact hθ.abs_deriv_le x

/-- Where `θ'` does not vanish, `θ (1 - θ) > 0`. -/
theorem IsSelCutoff.pos_of_deriv_ne (hθ : IsSelCutoff θ Cθ) {x : ℝ} (h : deriv θ x ≠ 0) :
    0 < θ x * (1 - θ x) := by
  rcases (hθ.mul_one_sub_nonneg x).lt_or_eq with h1 | h1
  · exact h1
  · have h2 := hθ.2.2.2.2 x
    rw [← h1, mul_zero] at h2
    exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h2 (sq_nonneg _))) h

/-- `θ'² / (θ (1 - θ)) ≤ Cθ` (zero denominators give zero). -/
theorem IsSelCutoff.deriv_sq_div_le (hθ : IsSelCutoff θ Cθ) (x : ℝ) :
    deriv θ x ^ 2 / (θ x * (1 - θ x)) ≤ max Cθ 0 := by
  rcases (hθ.mul_one_sub_nonneg x).lt_or_eq with h1 | h1
  · rw [div_le_iff₀ h1]
    exact (hθ.2.2.2.2 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1.le)
  · rw [← h1, div_zero]; exact le_max_right _ _

end Props

end

end UniformLSI.Lib.SelSeeds

end
