import RieszPoincare.Providers.Rperturb.Interfaces
import RieszPoincare.Providers.WholeMain.Assembly
import RieszPoincare.Providers.WholeMain.MollifiedWells
import RieszPoincare.Providers.WholeMain.SmoothToRough
import RieszPoincare.Providers.WholeMain.Translation

set_option autoImplicit false

/-!
# `cor:Rperturb#mollification-closure` (source L3655–L3664)

`mollificationClosure : MollificationClosureStmt`.  From the smooth-background extension, the
corollary for locally Lipschitz `V₀` (weak Hessian bound, radial bound about `x₀`) and Lipschitz
`w` (Hölder gradient if `α > 0`):

* `V₀` is approximated by the mollifications of `sec:closeeu#mollified-wells`
  (`WholeMain.mollifiedWells`, constants `λ/2, Λ, C'` after translation to `x₀`);
* `w` by `b_ε = η_ε ⋆ w` with the same bumps: `D b_ε = η_ε ⋆ Dw` (a.e. gradient,
  `WholeMain.fderiv_moll_apply`), so `‖Db_ε‖ ≤ L` and the Hölder bound on distances `< 1` is kept
  ("convolution of `b` preserves its gradient and Hölder bounds", L3659–L3660);
* translation to `x₀` (`WholeMain.wholeLawTranslation`);
* the common Gaussian envelope from the quadratic lower bound of the `V₀` approximants
  (`WholeMain.gaussian_envelope`) and `b_ε(x) ≤ b_ε(0) + L|x|` (L3660–L3662);
* fixed `N, β` dominated convergence (`WholeMain.smoothToRoughLimit`, L3662–L3663).

Proof-route note: the source also normalizes additive constants (L3660); here no normalization
is needed since `smoothToRoughLimit` only needs a common lower envelope, and `b_ε(0) → b(0)`.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace RieszPoincare.Providers.Rperturb

open RieszPoincare.Providers.WholeMain

variable {d : ℕ}

/-! ### Mollified backgrounds -/

section Moll

variable (φ : ContDiffBump (0 : OneParticle d))

theorem norm_fderiv_le_of_lipschitzWith {w : OneParticle d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : LipschitzWith L.toNNReal w) (z : OneParticle d) : ‖fderiv ℝ w z‖ ≤ L := by
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hw
  rwa [Real.coe_toNNReal _ hL] at this

theorem abs_fderiv_apply_le {w : OneParticle d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : LipschitzWith L.toNNReal w) (z u : OneParticle d) :
    |fderiv ℝ w z u| ≤ L * ‖u‖ := by
  have := (fderiv ℝ w z).le_opNorm u
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzWith hL hw z)
    (norm_nonneg u))

theorem integrable_normed_mul_fderiv {w : OneParticle d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : LipschitzWith L.toNNReal w) (x u : OneParticle d) :
    Integrable fun t => φ.normed volume t * fderiv ℝ w (x - t) u := by
  refine (integrable_normed_mul φ (F := fun _ => L * ‖u‖) continuous_const).mono'
    ((φ.continuous_normed.measurable.mul ((measurable_fderiv_apply_const ℝ w u).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  have h0 := φ.nonneg_normed (μ := volume) t
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (abs_fderiv_apply_le hL hw _ u) h0

/-- `‖D(η ⋆ w)‖ ≤ L` for `L`-Lipschitz `w`. -/
theorem norm_fderiv_moll_le {w : OneParticle d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : LipschitzWith L.toNNReal w) (x : OneParticle d) :
    ‖fderiv ℝ (moll φ w) x‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun u => ?_
  rw [fderiv_moll_apply φ hw.locallyLipschitz x u]
  calc ‖∫ t, φ.normed volume t * fderiv ℝ w (x - t) u‖
      ≤ ∫ t, φ.normed volume t * (L * ‖u‖) := by
        refine norm_integral_le_of_norm_le
          (integrable_normed_mul φ (F := fun _ => L * ‖u‖) continuous_const)
          (Eventually.of_forall fun t => ?_)
        have h0 := φ.nonneg_normed (μ := volume) t
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_fderiv_apply_le hL hw _ u) h0
    _ = L * ‖u‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The Hölder bound of `Dw` on distances `< 1` passes to `D(η ⋆ w)`. -/
theorem fderiv_moll_holder {w : OneParticle d → ℝ} {L α : ℝ} (hL : 0 ≤ L)
    (hw : LipschitzWith L.toNNReal w)
    (hH : ∀ x y : OneParticle d, dist x y < 1 →
      ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * ‖x - y‖ ^ α)
    (x y : OneParticle d) (hxy : dist x y < 1) :
    ‖fderiv ℝ (moll φ w) x - fderiv ℝ (moll φ w) y‖ ≤ L * ‖x - y‖ ^ α := by
  have hc : 0 ≤ L * ‖x - y‖ ^ α := mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _)
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u => ?_
  rw [ContinuousLinearMap.sub_apply, fderiv_moll_apply φ hw.locallyLipschitz x u,
    fderiv_moll_apply φ hw.locallyLipschitz y u,
    ← integral_sub (integrable_normed_mul_fderiv φ hL hw x u)
      (integrable_normed_mul_fderiv φ hL hw y u)]
  calc ‖∫ t, (φ.normed volume t * fderiv ℝ w (x - t) u -
        φ.normed volume t * fderiv ℝ w (y - t) u)‖
      ≤ ∫ t, φ.normed volume t * (L * ‖x - y‖ ^ α * ‖u‖) := by
        refine norm_integral_le_of_norm_le
          (integrable_normed_mul φ (F := fun _ => L * ‖x - y‖ ^ α * ‖u‖) continuous_const)
          (Eventually.of_forall fun t => ?_)
        have h0 := φ.nonneg_normed (μ := volume) t
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
        refine mul_le_mul_of_nonneg_left ?_ h0
        have hd : dist (x - t) (y - t) < 1 := by rwa [dist_sub_right]
        have h1 := hH (x - t) (y - t) hd
        rw [sub_sub_sub_cancel_right] at h1
        rw [← ContinuousLinearMap.sub_apply]
        exact ((fderiv ℝ w (x - t) - fderiv ℝ w (y - t)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))
    _ = L * ‖x - y‖ ^ α * ‖u‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The mollified background is a smooth background with the same constants. -/
theorem smoothBackground_moll {w : OneParticle d → ℝ} {L α : ℝ} (hL : 0 ≤ L)
    (hw : LipschitzWith L.toNNReal w)
    (hH : 0 < α → Differentiable ℝ w ∧
      ∀ x y, dist x y < 1 → ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * ‖x - y‖ ^ α) :
    SmoothBackground d L α (moll φ w) :=
  ⟨contDiff_moll φ hw.continuous, norm_fderiv_moll_le φ hL hw,
    fun hα => fderiv_moll_holder φ hL hw (hH hα).2⟩

end Moll

/-- Smooth backgrounds are translation invariant. -/
theorem smoothBackground_comp_add {L α : ℝ} {w : OneParticle d → ℝ}
    (hw : SmoothBackground d L α w) (x₀ : OneParticle d) :
    SmoothBackground d L α (fun y => w (y + x₀)) := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hf : ∀ y, fderiv ℝ (fun y => w (y + x₀)) y = fderiv ℝ w (y + x₀) :=
    fun y => fderiv_comp_add_right _
  refine ⟨h1.comp (contDiff_id.add contDiff_const), fun x => by rw [hf]; exact h2 _,
    fun hα x y hxy => ?_⟩
  rw [hf, hf]
  have := h3 hα (x + x₀) (y + x₀) (by rwa [dist_add_right])
  rwa [add_sub_add_right_eq_sub] at this

/-- A smooth background grows at most linearly: `b(x) ≤ b(0) + L|x|`. -/
theorem smoothBackground_le {L α : ℝ} {w : OneParticle d → ℝ} (hw : SmoothBackground d L α w)
    (x : OneParticle d) : w x ≤ w 0 + L * ‖x‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hw.1.differentiable (by simp)).differentiableAt) (fun z _ => hw.2.1 z)
    (Set.mem_univ (0 : OneParticle d)) (Set.mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at h
  linarith [le_abs_self (w x - w 0)]

/-! ### The node -/

/-- **Node `cor:Rperturb#mollification-closure`** (L3655–L3664). -/
theorem mollificationClosure : MollificationClosureStmt := by
  intro hSB d hd s bds B lam Lam C0 L α hs hsd hb hlam hLam hC0 hL hα0 hα1 hsα
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨C', hC'0, hM⟩ := mollifiedWells d lam Lam C0 hlam hLam hC0
  obtain ⟨C, hC0', hSB'⟩ := hSB d s bds B (lam / 2) Lam C' L α
    ⟨⟨hd, hs, hsd, hb, half_pos hlam, hLam, hC'0⟩, hL, hα0, hα1, hsα⟩
  refine ⟨C, hC0', ?_⟩
  intro N hN β hβ0 hβB V₀ w hV₀ x₀ hHess hrad hwL hwH P f hf hfc
  obtain ⟨Vs, hVs, hconv⟩ := hM V₀ hV₀ x₀ hHess hrad
  have hwc : Continuous w := hwL.continuous
  have hcont : ∀ k, Continuous (Vs k) := by
    intro k
    have h : Continuous fun y => Vs k (y + x₀) := (hVs k).1.continuous
    have e : Vs k = fun x => (fun y => Vs k (y + x₀)) (x - x₀) := by
      funext x; simp
    rw [e]; exact h.comp (continuous_id.sub continuous_const)
  have hwsB : ∀ k, SmoothBackground d L α (moll (mollBump k) w) :=
    fun k => smoothBackground_moll (mollBump k) hL hwL hwH
  have hWc : ∀ k, Continuous (fun x => Vs k x - moll (mollBump k) w x) :=
    fun k => (hcont k).sub (hwsB k).1.continuous
  -- the uniform inequality for the smooth approximants (after translation to `x₀`)
  have hk : ∀ k, LawVariance (wholeLaw d N s bds β (fun x => Vs k x - moll (mollBump k) w x)) f ≤
      C * PhysicalEnergy (wholeLaw d N s bds β (fun x => Vs k x - moll (mollBump k) w x)) f := by
    intro k
    obtain ⟨h1, h2⟩ := wholeLawTranslation d N s bds β
      (fun x => Vs k x - moll (mollBump k) w x) x₀ f (hWc k) hf hfc
    rw [← h1, ← h2]
    exact hSB' N hN β hβ0 hβB _
      ⟨fun y => Vs k (y + x₀), fun y => moll (mollBump k) w (y + x₀), hVs k,
        smoothBackground_comp_add (hwsB k) x₀, rfl⟩ _
      (hf.comp (contDiff_id.add contDiff_const))
      (hfc.comp_homeomorph (Homeomorph.addRight (shiftConfig N x₀)))
  -- locally uniform convergence
  have hconvw := tendstoLocallyUniformly_moll (d := d) hwc
  have hconvW : TendstoLocallyUniformly (fun k x => Vs k x - moll (mollBump k) w x)
      (fun x => V₀ x - w x) atTop := hconv.sub hconvw
  -- the common Gaussian envelope
  have hpt : Tendsto (fun k => Vs k x₀) atTop (𝓝 (V₀ x₀)) :=
    (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (Set.mem_univ x₀)
  obtain ⟨c, C₁, hc, henv⟩ := gaussian_envelope (half_pos hlam) hLam hC'0 hVs hpt.bddBelow_range
  have hpt0 : Tendsto (fun k => moll (mollBump k) w 0) atTop (𝓝 (w 0)) :=
    (tendstoLocallyUniformlyOn_univ.2 hconvw).tendsto_at (Set.mem_univ 0)
  obtain ⟨B₁, hB₁⟩ := hpt0.bddAbove_range
  have henvW : ∃ c C₁ : ℝ, 0 < c ∧
      ∀ k x, c * ‖x‖ ^ 2 - C₁ ≤ Vs k x - moll (mollBump k) w x := by
    refine ⟨c / 2, C₁ + B₁ + L ^ 2 / (2 * c), half_pos hc, fun k x => ?_⟩
    have h1 := henv k x
    have h2 := smoothBackground_le (hwsB k) x
    have h3 : moll (mollBump k) w 0 ≤ B₁ := hB₁ ⟨k, rfl⟩
    have h4 : L * ‖x‖ ≤ c / 2 * ‖x‖ ^ 2 + L ^ 2 / (2 * c) := by
      have h5 : 0 ≤ c / 2 * (‖x‖ - L / c) ^ 2 := by positivity
      have e : c / 2 * (‖x‖ - L / c) ^ 2 = c / 2 * ‖x‖ ^ 2 - L * ‖x‖ + L ^ 2 / (2 * c) := by
        field_simp; ring
      linarith
    linarith
  exact smoothToRoughLimit d N s bds β C hd hN hs0 hsd hb hβ0
    (fun k x => Vs k x - moll (mollBump k) w x) (fun x => V₀ x - w x) hWc hconvW henvW
    f hf hfc hk

end RieszPoincare.Providers.Rperturb
