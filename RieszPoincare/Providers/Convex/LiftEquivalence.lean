module

public import RieszPoincare.Providers.Convex.SecondDifference

@[expose] public section

set_option autoImplicit false

/-!
# Convex lift ⇔ distributional semiconvexity (graph node `eq:semiconvex#lift-equivalence`)

Source: main L122–L131 ("Equivalently").  For continuous `b` on `𝕋^d` and real `κ`,
`x ↦ b(x mod ℤ^d) + κ|x|²/2` is convex on `ℝ^d` iff `D²b ≥ -κ I` in distributions (tested on the
periodic lift against nonnegative `C_c^∞` functions, in every direction `ξ`).

Proof route (deviation from the mollification sketch): both sides are equivalent to the
pointwise second-difference inequality `f(x-w) - 2f(x) + f(x+w) ≥ -κ|w|²`.
* convex ⇔ second differences: midpoint inequality, and conversely a continuous function with
  nonnegative second differences is convex (a maximum-principle argument on segments).
* distributional ⇔ second differences: the tent identity of `SecondDifference` writes
  `∫ f Δ_w φ` as the tent average of `∫ f(x) ∂²_w φ(x + t w) dx`; averaging the hypothesis
  over translates gives `⇒`, and letting `w = h v`, `h → 0` gives `⇐`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace RieszPoincare.Providers.Convex

/-! ### One-dimensional maximum principle -/

/-- A continuous function on `ℝ` with nonnegative second differences lies below its chords. -/
theorem le_chord_of_secondDiff {u : ℝ → ℝ} (hu : Continuous u)
    (h : ∀ t s, 2 * u t ≤ u (t + s) + u (t - s)) {a b : ℝ} (hab : a < b) {t : ℝ}
    (ht : t ∈ Icc a b) : u t ≤ u a + (t - a) / (b - a) * (u b - u a) := by
  set w : ℝ → ℝ := fun t => u t - (u a + (t - a) / (b - a) * (u b - u a)) with hw_def
  have hw : Continuous w := by
    have : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    fun_prop
  have hwa : w a = 0 := by simp [w]
  have hwb : w b = 0 := by
    have : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    simp only [w]; field_simp; ring
  have hw2 : ∀ c s, 2 * w c ≤ w (c + s) + w (c - s) := by
    intro c s
    have := h c s
    simp only [w]
    have e : (c + s - a) / (b - a) * (u b - u a) + (c - s - a) / (b - a) * (u b - u a) =
        2 * ((c - a) / (b - a) * (u b - u a)) := by ring
    linarith [e]
  by_contra hcon
  have ht0 : 0 < w t := by simp only [w]; linarith [not_le.1 hcon]
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hw.continuousOn
  set M := w m
  set S := Icc a b ∩ w ⁻¹' {M} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hw)
  have hSne : S.Nonempty := ⟨m, hm, rfl⟩
  have hSb : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set c := sInf S
  have hcS : c ∈ S := hSc.csInf_mem hSne hSb
  have hMpos : 0 < M := lt_of_lt_of_le ht0 (hmax ht)
  have hwc : w c = M := hcS.2
  have hca : a < c := lt_of_le_of_ne hcS.1.1 (fun e => by rw [← e, hwa] at hwc; linarith)
  have hcb : c < b := lt_of_le_of_ne hcS.1.2 (fun e => by rw [e, hwb] at hwc; linarith)
  set s := min (c - a) (b - c)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hs1 : s ≤ c - a := min_le_left _ _
  have hs2 : s ≤ b - c := min_le_right _ _
  have hp : c + s ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hmn : c - s ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hle1 : w (c + s) ≤ M := hmax hp
  have hlt2 : w (c - s) < M := by
    refine lt_of_le_of_ne (hmax hmn) fun e => ?_
    have : c ≤ c - s := csInf_le hSb ⟨hmn, e⟩
    linarith
  have := hw2 c s
  linarith

section Euclid

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A continuous function with nonnegative second differences is convex. -/
theorem convexOn_of_secondDiff {g : E → ℝ} (hg : Continuous g)
    (h : ∀ x w, 2 * g x ≤ g (x + w) + g (x - w)) : ConvexOn ℝ univ g := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
  set u : ℝ → ℝ := fun t => g (x + t • (y - x)) with hu_def
  have hu : Continuous u := by fun_prop
  have hu2 : ∀ t s, 2 * u t ≤ u (t + s) + u (t - s) := fun t s => by
    have := h (x + t • (y - x)) (s • (y - x))
    simp only [u, add_smul, sub_smul]
    convert this using 3 <;> abel
  have key := le_chord_of_secondDiff hu hu2 zero_lt_one (t := β) ⟨hβ, by linarith⟩
  simp only [u, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at key
  have hx : α • x + β • y = x + β • (y - x) := by
    rw [show α = 1 - β by linarith, smul_sub, sub_smul, one_smul]; abel
  rw [hx, smul_eq_mul, smul_eq_mul, show α = 1 - β by linarith]
  linarith

/-- The quadratic identity behind `κ/2 |x|²`. -/
theorem norm_sq_secondDiff (x w : E) :
    ‖x + w‖ ^ 2 + ‖x - w‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

/-- Convexity of `f + κ/2 |·|²` ⇔ the pointwise second-difference bound (for continuous `f`). -/
theorem convexOn_iff_secondDiff {f : E → ℝ} (hf : Continuous f) (κ : ℝ) :
    ConvexOn ℝ univ (fun x : E => f x + κ / 2 * ‖x‖ ^ 2) ↔
      ∀ x w : E, -κ * ‖w‖ ^ 2 ≤ f (x - w) - 2 * f x + f (x + w) := by
  constructor
  · intro hc x w
    have := hc.2 (mem_univ (x + w)) (mem_univ (x - w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hx : (1 / 2 : ℝ) • (x + w) + (1 / 2 : ℝ) • (x - w) = x := by
      rw [smul_add, smul_sub]; module
    rw [hx] at this
    simp only [smul_eq_mul] at this
    have e := norm_sq_secondDiff x w
    have e' : κ / 2 * ‖x + w‖ ^ 2 + κ / 2 * ‖x - w‖ ^ 2 = κ * ‖x‖ ^ 2 + κ * ‖w‖ ^ 2 := by
      rw [← mul_add, e]; ring
    linarith
  · intro h
    refine convexOn_of_secondDiff (by fun_prop) fun x w => ?_
    have := h x w
    have e := norm_sq_secondDiff x w
    have e' : κ / 2 * ‖x + w‖ ^ 2 + κ / 2 * ‖x - w‖ ^ 2 = κ * ‖x‖ ^ 2 + κ * ‖w‖ ^ 2 := by
      rw [← mul_add, e]; ring
    linarith

/-! ### Pointwise bounds from integral bounds -/

/-- A continuous function whose pairings with all nonnegative test functions are nonnegative is
nonnegative. -/
theorem nonneg_of_integral_mul_nonneg {c : E → ℝ} (hc : Continuous c)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, c x * φ x) (x₀ : E) : 0 ≤ c x₀ := by
  by_contra hneg
  push Not at hneg
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ y ∈ Metric.ball x₀ r, c y < 0 :=
    Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) x₀ hneg
  let β : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβ := h β β.contDiff β.hasCompactSupport (fun x => β.nonneg)
  have hpos : 0 < ∫ x, -(c x * β x) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀)
      (by have := β.continuous; fun_prop) (β.hasCompactSupport.mul_left.neg) (fun y => ?_) ?_
    · by_cases hy : y ∈ Metric.ball x₀ r
      · have := hball y hy
        have := β.nonneg (x := y)
        simp only [Pi.zero_apply]; nlinarith
      · have : β y = 0 := by
          rw [← Function.notMem_support, β.support_eq]; exact hy
        simp [this]
    · rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]
      simpa using hneg.ne
  rw [integral_neg] at hpos
  linarith

/-! ### Distributional bound ⇔ second differences -/

theorem dir2_comp_add_right {φ : E → ℝ} (w a x : E) :
    dir2 (fun y => φ (y + a)) w x = dir2 φ w (x + a) := by
  unfold dir2
  simp_rw [fderiv_comp_add_right]
  rw [fderiv_comp_add_right (f := fun y => fderiv ℝ φ y w)]

theorem dir2_smul {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (h : ℝ) (v x : E) :
    dir2 φ (h • v) x = h ^ 2 * dir2 φ v x := by
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) x :=
    (contDiff_fderiv_apply hφ v).differentiable (by simp) x
  unfold dir2
  simp_rw [map_smul, smul_eq_mul]
  rw [fderiv_const_mul hd h]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem hasCompactSupport_comp_add_right {φ : E → ℝ} (hφc : HasCompactSupport φ) (a : E) :
    HasCompactSupport (fun y => φ (y + a)) :=
  hφc.comp_homeomorph (Homeomorph.addRight a)

theorem contDiff_comp_add_right {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : E) :
    ContDiff ℝ ∞ (fun y => φ (y + a)) :=
  hφ.comp (contDiff_id.add contDiff_const)

/-- Distributional bound ⇒ second differences. -/
theorem secondDiff_of_distrib {f : E → ℝ} (hf : Continuous f) {κ : ℝ}
    (H : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : E, -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ)
    (x w : E) : -κ * ‖w‖ ^ 2 ≤ f (x - w) - 2 * f x + f (x + w) := by
  have hsd : Continuous fun x => f (x - w) - 2 * f x + f (x + w) := by fun_prop
  have key := nonneg_of_integral_mul_nonneg (c := fun x => f (x - w) - 2 * f x + f (x + w)
    + κ * ‖w‖ ^ 2) (by fun_prop) (fun φ hφ hφc hφ0 => ?_) x
  · beta_reduce at key; linarith
  -- the averaged hypothesis
  set c0 := -κ * ‖w‖ ^ 2 * ∫ x, φ x
  set F : ℝ → ℝ := fun t => ∫ x, f x * dir2 φ w (x + t • w) with hF
  have hFc : Continuous F :=
    continuous_integral_mul_comp_add hf (continuous_dir2 hφ w) (hasCompactSupport_dir2 hφc w) w
  have hFge : ∀ t, c0 ≤ F t := by
    intro t
    have := H (fun y => φ (y + t • w)) (contDiff_comp_add_right hφ _)
      (hasCompactSupport_comp_add_right hφc _) (fun y => hφ0 _) w
    rw [integral_add_right_eq_self (fun y => φ y) (t • w)] at this
    show c0 ≤ ∫ x, f x * dir2 φ w (x + t • w)
    simp_rw [← dir2_comp_add_right]
    exact this
  have hint : Integrable fun t => tent t * F t :=
    (continuous_tent.mul hFc).integrable_of_hasCompactSupport hasCompactSupport_tent.mul_right
  have havg : c0 ≤ ∫ t, tent t * F t := by
    calc c0 = ∫ t, tent t * c0 := by rw [integral_mul_const, integral_tent, one_mul]
      _ ≤ ∫ t, tent t * F t :=
        integral_mono (integrable_tent.mul_const c0) hint
          fun t => mul_le_mul_of_nonneg_left (hFge t) (tent_nonneg t)
  rw [← integral_mul_secondDiff hf hφ hφc w,
    integral_mul_secondDiff_comm hf hφ.continuous hφc w] at havg
  have hi1 : Integrable fun x => (f (x - w) - 2 * f x + f (x + w)) * φ x :=
    (hsd.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have hi2 : Integrable fun x => κ * ‖w‖ ^ 2 * φ x :=
    (hφ.continuous.integrable_of_hasCompactSupport hφc).const_mul _
  show 0 ≤ ∫ x, (f (x - w) - 2 * f x + f (x + w) + κ * ‖w‖ ^ 2) * φ x
  rw [show (fun x => (f (x - w) - 2 * f x + f (x + w) + κ * ‖w‖ ^ 2) * φ x) =
      fun x => (f (x - w) - 2 * f x + f (x + w)) * φ x + κ * ‖w‖ ^ 2 * φ x by
    funext x; ring]
  rw [integral_add hi1 hi2, integral_const_mul]
  linarith

/-- Second differences ⇒ distributional bound. -/
theorem distrib_of_secondDiff {f : E → ℝ} (hf : Continuous f) {κ : ℝ}
    (hSD : ∀ x w : E, -κ * ‖w‖ ^ 2 ≤ f (x - w) - 2 * f x + f (x + w))
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (v : E) : -κ * ‖v‖ ^ 2 * ∫ x, φ x ≤ ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ φ y v) x v := by
  set c0 := -κ * ‖v‖ ^ 2 * ∫ x, φ x
  set F : ℝ → ℝ := fun r => ∫ x, f x * dir2 φ v (x + r • v) with hF
  have hFc : Continuous F :=
    continuous_integral_mul_comp_add hf (continuous_dir2 hφ v) (hasCompactSupport_dir2 hφc v) v
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  -- for every `h > 0`, the tent average of `F(t h)` is at least `c0`
  have havg : ∀ h : ℝ, 0 < h → c0 ≤ ∫ t, tent t * F (t * h) := by
    intro h hh
    have e1 := integral_mul_secondDiff hf hφ hφc (h • v)
    rw [integral_mul_secondDiff_comm hf hφ.continuous hφc] at e1
    have e2 : ∀ t : ℝ, ∫ x, f x * dir2 φ (h • v) (x + t • h • v) = h ^ 2 * F (t * h) := by
      intro t
      simp only [F, dir2_smul hφ, smul_smul, ← integral_const_mul]
      congr 1; funext x; ring
    simp_rw [e2] at e1
    have hlow : ∫ x, (-κ * ‖h • v‖ ^ 2) * φ x ≤
        ∫ x, (f (x - h • v) - 2 * f x + f (x + h • v)) * φ x := by
      refine integral_mono (hφi.const_mul _)
        (((by fun_prop : Continuous fun x => f (x - h • v) - 2 * f x + f (x + h • v)).mul
          hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left) fun x => ?_
      exact mul_le_mul_of_nonneg_right (hSD x _) (hφ0 x)
    rw [e1, integral_const_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hlow
    have e3 : ∫ t, tent t * (h ^ 2 * F (t * h)) = h ^ 2 * ∫ t, tent t * F (t * h) := by
      rw [← integral_const_mul]; congr 1; funext t; ring
    rw [e3] at hlow
    have hh2 : 0 < h ^ 2 := by positivity
    have : h ^ 2 * c0 ≤ h ^ 2 * ∫ t, tent t * F (t * h) := by
      simp only [c0]; linarith
    exact le_of_mul_le_mul_left this hh2
  -- let `h → 0`
  have hF0 : F 0 = ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ φ y v) x v := by
    show ∫ x, f x * dir2 φ v (x + (0 : ℝ) • v) = _
    simp only [zero_smul, add_zero, dir2]
  rw [← hF0]
  by_contra hlt
  push Not at hlt
  set ε := (c0 - F 0) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.1 hFc 0 ε hε
  set h := min 1 (δ / 2)
  have hh : 0 < h := lt_min one_pos (half_pos hδ)
  have hbound : ∀ t, tent t * F (t * h) ≤ tent t * (c0 - ε) := by
    intro t
    by_cases ht : |t| ≤ 1
    · refine mul_le_mul_of_nonneg_left ?_ (tent_nonneg t)
      have hd : dist (t * h) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hh]
        calc |t| * h ≤ 1 * h := mul_le_mul_of_nonneg_right ht hh.le
          _ ≤ δ / 2 := by rw [one_mul]; exact min_le_right _ _
          _ < δ := half_lt_self hδ
      have := hδF _ hd
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).2
      simp only [ε] at this ⊢; linarith
    · rw [tent_eq_zero_of_one_le_abs (not_le.1 ht).le]; simp
  have hint : Integrable fun t => tent t * F (t * h) :=
    (continuous_tent.mul (hFc.comp (continuous_id.mul continuous_const))
      ).integrable_of_hasCompactSupport hasCompactSupport_tent.mul_right
  have := integral_mono hint (integrable_tent.mul_const _) hbound
  rw [integral_mul_const, integral_tent, one_mul] at this
  linarith [havg h hh]

/-- General form: for continuous `f` on `ℝ^d`, convexity of `f + κ/2 |·|²` is equivalent to the
distributional bound `D² f ≥ -κ I`. -/
theorem convexOn_iff_distrib {f : E → ℝ} (hf : Continuous f) (κ : ℝ) :
    ConvexOn ℝ univ (fun x : E => f x + κ / 2 * ‖x‖ ^ 2) ↔
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        ∀ ξ : E, -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ := by
  rw [convexOn_iff_secondDiff hf]
  exact ⟨fun h φ hφ hφc hφ0 ξ => distrib_of_secondDiff hf h φ hφ hφc hφ0 ξ,
    fun H x w => secondDiff_of_distrib hf H x w⟩

end Euclid

theorem continuous_torusProj (d : ℕ) : Continuous (RieszPoincareDraft.torusProj d) := by
  unfold RieszPoincareDraft.torusProj
  exact continuous_pi fun j =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- **Node `eq:semiconvex#lift-equivalence`** (source main L122–L131): for continuous `b` on
`𝕋^d`, convexity of `x ↦ b(x mod ℤ^d) + κ/2 ‖x‖²` on `ℝ^d` is equivalent to `D² b ≥ -κ I` in
distributions, tested on the periodic lift in every direction `ξ`. -/
theorem semiconvex_lift_iff (d : ℕ) (b : UnitAddTorus (Fin d) → ℝ) (hb : Continuous b) (κ : ℝ) :
    ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin d) => b (RieszPoincareDraft.torusProj d x) + κ / 2 * ‖x‖ ^ 2) ↔
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ x, 0 ≤ φ x) → ∀ ξ : EuclideanSpace ℝ (Fin d),
          -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤
            ∫ x, b (RieszPoincareDraft.torusProj d x) * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ :=
  convexOn_iff_distrib (f := fun x => b (RieszPoincareDraft.torusProj d x))
    (hb.comp (continuous_torusProj d)) κ

end RieszPoincare.Providers.Convex
