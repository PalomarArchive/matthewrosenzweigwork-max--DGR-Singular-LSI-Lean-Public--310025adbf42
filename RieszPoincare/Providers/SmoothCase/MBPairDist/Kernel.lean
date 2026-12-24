module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.Bump

@[expose] public section

set_option autoImplicit false

/-!
# Kernel facts for the pair-term identification

For `g = RieszKernel d s a 0` and its lift `Gk = g ∘ π` (range `2 ≤ d`, `d - 2 < s < d`, `a > 0`):
* derivatives of periodic lifts only depend on the torus point (`fderiv_lift_eq`), so
  `gradG x = ∇Gk(x̃)` (`gradG_eq_shortLift`);
* `Gk` is `C^∞` at every non-lattice point (`contDiffAt_gk`);
* `|g(x)| ≤ C |x̃|^{-s}` (`abs_g_le`) and `‖DGk(y)‖ ≤ C |(πy)~|^{-s-1}` (`norm_fderiv_gk_le`);
* smooth fields are Lipschitz for the torus distance (`sf_lipschitz`); `shortLift` norms satisfy
  the triangle inequality.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ### Lifts and `shortLift` -/

theorem fderiv_lift_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : UnitAddTorus (Fin d) → Y) {y y' : E d} (h : torusProj d y = torusProj d y') :
    fderiv ℝ (fun z => f (torusProj d z)) y = fderiv ℝ (fun z => f (torusProj d z)) y' := by
  have hfun : (fun z => f (torusProj d (z + (y' - y)))) = fun z => f (torusProj d z) := by
    funext z; rw [torusProj_add, torusProj_sub, h, sub_self, add_zero]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => f (torusProj d z)) (x := y) (y' - y)
  simp only [hfun, add_sub_cancel] at h2
  exact h2

theorem norm_shortLift_add_le (x x' : UnitAddTorus (Fin d)) :
    ‖shortLift d (x + x')‖ ≤ ‖shortLift d x‖ + ‖shortLift d x'‖ :=
  (norm_shortLift_le (z := shortLift d x + shortLift d x')
    (by rw [torusProj_add, torusProj_shortLift, torusProj_shortLift])).trans (norm_add_le _ _)

theorem norm_shortLift_neg (x : UnitAddTorus (Fin d)) :
    ‖shortLift d (-x)‖ = ‖shortLift d x‖ := by
  refine le_antisymm ?_ ?_
  · refine (norm_shortLift_le (z := -shortLift d x) ?_).trans (norm_neg _).le
    rw [torusProj_neg, torusProj_shortLift]
  · refine (norm_shortLift_le (z := -shortLift d (-x)) ?_).trans (norm_neg _).le
    rw [torusProj_neg, torusProj_shortLift, neg_neg]

theorem norm_shortLift_sub_comm (x y : UnitAddTorus (Fin d)) :
    ‖shortLift d (x - y)‖ = ‖shortLift d (y - x)‖ := by
  rw [← norm_shortLift_neg, neg_sub]

theorem norm_shortLift_proj_le (y : E d) : ‖shortLift d (torusProj d y)‖ ≤ ‖y‖ :=
  norm_shortLift_le rfl

theorem shortLift_eq_zero_iff {x : UnitAddTorus (Fin d)} : shortLift d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← torusProj_shortLift (d := d) x, h]
    funext j; simp [torusProj]
  · intro h
    have := norm_shortLift_le (d := d) (x := x) (z := 0) (by rw [h]; funext j; simp [torusProj])
    simpa using this

/-! ### The kernel lift -/

/-- The periodic lift `Gk = g ∘ π` of `g = RieszKernel d s a 0`. -/
noncomputable def Gk (d : ℕ) (s a : ℝ) (y : E d) : ℝ := RieszKernel d s a 0 (torusProj d y)

theorem s_pos {s : ℝ} (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) : 0 < s := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem fderiv_gk_eq {s a : ℝ} {y y' : E d} (h : torusProj d y = torusProj d y') :
    fderiv ℝ (Gk d s a) y = fderiv ℝ (Gk d s a) y' :=
  fderiv_lift_eq (RieszKernel d s a 0) h

theorem gradG_eq_shortLift (s a : ℝ) (x : UnitAddTorus (Fin d)) :
    gradG d s a x = gradient (Gk d s a) (shortLift d x) := by
  unfold gradG gradient
  congr 1
  exact fderiv_gk_eq (by rw [torusProj_torusRep, torusProj_shortLift])

theorem gk_zero (s a : ℝ) : RieszKernel d s a 0 0 = 0 := by
  simp [RieszKernel]

theorem contDiffAt_gk {s a : ℝ} (hsd : s < (d : ℝ)) {y : E d} (hy : torusProj d y ≠ 0) :
    ContDiffAt ℝ ∞ (Gk d s a) y := by
  set c := shortLift d (torusProj d y)
  have hc0 : c ≠ 0 := fun h => hy (shortLift_eq_zero_iff.1 h)
  have hcN : c ∈ nearCell d := cell_mem_nearCell hc0 fun j => abs_shortLift_le _ j
  have hG : ContDiffAt ℝ ∞ (Gk d s a) c :=
    (contDiffOn_kernel_nearCell (s := s) (a := a) hsd).contDiffAt (isOpen_nearCell.mem_nhds hcN)
  have hfun : (fun z => Gk d s a (z + (c - y))) = Gk d s a := by
    funext z
    simp only [Gk]
    rw [torusProj_add, torusProj_sub, torusProj_shortLift, sub_self, add_zero]
  rw [← hfun]
  have : ContDiffAt ℝ ∞ (Gk d s a) (y + (c - y)) := by rwa [add_sub_cancel]
  exact ContDiffAt.comp (g := Gk d s a) (f := fun z : E d => z + (c - y)) y this
    (contDiffAt_id.add contDiffAt_const)

theorem continuousAt_fderiv_gk {s a : ℝ} (hsd : s < (d : ℝ)) {y : E d}
    (hy : torusProj d y ≠ 0) : ContinuousAt (fderiv ℝ (Gk d s a)) y :=
  (contDiffAt_gk hsd hy).continuousAt_fderiv (by simp)

theorem differentiableAt_gk {s a : ℝ} (hsd : s < (d : ℝ)) {y : E d}
    (hy : torusProj d y ≠ 0) : DifferentiableAt ℝ (Gk d s a) y :=
  (contDiffAt_gk hsd hy).differentiableAt (by simp)

theorem norm_fderiv_gk_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) : ∃ C, 0 ≤ C ∧ ∀ y : E d, torusProj d y ≠ 0 →
      ‖fderiv ℝ (Gk d s a) y‖ ≤ C * ‖shortLift d (torusProj d y)‖ ^ (-(s + 1)) := by
  obtain ⟨C, hC, h⟩ := kernel_D1_cell_bound hd (s_pos hd hs) hsd ha
  refine ⟨C, hC, fun y hy => ?_⟩
  set c := shortLift d (torusProj d y)
  have hc0 : c ≠ 0 := fun h => hy (shortLift_eq_zero_iff.1 h)
  rw [fderiv_gk_eq (s := s) (a := a) (y' := c) (by rw [torusProj_shortLift])]
  exact h c hc0 fun j => abs_shortLift_le _ j

theorem abs_g_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) : ∃ C, 0 ≤ C ∧ ∀ x : UnitAddTorus (Fin d),
      |RieszKernel d s a 0 x| ≤ C * ‖shortLift d x‖ ^ (-s) := by
  have hs0 := s_pos hd hs
  obtain ⟨c, hc, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs0 hsd ha
  have hnear : ∀ z : E d, 0 < ‖z‖ → ‖z‖ < 1 / 2 →
      |Gk d s a z| ≤ (c + C₀) * ‖z‖ ^ (-s) := fun z hz hz2 => by
    have h1 := (hloc z hz hz2).1
    have h2 := one_le_rpow_neg_of_lt hz hz2 hs0.le
    have h3 : |Gk d s a z| ≤ c * ‖z‖ ^ (-s) + C₀ := by
      have := abs_sub_abs_le_abs_sub (Gk d s a z) (c * ‖z‖ ^ (-s))
      rw [abs_of_nonneg (by positivity : 0 ≤ c * ‖z‖ ^ (-s))] at this
      simp only [Gk] at this ⊢
      linarith
    nlinarith
  have hcont : ContinuousOn (Gk d s a) (nearCell d) :=
    (contDiffOn_kernel_nearCell (s := s) (a := a) hsd).continuousOn
  obtain ⟨M, hM⟩ := far_bound hcont
  obtain ⟨C, hC, hb⟩ := cell_bound hs0.le hnear hM
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [gk_zero]
    simp only [abs_zero]
    positivity
  · have hc0 : shortLift d x ≠ 0 := fun h => hx (shortLift_eq_zero_iff.1 h)
    have := hb (shortLift d x) hc0 fun j => abs_shortLift_le _ j
    simpa [Gk, torusProj_shortLift] using this

/-! ### Lipschitz bound for smooth fields -/

theorem sf_lipschitz {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ L, 0 ≤ L ∧ ∀ x y, ‖v x - v y‖ ≤ L * torusDist x y := by
  set V : (E d) → E d := fun z => v (torusProj d z)
  have hV : ContDiff ℝ ∞ V := hv
  obtain ⟨M, hM⟩ := (unitBox_compact d).exists_bound_of_continuousOn
    (hV.continuous_fderiv (by simp)).continuousOn
  have hb : ∀ z, ‖fderiv ℝ V z‖ ≤ max M 0 := fun z => by
    rw [fderiv_lift_eq v (y := z) (y' := torusRep d (torusProj d z)) (by rw [torusProj_torusRep])]
    exact (hM _ (torusRep_mem_unitBox d _)).trans (le_max_left _ _)
  refine ⟨max M 0, le_max_right _ _, fun x y => ?_⟩
  set c := shortLift d (x - y)
  set yt := shortLift d y
  have hx : v x = V (yt + c) := by
    simp only [V, torusProj_add, yt, c, torusProj_shortLift, add_sub_cancel]
  have hy : v y = V yt := by simp only [V, yt, torusProj_shortLift]
  rw [hx, hy, torusDist_eq]
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := V) (C := max M 0) (s := univ)
    (x := yt) (y := yt + c) (fun z _ => hV.differentiable (by simp) z) (fun z _ => hb z)
    convex_univ (mem_univ _) (mem_univ _)
  simpa using this

end RieszPoincare.Providers.SmoothCase.MBPairDist
