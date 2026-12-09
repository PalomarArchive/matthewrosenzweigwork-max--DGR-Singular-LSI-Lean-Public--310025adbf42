module

public import Mathlib
public import UniformLSI.Lib.Mobile.BlockCalc

/-!
# Radial form of the cutoff and its derivatives; estimates for the pair block
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem hasDerivAt_dfprof (t : ℝ) : HasDerivAt (deriv fprof) (fprof2 t) t := by
  have h := (hasDerivAt_maxpow 2 (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  simp only [Function.comp_def] at h
  have e : deriv fprof = fun t => -(5 * (max (1 - t) 0) ^ (2 + 2)) := funext deriv_fprof
  rw [e]
  refine ((h.const_mul 5).neg).congr_deriv ?_
  unfold fprof2
  split_ifs with ht
  · rw [max_eq_left (by linarith)]; push_cast; ring
  · rw [max_eq_right (by linarith)]; simp

theorem deriv_fprof_eq_zero {t : ℝ} (ht : 1 ≤ t) : deriv fprof t = 0 := by
  rw [deriv_fprof, max_eq_right (by linarith)]; norm_num

theorem fprof2_eq_zero {t : ℝ} (ht : 1 ≤ t) : fprof2 t = 0 := by
  unfold fprof2; simp [not_lt.mpr ht]

theorem abs_deriv_fprof_le {t : ℝ} (ht : 0 ≤ t) : |deriv fprof t| ≤ 5 := by
  rw [deriv_fprof]
  have h0 : 0 ≤ max (1 - t) 0 := le_max_right _ _
  have h1 : max (1 - t) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have : (max (1 - t) 0) ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  rw [abs_neg, abs_of_nonneg (by positivity)]
  linarith

theorem abs_fprof2_le {t : ℝ} (ht : 0 ≤ t) : |fprof2 t| ≤ 20 := by
  unfold fprof2
  split_ifs with h
  · have h0 : 0 ≤ 1 - t := by linarith
    have h1 : 1 - t ≤ 1 := by linarith
    have : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
    rw [abs_of_nonneg (by positivity)]
    linarith
  · norm_num

/-- The radial profile on `ℝ^d` (equal to the cutoff near the origin). -/
def Gr (d : ℕ) (ℓ : ℝ) : Eucl d → ℝ := fun x => ℓ ^ 2 * fprof (‖x‖ ^ 2 / ℓ ^ 2)

theorem hasFDerivAt_sq_div {d : ℕ} (ℓ : ℝ) (x : Eucl d) :
    HasFDerivAt (fun x : Eucl d => ‖x‖ ^ 2 / ℓ ^ 2) ((1 / ℓ ^ 2) • (2 • innerSL ℝ x)) x := by
  have h1 : HasFDerivAt (fun x : Eucl d => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have := h1.const_smul (1 / ℓ ^ 2)
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  show _ = _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem pd_Gr {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (q : Fin d) (x : Eucl d) :
    pd (Gr d ℓ) q x = 2 * deriv fprof (‖x‖ ^ 2 / ℓ ^ 2) * x q := by
  have h2 := hasFDerivAt_sq_div ℓ x
  have h3 := ((hasDerivAt_fprof (‖x‖ ^ 2 / ℓ ^ 2)).comp_hasFDerivAt x h2).const_mul (ℓ ^ 2)
  have h4 : HasFDerivAt (Gr d ℓ) _ x := h3
  unfold pd
  rw [h4.fderiv]
  simp [deriv_fprof, EuclideanSpace.inner_single_right]
  field_simp

theorem pd_apply {d : ℕ} (f : Eucl d → ℝ) (p : Fin d) (z : Eucl d) :
    pd f p z = fderiv ℝ f z (EuclideanSpace.single p 1) := rfl

theorem pd_pd_Gr {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (p q : Fin d) (x : Eucl d) :
    pd (pd (Gr d ℓ) q) p x = 4 / ℓ ^ 2 * fprof2 (‖x‖ ^ 2 / ℓ ^ 2) * x p * x q +
      2 * deriv fprof (‖x‖ ^ 2 / ℓ ^ 2) * (if q = p then 1 else 0) := by
  have e : pd (Gr d ℓ) q = fun x => 2 * deriv fprof (‖x‖ ^ 2 / ℓ ^ 2) * x q :=
    funext fun x => pd_Gr hℓ q x
  have h2 := hasFDerivAt_sq_div ℓ x
  have u1 := ((hasDerivAt_dfprof (‖x‖ ^ 2 / ℓ ^ 2)).comp_hasFDerivAt x h2).const_mul 2
  have u2 : HasFDerivAt (fun x : Eucl d => x q) (EuclideanSpace.proj q : Eucl d →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj q : Eucl d →L[ℝ] ℝ).hasFDerivAt
  have u3 : HasFDerivAt (fun x : Eucl d => 2 * deriv fprof (‖x‖ ^ 2 / ℓ ^ 2) * x q) _ x :=
    u1.mul u2
  rw [pd_apply, e, u3.fderiv]
  simp [EuclideanSpace.inner_single_right]
  field_simp
  ring

theorem Fe_eventuallyEq_Gr (d : ℕ) (ℓ : ℝ) {w : Eucl d} (hw : ‖w‖ < 1 / 2) :
    Fe d ℓ =ᶠ[𝓝 w] Gr d ℓ := by
  filter_upwards [Metric.ball_mem_nhds w (show (0 : ℝ) < 1 / 2 - ‖w‖ by linarith)] with x hx
  have hx' : ‖x‖ ≤ 1 / 2 := by
    have : ‖x - w‖ < 1 / 2 - ‖w‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : ‖x‖ ≤ ‖x - w‖ + ‖w‖ := by
      calc ‖x‖ = ‖(x - w) + w‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  simp only [Fe, cutF, Gr, torusDist_liftE hx']

theorem pd_Fe_eq_pd_Gr (d : ℕ) (ℓ : ℝ) (q : Fin d) {w : Eucl d} (hw : ‖w‖ < 1 / 2) :
    pd (Fe d ℓ) q w = pd (Gr d ℓ) q w := by
  unfold pd
  rw [(Fe_eventuallyEq_Gr d ℓ hw).fderiv_eq]

theorem pd_pd_Fe_eq_pd_pd_Gr (d : ℕ) (ℓ : ℝ) (p q : Fin d) {w : Eucl d} (hw : ‖w‖ < 1 / 2) :
    pd (pd (Fe d ℓ) q) p w = pd (pd (Gr d ℓ) q) p w := by
  have hev : pd (Fe d ℓ) q =ᶠ[𝓝 w] pd (Gr d ℓ) q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show w ∈ Metric.ball (0 : Eucl d) (1 / 2) by simpa using hw)] with x hx
    exact pd_Fe_eq_pd_Gr d ℓ q (by simpa using hx)
  rw [pd_apply, pd_apply, hev.fderiv_eq]

theorem Fe_add_lattice (d : ℕ) (ℓ : ℝ) (z n : Eucl d) (hn : liftE d n = 0) :
    Fe d ℓ (z + n) = Fe d ℓ z := by
  simp only [Fe, cutF, liftE_add, hn, add_zero]

theorem pd_add_lattice {d : ℕ} {F : Eucl d → ℝ} (q : Fin d) (n : Eucl d)
    (hF : ∀ x, F (x + n) = F x) (z : Eucl d) : pd F q (z + n) = pd F q z := by
  have e : (fun x => F (x + n)) = F := funext hF
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := z) n
  rw [e] at this
  rw [pd_apply, pd_apply, ← this]

theorem pd_Fe_rep (d : ℕ) (ℓ : ℝ) (p q : Fin d) (z : Eucl d) :
    pd (Fe d ℓ) q z = pd (Fe d ℓ) q (torusRep d (liftE d z)) ∧
      pd (pd (Fe d ℓ) q) p z = pd (pd (Fe d ℓ) q) p (torusRep d (liftE d z)) := by
  set w := torusRep d (liftE d z) with hw
  have hn : liftE d (z - w) = 0 := by rw [liftE_sub, (torusRep_spec d (liftE d z)).1, sub_self]
  have hz : z = w + (z - w) := by abel
  have h1 : ∀ x, pd (Fe d ℓ) q (x + (z - w)) = pd (Fe d ℓ) q x :=
    fun x => pd_add_lattice q _ (fun y => Fe_add_lattice d ℓ y _ hn) x
  constructor
  · conv_lhs => rw [hz]
    exact h1 w
  · conv_lhs => rw [hz]
    exact pd_add_lattice p _ (fun y => h1 y) w

theorem Fe_eq_zero_of_far {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {z : Eucl d}
    (hz : ℓ ≤ torusDist (liftE d z)) : Fe d ℓ z = 0 := by
  simp only [Fe, cutF]
  rw [fprof_eq_zero, mul_zero]
  rw [le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ hℓ.le hz 2

theorem pd_Fe_far {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (p q : Fin d) {z : Eucl d}
    (hz : ℓ ≤ torusDist (liftE d z)) :
    pd (Fe d ℓ) q z = 0 ∧ pd (pd (Fe d ℓ) q) p z = 0 := by
  by_cases h : torusDist (liftE d z) ≤ 1 / 4
  · set w := torusRep d (liftE d z) with hw
    have hwn : ‖w‖ = torusDist (liftE d z) := (torusRep_spec d (liftE d z)).2
    have hw2 : ‖w‖ < 1 / 2 := by rw [hwn]; linarith
    have hs : 1 ≤ ‖w‖ ^ 2 / ℓ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hℓ.le (by rw [hwn]; exact hz) 2
    obtain ⟨h1, h2⟩ := pd_Fe_rep d ℓ p q z
    rw [h1, h2, pd_Fe_eq_pd_Gr d ℓ q hw2, pd_pd_Fe_eq_pd_pd_Gr d ℓ p q hw2, pd_Gr hℓ,
      pd_pd_Gr hℓ, deriv_fprof_eq_zero hs, fprof2_eq_zero hs]
    simp
  · have h := not_le.mp h
    have hU : IsOpen {x : Eucl d | 1 / 4 < torusDist (liftE d x)} :=
      isOpen_lt continuous_const (continuous_torusDist_liftE d)
    have hz0 : ∀ x ∈ {x : Eucl d | 1 / 4 < torusDist (liftE d x)}, Fe d ℓ x = 0 :=
      fun x hx => Fe_eq_zero_of_far hℓ (by
        have hx' : 1 / 4 < torusDist (liftE d x) := hx
        linarith)
    have hev : ∀ x ∈ {x : Eucl d | 1 / 4 < torusDist (liftE d x)}, pd (Fe d ℓ) q x = 0 := by
      intro x hx
      have : Fe d ℓ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) hz0
      rw [pd_apply, this.fderiv_eq]
      simp
    refine ⟨hev z h, ?_⟩
    have : pd (Fe d ℓ) q =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds h) hev
    rw [pd_apply, this.fderiv_eq]
    simp

theorem Eblk_zero_of_far {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) {A : Torus d → ℝ}
    (hA : IsSmoothTorus A) (u v : Eucl d) (h : ℓ ≤ torusDist (liftE d (u - v))) :
    Eblk d ℓ A u v = 0 := by
  have hC : ∀ p q, Cmix d ℓ A u v p q = 0 := by
    intro p q
    rw [Cmix_eq hℓ hℓ1 hA]
    simp only [Cx, (pd_Fe_far hℓ hℓ1 p q h).1, (pd_Fe_far hℓ hℓ1 q p h).1,
      (pd_Fe_far hℓ hℓ1 p q h).2]
    ring
  funext p q
  simp [Eblk, hC]

end

end UniformLSI.Lib.Mobile
