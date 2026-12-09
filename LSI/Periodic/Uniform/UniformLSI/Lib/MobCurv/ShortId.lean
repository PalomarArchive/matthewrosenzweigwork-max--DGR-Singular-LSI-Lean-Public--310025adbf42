module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.Seeds.Heat
public import UniformLSI.Lib.CondPI.Bridge

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

/-- The explicit smooth even perturbation `w_R = M_R - K_R` (`M_R` the short mass, `K_R` the long
kernel at `s = d - 2`), so that `S_{R,0} = g_0 + w_R` off the origin. -/
def shortW (d : ℕ) (a : ℝ) (p : ℕ) (R : ℝ) : Torus d → ℝ :=
  fun z => shortMass d ((d : ℝ) - 2) a p R - longKernel d ((d : ℝ) - 2) a p R z

theorem longKernel_even' {d : ℕ} (s a : ℝ) (p : ℕ) (R : ℝ) (x : Torus d) :
    longKernel d s a p R (-x) = longKernel d s a p R x := by
  unfold longKernel
  congr 2
  funext t
  rw [show heatKernel d t (-x) = hk d t (-x) from rfl, hk_neg]
  rfl

theorem hk_mul_integrable' {d : ℕ} {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) (x : Torus d) :
    Integrable (fun w => hk d (ε : ℝ) (x - w) * G w) (torusHaar d) := by
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hε
  have hsubc : Continuous fun w : Torus d => hk d (ε : ℝ) (x - w) :=
    (continuous_hk hε).comp (continuous_const.sub continuous_id)
  exact hGi.bdd_mul hsubc.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC _)

theorem shortKernel_eq_coreG (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    {R : ℝ} (hR : 0 < R) :
    IsSmoothTorus (shortW d a p R) ∧ (∀ x, shortW d a p R (-x) = shortW d a p R x) ∧
      (∀ x : Torus d, x ≠ 0 → 0 ≤ gKernel d hd a ha 0 x + shortW d a p R x) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∀ x : Torus d,
        shortKernel d ((d : ℝ) - 2) a p R ε x = coreG d hd a ha (shortW d a p R) ε x := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 2 ≤ d := by omega
  have hs : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    linarith
  have hoff : ∀ x : Torus d, x ≠ 0 → longKernel d ((d : ℝ) - 2) a p R x =
      gKernel d hd a ha 0 x - shortKernel d ((d : ℝ) - 2) a p R 0 x +
        shortMass d ((d : ℝ) - 2) a p R := fun x hx =>
    longKernel_eq d ((d : ℝ) - 2) a hd2 hs hsd ha p hpR hR x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsSmoothTorus shortW
    exact contDiff_const.sub (isSmooth_longKernel a ha hsd p hR (by omega))
  · intro x
    simp only [shortW, longKernel_even']
  · intro x hx
    have h1 := shortKernel_nonneg ha hsd p R 0 x
    have h2 := hoff x hx
    simp only [shortW]
    linarith
  · intro ε hε x
    have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
    have hsm : ∀ G : Torus d → ℝ, heatSmooth G ε x =
        ∫ z, hk d (ε : ℝ) (x - z) * G z ∂torusHaar d := fun G => by
      rw [heatSmooth_of_pos G hε']
    set M := shortMass d ((d : ℝ) - 2) a p R with hM
    have hgi : Integrable (fun z => gKernel d hd a ha 0 z + M) (torusHaar d) :=
      (integrable_kernel d ((d : ℝ) - 2) a hd2 hs hsd ha 0).add (integrable_const M)
    have hKi : Integrable (longKernel d ((d : ℝ) - 2) a p R) (torusHaar d) :=
      integrable_longKernel a hsd p R
    have hI0 : ∫ z, hk d (ε : ℝ) (x - z) * (gKernel d hd a ha 0 z + M) ∂torusHaar d =
        gKernel d hd a ha ε x + M := by
      rw [← hsm]
      exact (kernel_add_const_eq_heatSmooth d ((d : ℝ) - 2) a hd2 hs hsd ha M ε x).symm
    have hS : heatSmooth (shortKernel d ((d : ℝ) - 2) a p R 0) ε x =
        (gKernel d hd a ha ε x + M) -
          ∫ z, hk d (ε : ℝ) (x - z) * longKernel d ((d : ℝ) - 2) a p R z ∂torusHaar d := by
      rw [hsm, ← hI0, ← integral_sub (hk_mul_integrable' hgi hε' x) (hk_mul_integrable' hKi hε' x)]
      refine integral_congr_ae ?_
      filter_upwards [Lib.Kernel.ae_ne_zero (d := d) (by omega)] with z hz
      have := hoff z hz
      rw [← mul_sub]
      congr 1
      linarith
    have hW : heatSmooth (shortW d a p R) ε x =
        M - ∫ z, hk d (ε : ℝ) (x - z) * longKernel d ((d : ℝ) - 2) a p R z ∂torusHaar d := by
      rw [hsm]
      have e : ∀ z, hk d (ε : ℝ) (x - z) * shortW d a p R z =
          M * hk d (ε : ℝ) (x - z) -
            hk d (ε : ℝ) (x - z) * longKernel d ((d : ℝ) - 2) a p R z := fun z => by
        simp only [shortW]; ring
      simp_rw [e]
      rw [integral_sub ((integrable_hk_sub hε' x).const_mul M) (hk_mul_integrable' hKi hε' x),
        integral_const_mul, integral_hk_sub hε' x, mul_one]
    rw [UniformLSI.Lib.Seeds.shortKernel_eq_heatSmooth (by omega) hsd hpR hR hε' x, hS]
    unfold coreG
    rw [hW]
    ring

end
end UniformLSI.Lib.MobCurv
