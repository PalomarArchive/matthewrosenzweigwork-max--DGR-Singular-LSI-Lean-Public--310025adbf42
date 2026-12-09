module

public import Mathlib
public import UniformLSI.Lib.Mobile.Weights

/-!
# Pair blocks `E^{ij}` and the block matrix `E_ℓ` on the cover

Definitions and the lattice-invariance lemmas (`Eblk_shift`, `Eblk_shift_left`, `Eell_periodic`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem continuous_torusDist_liftE (d : ℕ) : Continuous fun z : Eucl d => torusDist (liftE d z) := by
  unfold torusDist liftE liftTorus
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => ?_)
  refine Continuous.pow ?_ 2
  exact continuous_norm.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (EuclideanSpace.proj j).continuous)

theorem fprof_eq_zero {t : ℝ} (ht : 1 ≤ t) : fprof t = 0 := by
  unfold fprof
  rw [max_eq_right (by linarith)]
  norm_num

theorem contDiff_cutF_liftE (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) :
    ContDiff ℝ 4 fun z : Eucl d => cutF d ℓ (liftE d z) := by
  rw [contDiff_iff_contDiffAt]
  intro z0
  by_cases h : torusDist (liftE d z0) < 1 / 3
  · obtain ⟨hl, hn⟩ := torusRep_spec d (liftE d z0)
    set n0 : Eucl d := z0 - torusRep d (liftE d z0) with hn0
    have hn0l : liftE d n0 = 0 := by rw [hn0, liftE_sub, hl, sub_self]
    have hG : ContDiff ℝ 4 fun z : Eucl d => ℓ ^ 2 * fprof (‖z - n0‖ ^ 2 / ℓ ^ 2) :=
      contDiff_const.mul (fprof_contDiff.comp
        (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _))
    have hev : (fun z : Eucl d => cutF d ℓ (liftE d z)) =ᶠ[𝓝 z0]
        fun z : Eucl d => ℓ ^ 2 * fprof (‖z - n0‖ ^ 2 / ℓ ^ 2) := by
      filter_upwards [Metric.ball_mem_nhds z0 (by norm_num : (0 : ℝ) < 1 / 6)] with z hz
      have hz' : ‖z - n0‖ ≤ 1 / 2 := by
        have h1 : ‖z - n0‖ ≤ ‖z - z0‖ + ‖z0 - n0‖ := by
          calc ‖z - n0‖ = ‖(z - z0) + (z0 - n0)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        have h2 : ‖z0 - n0‖ = torusDist (liftE d z0) := by
          rw [hn0, sub_sub_cancel, hn]
        have h3 : ‖z - z0‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith
      have : torusDist (liftE d z) = ‖z - n0‖ := by
        rw [← torusDist_liftE hz', liftE_sub, hn0l, sub_zero]
      unfold cutF
      rw [this]
    exact (hG.contDiffAt).congr_of_eventuallyEq hev
  · have h := not_lt.mp h
    have hc := (continuous_torusDist_liftE d).continuousAt (x := z0)
    have hev : (fun z : Eucl d => cutF d ℓ (liftE d z)) =ᶠ[𝓝 z0] fun _ => (0 : ℝ) := by
      filter_upwards [hc.eventually (lt_mem_nhds (show (1 / 4 : ℝ) < torusDist (liftE d z0) by linarith))]
        with z hz
      unfold cutF
      rw [fprof_eq_zero, mul_zero]
      rw [le_div_iff₀ (by positivity)]
      have : ℓ ^ 2 ≤ torusDist (liftE d z) ^ 2 := by
        refine pow_le_pow_left₀ hℓ.le (by linarith) 2
      linarith
    exact (contDiffAt_const).congr_of_eventuallyEq hev

/-- Two-body block. -/
def Psi2 (d : ℕ) (ℓ : ℝ) (A : Torus d → ℝ) (u v : Eucl d) : ℝ :=
  cutF d ℓ (liftE d (u - v)) * ((A (liftE d u) + A (liftE d v)) / 2)

def Cmix (d : ℕ) (ℓ : ℝ) (A : Torus d → ℝ) (u v : Eucl d) (p q : Fin d) : ℝ :=
  fderiv ℝ (fun u' => fderiv ℝ (fun v' => Psi2 d ℓ A u' v') v (EuclideanSpace.single q 1)) u
    (EuclideanSpace.single p 1)

def Eblk (d : ℕ) (ℓ : ℝ) (A : Torus d → ℝ) (u v : Eucl d) : Matrix (Fin d) (Fin d) ℝ :=
  fun p q => (∑ c, Cmix d ℓ A u v c c) * (if p = q then 1 else 0) - Cmix d ℓ A u v q p

theorem Psi2_add_right {d : ℕ} (ℓ : ℝ) (A : Torus d → ℝ) (u v n : Eucl d) (hn : liftE d n = 0) :
    Psi2 d ℓ A u (v + n) = Psi2 d ℓ A u v := by
  unfold Psi2
  rw [show u - (v + n) = (u - v) - n by abel, liftE_sub, liftE_add, hn, sub_zero, add_zero]

theorem Psi2_add_left {d : ℕ} (ℓ : ℝ) (A : Torus d → ℝ) (u v n : Eucl d) (hn : liftE d n = 0) :
    Psi2 d ℓ A (u + n) v = Psi2 d ℓ A u v := by
  unfold Psi2
  rw [show u + n - v = (u - v) + n by abel, liftE_add, liftE_add, hn, add_zero, add_zero]

theorem Cmix_shift {d : ℕ} (ℓ : ℝ) (A : Torus d → ℝ) (u v n : Eucl d) (hn : liftE d n = 0)
    (p q : Fin d) : Cmix d ℓ A u (v + n) p q = Cmix d ℓ A u v p q := by
  unfold Cmix
  have h1 : ∀ u', fderiv ℝ (fun v' => Psi2 d ℓ A u' v') (v + n) (EuclideanSpace.single q 1) =
      fderiv ℝ (fun v' => Psi2 d ℓ A u' v') v (EuclideanSpace.single q 1) := by
    intro u'
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun v' => Psi2 d ℓ A u' v') (x := v) n
    have e : (fun x => Psi2 d ℓ A u' (x + n)) = fun v' => Psi2 d ℓ A u' v' :=
      funext fun x => Psi2_add_right ℓ A u' x n hn
    rw [e] at this
    rw [← this]
  simp only [h1]

theorem Cmix_shift_left {d : ℕ} (ℓ : ℝ) (A : Torus d → ℝ) (u v n : Eucl d) (hn : liftE d n = 0)
    (p q : Fin d) : Cmix d ℓ A (u + n) v p q = Cmix d ℓ A u v p q := by
  unfold Cmix
  have h1 : (fun u' => fderiv ℝ (fun v' => Psi2 d ℓ A (u' + n) v') v (EuclideanSpace.single q 1)) =
      fun u' => fderiv ℝ (fun v' => Psi2 d ℓ A u' v') v (EuclideanSpace.single q 1) := by
    funext u'
    have e : (fun v' => Psi2 d ℓ A (u' + n) v') = fun v' => Psi2 d ℓ A u' v' :=
      funext fun v' => Psi2_add_left ℓ A u' v' n hn
    rw [e]
  have := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun u' => fderiv ℝ (fun v' => Psi2 d ℓ A u' v') v (EuclideanSpace.single q 1)) (x := u) n
  rw [show (fun x => fderiv ℝ (fun v' => Psi2 d ℓ A (x + n) v') v (EuclideanSpace.single q 1)) =
      fun u' => fderiv ℝ (fun v' => Psi2 d ℓ A u' v') v (EuclideanSpace.single q 1) from h1] at this
  rw [← this]

theorem Eblk_shift {d : ℕ} (ℓ : ℝ) (A : Torus d → ℝ) (u v n : Eucl d) (hn : liftE d n = 0) :
    Eblk d ℓ A u (v + n) = Eblk d ℓ A u v := by
  funext p q
  simp only [Eblk, Cmix_shift ℓ A u v n hn]

theorem Eblk_shift_left {d : ℕ} (ℓ : ℝ) (A : Torus d → ℝ) (u v n : Eucl d) (hn : liftE d n = 0) :
    Eblk d ℓ A (u + n) v = Eblk d ℓ A u v := by
  funext p q
  simp only [Eblk, Cmix_shift_left ℓ A u v n hn]

def posE {d m : ℕ} (y : Cover d m) (i : Fin m) : Eucl d := WithLp.toLp 2 fun p => y (i, p)

def Eblock (d m : ℕ) (b : Torus d → ℝ) (ℓ L : ℝ) (y : Cover d m) (i j : Fin m) :
    Matrix (Fin d) (Fin d) ℝ :=
  Eblk d ℓ (aW b ℓ L (coverProj y) i j) (posE y i) (posE y j)

def Eell (d m : ℕ) (b : Torus d → ℝ) (ℓ L : ℝ) (y : Cover d m) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  fun I J => if I.1 = J.1 then 0 else Eblock d m b ℓ L y I.1 J.1 I.2 J.2

theorem liftE_posE_sub {d m : ℕ} {y y' : Cover d m} (h : coverProj y = coverProj y') (i : Fin m) :
    liftE d (posE y' i - posE y i) = 0 := by
  funext j
  have h1 := congrFun (congrFun h i) j
  simp only [liftE, liftTorus, posE, coverProj] at h1 ⊢
  simp only [PiLp.sub_apply]
  rw [AddCircle.coe_sub, ← h1, sub_self]
  rfl

theorem Eblock_periodic {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) {y y' : Cover d m}
    (h : coverProj y = coverProj y') (i j : Fin m) :
    Eblock d m b ℓ L y' i j = Eblock d m b ℓ L y i j := by
  unfold Eblock
  rw [← h]
  have hi := liftE_posE_sub h i
  have hj := liftE_posE_sub h j
  rw [show posE y' i = posE y i + (posE y' i - posE y i) by abel,
    show posE y' j = posE y j + (posE y' j - posE y j) by abel,
    Eblk_shift_left ℓ _ _ _ _ hi, Eblk_shift ℓ _ _ _ _ hj]

theorem Eell_periodic {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) {y y' : Cover d m}
    (h : coverProj y = coverProj y') : Eell d m b ℓ L y = Eell d m b ℓ L y' := by
  funext I J
  simp only [Eell, Eblock_periodic b ℓ L h]

end

end UniformLSI.Lib.Mobile
