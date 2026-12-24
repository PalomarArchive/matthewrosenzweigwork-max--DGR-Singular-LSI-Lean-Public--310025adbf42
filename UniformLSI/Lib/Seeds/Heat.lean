module

public import Mathlib
public import UniformLSI.Lib.CondPI.Bridge
public import UniformLSI.Lib.CondPI.Potential
public import UniformLSI.Lib.PosSplit.Main
public import UniformLSI.Lib.PosSplit.ShortBasic

/-!
# The short kernel at positive heat time is the heat smoothing of `S_R`

`shortKernel d s a p R ε = heatSmooth (shortKernel d s a p R 0) ε` for `ε > 0`, by the semigroup
law `p_ε * p_u = p_{ε+u}` applied under the time integral.  Also: smoothness on the torus
transfers to `IsSmoothTest` on `Config d 1`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.CondPI UniformLSI.Lib.PosSplit

section Heat

variable {d : ℕ}

theorem shortKernel_eq_heatSmooth {s a : ℝ} (hd : 1 ≤ d) (hsd : s < d) {p : ℕ}
    (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    (x : Torus d) :
    shortKernel d s a p R ε x = heatSmooth (shortKernel d s a p R 0) ε x := by
  have hx : ¬ (ε = 0 ∧ x = 0) := fun h => hε.ne' (by simp [h.1])
  rw [shortKernel_eq hx, heatSmooth_of_pos _ hε]
  show _ = ∫ w, hk d ε (x - w) * shortKernel d s a p R 0 w ∂torusHaar d
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hε
  have hsubc : Continuous fun w : Torus d => hk d ε (x - w) :=
    (continuous_hk hε).comp (continuous_const.sub continuous_id)
  have hP : Integrable (fun q : Torus d × ℝ => hk d ε (x - q.1) * shortIntegrand d s p R 0 q.1 q.2)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) :=
    (integrable_shortIntegrand_prod hsd hp hR 0).bdd_mul (hsubc.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC _)
  have hae : ∀ᵐ w ∂torusHaar d, hk d ε (x - w) * shortKernel d s a p R 0 w =
      kappa d s a * ∫ u in Set.Ioi 0, hk d ε (x - w) * shortIntegrand d s p R 0 w u := by
    filter_upwards [shortKernel_ae_eq hd s a p R 0] with w hw
    simp only [hw, integral_const_mul]
    ring
  rw [integral_congr_ae hae, integral_const_mul, integral_integral_swap hP]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  have e : ∀ w, hk d ε (x - w) * shortIntegrand d s p R 0 w u =
      (u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u) * (hk d ε (x - w) * hk d u w) := by
    intro w
    simp only [shortIntegrand, NNReal.coe_zero, add_zero]
    ring
  simp_rw [e]
  rw [integral_const_mul]
  have hconv : ∫ w, hk d ε (x - w) * hk d u w ∂torusHaar d = hk d ((ε : ℝ) + u) x :=
    heatKernel_conv d ⟨(ε : ℝ), hε⟩ ⟨u, hu'⟩ x
  rw [hconv]
  simp only [shortIntegrand]
  rw [add_comm u (ε : ℝ)]

theorem isSmoothTest_of_isSmoothTorus {K : Torus d → ℝ} (hK : IsSmoothTorus K) :
    IsSmoothTest (fun X : Config d 1 => K (X 0)) := by
  unfold IsSmoothTest
  have hL : ContDiff ℝ ∞ (fun y : Cover d 1 => fun j : Fin d => y (0, j)) :=
    contDiff_pi.2 fun j => (EuclideanSpace.proj ((0 : Fin 1), j) : Cover d 1 →L[ℝ] ℝ).contDiff
  exact hK.comp hL

theorem isOpenQuotientMap_liftTorus : IsOpenQuotientMap (liftTorus (d := d)) :=
  IsOpenQuotientMap.piMap (fun _ : Fin d => QuotientAddGroup.isOpenQuotientMap_mk)

theorem continuous_of_isSmoothTorus {f : Torus d → ℝ} (hf : IsSmoothTorus f) : Continuous f :=
  isOpenQuotientMap_liftTorus.continuous_comp_iff.1 hf.continuous

/-- The restriction of a smooth test on `Config d 1` to the torus is continuous. -/
theorem continuous_slice_of_isSmoothTest {ψ : Config d 1 → ℝ} (hψ : IsSmoothTest ψ) :
    Continuous fun w : Torus d => ψ (fun _ => w) := by
  rw [← isOpenQuotientMap_liftTorus.continuous_comp_iff]
  have hι : Continuous (fun v : Fin d → ℝ =>
      (WithLp.toLp 2 (fun p : Fin 1 × Fin d => v p.2) : Cover d 1)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_apply p.2)
  exact (ContDiff.continuous (hψ : ContDiff ℝ ∞ (ψ ∘ coverProj))).comp hι

end Heat

end UniformLSI.Lib.Seeds

end
