module

public import Mathlib
public import UniformLSI.Lib.Mobile.RemainderC2
public import UniformLSI.Lib.CondPI.Bridge

/-!
# Uniform `C²` bounds for the heat smoothing of a smooth torus function
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit
open UniformLSI.Lib.CondPI (heatSmooth)

noncomputable section

theorem isOpenQuotientMap_liftTorus_m {d : ℕ} : IsOpenQuotientMap (liftTorus (d := d)) :=
  IsOpenQuotientMap.piMap (fun _ : Fin d => QuotientAddGroup.isOpenQuotientMap_mk)

theorem continuous_of_isSmoothTorus_m {d : ℕ} {f : Torus d → ℝ} (hf : IsSmoothTorus f) :
    Continuous f :=
  isOpenQuotientMap_liftTorus_m.continuous_comp_iff.1 hf.continuous

theorem torusDist_le_dim {d : ℕ} (x : Torus d) : torusDist x ≤ d := by
  unfold torusDist
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : ∀ j, ‖x j‖ ^ 2 ≤ 1 / 4 := fun j => by
    have h := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x j) one_ne_zero
    rw [abs_one] at h
    nlinarith [norm_nonneg (x j)]
  calc ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : Fin d, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => h1 j
    _ = d / 4 := by simp [div_eq_mul_inv]
    _ ≤ (d : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp
      · have : (1 : ℝ) ≤ d := by exact_mod_cast h
        nlinarith

theorem fderiv_periodic {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Eucl d → E} {c : Eucl d} (hF : ∀ x, F (x + c) = F x) (x : Eucl d) :
    fderiv ℝ F (x + c) = fderiv ℝ F x := by
  rw [← fderiv_comp_add_right (f := F) c]
  congr 1
  funext y
  exact hF y

theorem Ae_periodic {d : ℕ} (w : Torus d → ℝ) {c : Eucl d} (hc : liftE d c = 0) (x : Eucl d) :
    Ae w (x + c) = Ae w x := by
  simp [Ae, liftE_add, hc]

theorem exists_global_bound {d : ℕ} {w : Torus d → ℝ} (hw : IsSmoothTorus w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Eucl d, |Ae w z| ≤ M ∧ ‖fderiv ℝ (Ae w) z‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (Ae w)) z‖ ≤ M := by
  have hW : ContDiff ℝ ∞ (Ae w) := Ae_contDiff hw
  have hc0 : Continuous (Ae w) := hW.continuous
  have hc1 : Continuous (fderiv ℝ (Ae w)) := hW.continuous_fderiv (by simp)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ (Ae w))) :=
    (hW.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  have hK : IsCompact (Metric.closedBall (0 : Eucl d) d) := isCompact_closedBall _ _
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  have hn2 : Continuous fun x => ‖fderiv ℝ (fderiv ℝ (Ae w)) x‖ := Continuous.norm (E := Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ) (f := fderiv ℝ (fderiv ℝ (Ae w))) hc2
  obtain ⟨M2, hM2⟩ := hK.bddAbove_image hn2.continuousOn
  refine ⟨max M0 (max M1 M2) ⊔ 0, le_max_right _ _, fun z => ?_⟩
  set r := torusRep d (liftE d z) with hr
  set c := z - r with hc
  have hcz : z = r + c := by simp [hc]
  have hlc : liftE d c = 0 := by
    rw [hc, liftE_sub, (torusRep_spec d (liftE d z)).1, sub_self]
  have hrb : r ∈ Metric.closedBall (0 : Eucl d) d := by
    rw [mem_closedBall_zero_iff, (torusRep_spec d (liftE d z)).2]
    exact torusDist_le_dim _
  have p0 : ∀ x, Ae w (x + c) = Ae w x := Ae_periodic w hlc
  have p1 : ∀ x, fderiv ℝ (Ae w) (x + c) = fderiv ℝ (Ae w) x := fderiv_periodic p0
  have p2 : ∀ x, fderiv ℝ (fderiv ℝ (Ae w)) (x + c) = fderiv ℝ (fderiv ℝ (Ae w)) x :=
    fderiv_periodic p1
  have e0 := hM0 r hrb
  have e1 := hM1 r hrb
  have e2 : ‖fderiv ℝ (fderiv ℝ (Ae w)) r‖ ≤ M2 := hM2 ⟨r, hrb, rfl⟩
  rw [hcz, p0] 
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact e0.trans (le_sup_of_le_left (le_max_left _ _))
  · rw [p1]
    exact e1.trans (le_sup_of_le_left ((le_max_left M1 M2).trans (le_max_right _ _)))
  · rw [p2]
    exact e2.trans (le_sup_of_le_left ((le_max_right M1 M2).trans (le_max_right _ _)))

theorem heatSmooth_liftE_eq {d : ℕ} (w : Torus d → ℝ) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (z : Eucl d) :
    heatSmooth w ε (liftE d z) =
      ∫ v, Lib.Kernel.hk d ε v * w (liftE d z + v) ∂torusHaar d := by
  rw [UniformLSI.Lib.CondPI.heatSmooth_of_pos w hε]
  simp only
  simp_rw [UniformLSI.Lib.CondPI.hk_sub_comm (liftE d z)]
  rw [← integral_add_right_eq_self (fun v => Lib.Kernel.hk d ε (v - liftE d z) * w v) (liftE d z)]
  congr 1
  funext v
  rw [add_sub_cancel_right, add_comm]

theorem heatSmooth_c2_bound {d : ℕ} {w : Torus d → ℝ} (hw : IsSmoothTorus w) :
    ∃ C : ℝ, ∀ ε : ℝ≥0, ∀ y : Eucl d, |heatSmooth w ε (liftE d y)| ≤ C ∧
      ‖fderiv ℝ (fun z => heatSmooth w ε (liftE d z)) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => heatSmooth w ε (liftE d z))) y‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_global_bound hw
  refine ⟨M, fun ε y => ?_⟩
  by_cases hε : 0 < (ε : ℝ)
  swap
  · have h0 : heatSmooth w ε = w := UniformLSI.Lib.CondPI.heatSmooth_of_not_pos w hε
    have : (fun z => heatSmooth w ε (liftE d z)) = Ae w := by funext z; rw [h0]; rfl
    have h0' : heatSmooth w ε (liftE d y) = Ae w y := by rw [h0]; rfl
    rw [this, h0']
    exact hM y
  have hW : ContDiff ℝ ∞ (Ae w) := Ae_contDiff hw
  have hW1 : Differentiable ℝ (Ae w) := hW.differentiable (by simp)
  have hW2 : Differentiable ℝ (fderiv ℝ (Ae w)) :=
    (hW.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hwc := continuous_of_isSmoothTorus_m hw
  have hrep : ∀ v : Torus d, ∀ z : Eucl d,
      w (liftE d z + v) = Ae w (z + torusRep d v) := fun v z => by
    simp only [Ae, liftE_add, (torusRep_spec d v).1]
  set f : Torus d → Eucl d → ℝ := fun v z => Lib.Kernel.hk d ε v * w (liftE d z + v) with hf
  have hfv : ∀ v, f v = fun z => Lib.Kernel.hk d ε v * Ae w (z + torusRep d v) := by
    intro v; funext z; simp only [hf, hrep]
  have hpos : ∀ v, 0 < Lib.Kernel.hk d ε v := fun v => Lib.Kernel.hk_pos hε v
  have hd1 : ∀ v z, fderiv ℝ (f v) z = Lib.Kernel.hk d ε v • fderiv ℝ (Ae w) (z + torusRep d v) := by
    intro v z
    rw [hfv v]
    have h := ((hW1 (z + torusRep d v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (torusRep d v))).const_mul (Lib.Kernel.hk d ε v)
    refine h.fderiv.trans ?_
    simp
  have hd2 : ∀ v z, fderiv ℝ (fderiv ℝ (f v)) z =
      Lib.Kernel.hk d ε v • fderiv ℝ (fderiv ℝ (Ae w)) (z + torusRep d v) := by
    intro v z
    have h1 : fderiv ℝ (f v) = fun z => Lib.Kernel.hk d ε v • fderiv ℝ (Ae w) (z + torusRep d v) :=
      funext (hd1 v)
    have h := ((hW2 (z + torusRep d v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (torusRep d v))).const_smul (Lib.Kernel.hk d ε v)
    rw [h1]
    refine h.fderiv.trans ?_
    simp
  have hdiff1 : ∀ v z, DifferentiableAt ℝ (f v) z := fun v z => by
    rw [hfv v]
    exact ((hW1 (z + torusRep d v)).comp z (differentiable_id.add_const _ z)).const_mul _
  have hdiff2 : ∀ v z, DifferentiableAt ℝ (fderiv ℝ (f v)) z := fun v z => by
    have h1 : fderiv ℝ (f v) = fun z => Lib.Kernel.hk d ε v • fderiv ℝ (Ae w) (z + torusRep d v) :=
      funext (hd1 v)
    rw [h1]
    exact (((hW2 (z + torusRep d v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (torusRep d v))).const_smul (Lib.Kernel.hk d ε v)).differentiableAt
  have hMi : Integrable (fun v => Lib.Kernel.hk d ε v * M) (torusHaar d) :=
    (Lib.Kernel.integrable_hk hε).mul_const M
  have hIM : ∫ v, Lib.Kernel.hk d ε v * M ∂torusHaar d = M := by
    rw [integral_mul_const, Lib.Kernel.integral_hk hε, one_mul]
  have key := c2_param_integral (torusHaar d) (U := Set.univ) isOpen_univ f
    (fun v => Lib.Kernel.hk d ε v * M) hMi
    (Eventually.of_forall fun v z _ => hdiff1 v z)
    (Eventually.of_forall fun v z _ => hdiff2 v z)
    (Eventually.of_forall fun v z _ => by
      rw [hfv v]; simp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos v)]
      exact mul_le_mul_of_nonneg_left (hM _).1 (hpos v).le)
    (Eventually.of_forall fun v z _ => by
      rw [hd1 v z]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (hpos v)]
      exact mul_le_mul_of_nonneg_left (hM _).2.1 (hpos v).le)
    (Eventually.of_forall fun v z _ => by
      rw [hd2 v z]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (hpos v)]
      exact mul_le_mul_of_nonneg_left (hM _).2.2 (hpos v).le)
    (fun z _ => Continuous.aemeasurable (f := fun a => f a z)
      ((Lib.Kernel.continuous_hk hε).mul (hwc.comp (by fun_prop : Continuous fun v : Torus d => liftE d z + v))))
  have hF : (fun z => heatSmooth w ε (liftE d z)) = fun z => ∫ v, f v z ∂torusHaar d := by
    funext z; exact heatSmooth_liftE_eq w hε z
  have hc := c2_conclusions (F := fun z => ∫ v, f v z ∂torusHaar d)
    (G := fun z => ∫ v, fderiv ℝ (f v) z ∂torusHaar d)
    (H := fun z => ∫ v, fderiv ℝ (fderiv ℝ (f v)) z ∂torusHaar d) isOpen_univ
    (fun z _ => ⟨(key z (mem_univ z)).1, (key z (mem_univ z)).2.1⟩) y (mem_univ y)
  obtain ⟨_, _, e1, e2⟩ := hc
  obtain ⟨_, _, k0, k1, k2⟩ := key y (mem_univ y)
  have hy : heatSmooth w ε (liftE d y) = ∫ v, f v y ∂torusHaar d := congrFun hF y
  rw [hF]
  rw [hIM] at k0 k1 k2
  refine ⟨?_, ?_, ?_⟩
  · rw [hy, ← Real.norm_eq_abs]; exact k0
  · rw [e1]; exact k1
  · rw [e2]; exact k2

end

end UniformLSI.Lib.Mobile
