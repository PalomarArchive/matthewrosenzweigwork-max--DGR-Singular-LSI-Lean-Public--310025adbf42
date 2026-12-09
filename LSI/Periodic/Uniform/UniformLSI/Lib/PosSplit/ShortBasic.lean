module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Weight
public import UniformLSI.Lib.Kernel.Fubini
public import UniformLSI.Lib.Kernel.Characterization

/-!
# Basic properties of the short kernel `S_{R,ε}`

Real-time integrand, joint integrability on `𝕋^d × (0, ∞)`, measurability, nonnegativity, evenness,
conservation of mass and the mass formula `M_R = M_p R^{d-s}` (2.3).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ}

/-- the time integrand of the short kernel as a function of real time. -/
def shortIntegrand (d : ℕ) (s : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) (x : Torus d) (u : ℝ) : ℝ :=
  u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u * hk d (u + ε) x

theorem shortIntegrand_nonneg {s : ℝ} {p : ℕ} {R : ℝ} {ε : ℝ≥0} {x : Torus d} {u : ℝ}
    (hu : 0 < u) : 0 ≤ shortIntegrand d s p R ε x u :=
  mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hu _).le (wR_nonneg hu))
    (hk_pos (by positivity) x).le

theorem shortKernel_eq {s a : ℝ} {p : ℕ} {R : ℝ} {ε : ℝ≥0} {x : Torus d}
    (hx : ¬ (ε = 0 ∧ x = 0)) :
    shortKernel d s a p R ε x =
      kappa d s a * ∫ u in Set.Ioi 0, shortIntegrand d s p R ε x u := by
  rw [shortKernel, ite_eq_right hx, ← integral_subtype_comap measurableSet_Ioi]
  rfl

theorem shortKernel_ae_eq (hd : 1 ≤ d) (s a : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) :
    shortKernel d s a p R ε =ᵐ[torusHaar d]
      fun x => kappa d s a * ∫ u in Set.Ioi 0, shortIntegrand d s p R ε x u := by
  filter_upwards [ae_ne_zero (d := d) hd] with x hx
  exact shortKernel_eq (fun h => hx h.2)

/-! ### regularity of the integrand -/

theorem continuousOn_shortIntegrand (s : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) :
    ContinuousOn (fun q : Torus d × ℝ => shortIntegrand d s p R ε q.1 q.2)
      (Set.univ ×ˢ Set.Ioi 0) := by
  intro q hq
  have hq2 : 0 < q.2 := hq.2
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun q : Torus d × ℝ => q.2 ^ (((d : ℝ) - s) / 2 - 1)) q :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hq2.ne')).comp (f := Prod.snd)
      continuous_snd.continuousAt
  have h2 : ContinuousAt (fun q : Torus d × ℝ => wR p R q.2) q := by
    unfold wR
    have h0 : ContinuousAt (fun q : Torus d × ℝ => R ^ 2 / q.2) q :=
      continuousAt_const.div continuous_snd.continuousAt hq2.ne'
    have h3 : ContinuousAt (fun q : Torus d × ℝ => Real.exp (-(R ^ 2 / q.2))) q :=
      (Real.continuous_exp.continuousAt).comp (f := fun q : Torus d × ℝ => -(R ^ 2 / q.2)) h0.neg
    exact (continuousAt_const.sub h3).pow p
  have h4 : ContinuousAt (fun q : Torus d × ℝ => hk d (q.2 + ε) q.1) q :=
    (continuousAt_hk (by positivity : 0 < q.2 + ε) q.1).comp
      (f := fun q : Torus d × ℝ => (q.2 + (ε : ℝ), q.1))
      (by fun_prop : Continuous fun q : Torus d × ℝ => (q.2 + (ε : ℝ), q.1)).continuousAt
  exact (h1.mul h2).mul h4

theorem aestronglyMeasurable_shortIntegrand (s : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) :
    AEStronglyMeasurable (fun q : Torus d × ℝ => shortIntegrand d s p R ε q.1 q.2)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) := by
  have hm := (continuousOn_shortIntegrand (d := d) s p R ε).aestronglyMeasurable
    (μ := (torusHaar d).prod volume) (MeasurableSet.univ.prod measurableSet_Ioi)
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm

theorem beta_gt {s : ℝ} (hsd : s < d) : -1 < ((d : ℝ) - s) / 2 - 1 := by linarith

theorem beta_lt {s : ℝ} {p : ℕ} (hp : ((d : ℝ) - s) / 2 < p) :
    ((d : ℝ) - s) / 2 - 1 < (p : ℝ) - 1 := by linarith

/-- `∫ x, S-integrand dm = u^β w_R(u)` at positive time. -/
theorem integral_shortIntegrand_x (s : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    ∫ x, shortIntegrand d s p R ε x u ∂torusHaar d = u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u := by
  unfold shortIntegrand
  rw [integral_const_mul, integral_hk (by positivity), mul_one]

theorem integrable_shortIntegrand_prod {s : ℝ} (hsd : s < d) {p : ℕ}
    (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) (ε : ℝ≥0) :
    Integrable (fun q : Torus d × ℝ => shortIntegrand d s p R ε q.1 q.2)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) := by
  have hA := aestronglyMeasurable_shortIntegrand (d := d) s p R ε
  rw [integrable_prod_iff' hA]
  constructor
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    show Integrable (fun x => u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u * hk d (u + ε) x)
      (torusHaar d)
    exact (integrable_hk (d := d) (by positivity : 0 < u + ε)).const_mul _
  · have hint := integrableOn_rpow_wR (p := p) (R := R) (beta_gt hsd) (beta_lt hp) hR
    refine hint.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 < u := hu
    have h0 : ∀ x, ‖shortIntegrand d s p R ε x u‖ = shortIntegrand d s p R ε x u := fun x =>
      Real.norm_of_nonneg (shortIntegrand_nonneg hu')
    simp only [h0]
    exact (integral_shortIntegrand_x s p R ε hu').symm

/-! ### measurability, evenness, mass -/

theorem measurable_shortKernel (s a : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) :
    Measurable (shortKernel d s a p R ε) := by
  classical
  set S : Set (Torus d × ℝ) := Set.univ ×ˢ Set.Ioi 0 with hSdef
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  set F : Torus d × ℝ → ℝ := fun q => shortIntegrand d s p R ε q.1 q.2 with hF
  have hFm : Measurable (S.piecewise F 0) :=
    (continuousOn_shortIntegrand s p R ε).measurable_piecewise continuousOn_const hS
  have hT : Measurable fun x : Torus d => ∫ u in Set.Ioi 0, S.piecewise F 0 (x, u) :=
    (hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).measurable
  have hEq : ∀ x : Torus d, shortKernel d s a p R ε x =
      if ε = 0 ∧ x = 0 then 0 else
        kappa d s a * ∫ u in Set.Ioi 0, S.piecewise F 0 (x, u) := by
    intro x
    unfold shortKernel
    split_ifs with h
    · rfl
    · rw [← integral_subtype_comap measurableSet_Ioi]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hu : ((x, (u : ℝ)) : Torus d × ℝ) ∈ S := ⟨Set.mem_univ _, u.2⟩
      simp only [Set.piecewise_eq_of_mem _ _ _ hu, hF, shortIntegrand]
      rfl
  have hset : MeasurableSet {x : Torus d | ε = 0 ∧ x = 0} := by
    by_cases hε : ε = 0
    · simp only [hε, true_and]; exact measurableSet_singleton _
    · simp [hε]
  have : shortKernel d s a p R ε = fun x =>
      if ε = 0 ∧ x = 0 then 0 else kappa d s a * ∫ u in Set.Ioi 0, S.piecewise F 0 (x, u) :=
    funext hEq
  rw [this]
  exact Measurable.ite hset measurable_const (hT.const_mul _)

theorem fourier_neg_arg (n : ℤ) (y : UnitAddCircle) : fourier n (-y) = fourier (-n) y := by
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

theorem mFourier_neg_arg (k : Fin d → ℤ) (x : Torus d) :
    UnitAddTorus.mFourier k (-x) = UnitAddTorus.mFourier (-k) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_neg_arg]

theorem hk_neg (τ : ℝ) (x : Torus d) : hk d τ (-x) = hk d τ x := by
  unfold hk
  simp only [mFourier_neg_arg]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun k => ?_
  simp [freqSq]

theorem shortKernel_neg (s a : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) (x : Torus d) :
    shortKernel d s a p R ε (-x) = shortKernel d s a p R ε x := by
  unfold shortKernel
  have h : (ε = 0 ∧ -x = 0) ↔ (ε = 0 ∧ x = 0) := by simp
  simp only [h]
  split_ifs with hc
  · rfl
  · congr 2
    funext t
    show _ * _ * hk d _ (-x) = _ * _ * hk d _ x
    rw [hk_neg]

theorem shortKernel_nonneg {s a : ℝ} (ha : 0 < a) (hsd : s < d) (p : ℕ) (R : ℝ) (ε : ℝ≥0)
    (x : Torus d) : 0 ≤ shortKernel d s a p R ε x := by
  unfold shortKernel
  split_ifs with h
  · exact le_rfl
  · have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
    have hκ : 0 ≤ kappa d s a := div_nonneg ha.le (Real.Gamma_pos_of_pos hα).le
    refine mul_nonneg hκ (integral_nonneg fun t => ?_)
    exact shortIntegrand_nonneg (s := s) (p := p) (R := R) (ε := ε) (x := x) t.2

theorem kappa_nonneg {s a : ℝ} (ha : 0 < a) (hsd : s < d) : 0 ≤ kappa d s a := by
  have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
  exact div_nonneg ha.le (Real.Gamma_pos_of_pos hα).le

/-! ### conservation of mass, the mass formula (2.3) -/

theorem integrable_integral_shortKernel {s a : ℝ} (hd1 : 1 ≤ d) (hsd : s < d) {p : ℕ}
    (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) (ε : ℝ≥0) :
    Integrable (shortKernel d s a p R ε) (torusHaar d) ∧
      ∫ x, shortKernel d s a p R ε x ∂torusHaar d =
        kappa d s a * ∫ u in Set.Ioi 0, u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u := by
  have hI := integrable_shortIntegrand_prod hsd hp hR ε
  have h1 : Integrable (fun x => ∫ u in Set.Ioi 0, shortIntegrand d s p R ε x u) (torusHaar d) :=
    hI.integral_prod_left
  refine ⟨(h1.const_mul _).congr (shortKernel_ae_eq hd1 s a p R ε).symm, ?_⟩
  rw [integral_congr_ae (shortKernel_ae_eq hd1 s a p R ε), integral_const_mul]
  congr 1
  rw [integral_integral_swap hI]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => integral_shortIntegrand_x s p R ε hu

theorem integrableOn_MpIntegrand {s : ℝ} (hsd : s < d) {p : ℕ}
    (hp : ((d : ℝ) - s) / 2 < p) : IntegrableOn (MpIntegrand d s p) (Set.Ioi 0) := by
  have h := integrableOn_rpow_wR (p := p) (R := 1) (beta_gt hsd) (beta_lt hp) one_pos
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp [MpIntegrand, wR]

/-- (2.3): `M_R = M_p R^{d-s}`. -/
theorem shortMass_eq {s a : ℝ} (hd1 : 1 ≤ d) (hsd : s < d) {p : ℕ}
    (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) :
    shortMass d s a p R = Mp d s a p * R ^ ((d : ℝ) - s) := by
  unfold shortMass
  rw [(integrable_integral_shortKernel hd1 hsd hp hR 0).2, integral_rpow_wR hR]
  unfold Mp MpIntegrand
  have e : 2 * (((d : ℝ) - s) / 2 - 1) + 2 = (d : ℝ) - s := by ring
  rw [e]
  ring

end

end UniformLSI.Lib.PosSplit
