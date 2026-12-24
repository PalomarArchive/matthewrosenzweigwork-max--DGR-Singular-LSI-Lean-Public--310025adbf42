module

public import RieszPoincare.Providers.PlanarCount.DirIntegrand
public import RieszPoincare.Providers.PlanarMain.Defs

@[expose] public section

/-!
# Measurability, integrability and null sets for App. B.3

* measurability of `f`, `∇f`, the Gibbs weight, the pair drift and the line integrand `H_i`;
* `integrable_lineIntegrand`, `integral_lineIntegrand_nonpos` (Fubini split + `line_ibp`);
* `ae_oCoord_good`: a.e. the oriented coordinates are distinct and off the grid `ℤ/J`;
* `binMax_le_binCount`: off the grid, the occupation maximum `n_*` of `eq:rough-count` is the
  occupation of one oriented bin.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology
open RieszPoincare.Providers.Planar (binRamp binCorr rankCorr binIndex delWeights roughVelocity
  softmaxWeight binCountDel integratingFactor arcCount)
open RieszPoincare.Providers.TorusIBP (configRep LiftInv liftInv_comp_lift)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

/-! ### Boundedness helpers -/

/-- A real function with a uniform absolute bound. -/
def Bdd {α : Type*} (F : α → ℝ) : Prop := ∃ C, ∀ x, |F x| ≤ C

lemma Bdd.add {α : Type*} {F G : α → ℝ} (hF : Bdd F) (hG : Bdd G) : Bdd fun x => F x + G x := by
  obtain ⟨C, hC⟩ := hF; obtain ⟨D, hD⟩ := hG
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

lemma Bdd.sub {α : Type*} {F G : α → ℝ} (hF : Bdd F) (hG : Bdd G) : Bdd fun x => F x - G x := by
  obtain ⟨C, hC⟩ := hF; obtain ⟨D, hD⟩ := hG
  exact ⟨C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

lemma Bdd.mul {α : Type*} {F G : α → ℝ} (hF : Bdd F) (hG : Bdd G) : Bdd fun x => F x * G x := by
  obtain ⟨C, hC⟩ := hF; obtain ⟨D, hD⟩ := hG
  refine ⟨C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

lemma Bdd.const {α : Type*} (c : ℝ) : Bdd fun _ : α => c := ⟨|c|, fun _ => le_rfl⟩

lemma Bdd.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : α → ℝ} (hF : Bdd F) (hm : Measurable F) : Integrable F μ := by
  obtain ⟨C, hC⟩ := hF
  exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-! ### Measurability -/

lemma measurable_of_smoothCore {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    Measurable f := by
  have hc : Continuous (fun y => f (ConfigurationLift d N y)) :=
    (show ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) from hf).continuous
  have : f = (fun y => f (ConfigurationLift d N y)) ∘ configRep d N := by
    funext X; simp [RieszPoincare.Providers.TorusIBP.lift_configRep]
  rw [this]
  exact hc.measurable.comp RieszPoincare.Providers.TorusIBP.measurable_configRep

lemma measurable_coordGrad (f : Configuration d N → ℝ) (p : Fin N × Fin d) :
    Measurable fun X => CoordinateGradient f X p := by
  have : (fun X => CoordinateGradient f X p) = fun X =>
      fderiv ℝ (fun z => f (ConfigurationLift d N z)) (configRep d N X)
        (EuclideanSpace.single p 1) := rfl
  rw [this]
  exact (measurable_fderiv_apply_const ℝ _ _).comp
    RieszPoincare.Providers.TorusIBP.measurable_configRep

lemma measurable_norm_coordGrad (f : Configuration d N → ℝ) :
    Measurable fun X => ‖CoordinateGradient f X‖ := by
  have : (fun X => ‖CoordinateGradient f X‖) =
      fun X => Real.sqrt (∑ p, CoordinateGradient f X p ^ 2) := by
    funext X
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [this]
  exact (Finset.measurable_sum _ fun p _ => (measurable_coordGrad f p).pow_const 2).sqrt

lemma smoothCore_bdd {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    Bdd f ∧ Bdd (fun X => ‖CoordinateGradient f X‖) ∧
      ∀ p, Bdd (fun X => CoordinateGradient f X p) := by
  set F := fun y => f (ConfigurationLift d N y)
  have hF : ContDiff ℝ ∞ F := hf
  have hinv : LiftInv F := liftInv_comp_lift f
  obtain ⟨C, hC⟩ := hinv.exists_bound hF.continuous
  obtain ⟨D, hD⟩ := hinv.fderivInv.exists_bound_clm (hF.continuous_fderiv (by simp))
  have hg : ∀ X, ‖CoordinateGradient f X‖ ≤ D := by
    intro X
    have h := RieszPoincare.Providers.TorusIBP.inner_coordinateGradient f X (CoordinateGradient f X)
    rw [real_inner_self_eq_norm_sq] at h
    have h2 : ‖CoordinateGradient f X‖ ^ 2 ≤ D * ‖CoordinateGradient f X‖ := by
      rw [h]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)))
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    nlinarith [norm_nonneg (CoordinateGradient f X)]
  refine ⟨⟨C, fun X => ?_⟩, ⟨D, fun X => by rw [abs_norm]; exact hg X⟩, fun p => ⟨D, fun X => ?_⟩⟩
  · have := hC (configRep d N X)
    rw [Real.norm_eq_abs] at this
    simpa [F, RieszPoincare.Providers.TorusIBP.lift_configRep] using this
  · have := PiLp.norm_apply_le (CoordinateGradient f X) p
    rw [Real.norm_eq_abs] at this
    exact this.trans (hg X)

lemma measurable_gibbsWeight (g q : UnitAddTorus (Fin d) → ℝ) (hg : Measurable g)
    (hq : Measurable q) (β : ℝ) : Measurable (GibbsWeight (N := N) g q β) := by
  unfold GibbsWeight ProductDensity
  exact (measurable_const.mul
    (RieszPoincare.Providers.TorusKernel.pairEnergy_measurable g hg)).exp.mul
    (Finset.measurable_prod _ fun i _ => hq.comp (measurable_pi_apply i))

lemma gibbsWeight_bdd (g q : UnitAddTorus (Fin d) → ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hg : ∀ x, -c₀ ≤ g x) {qhi : ℝ} (hq0 : ∀ x, 0 ≤ q x) (hqhi : ∀ x, q x ≤ qhi) {β : ℝ}
    (hβ : 0 ≤ β) : Bdd (GibbsWeight (N := N) g q β) := by
  refine ⟨Real.exp (β * c₀ * N) * qhi ^ N, fun X => ?_⟩
  have hP0 : 0 ≤ ProductDensity q X := Finset.prod_nonneg fun i _ => hq0 _
  have hP : ProductDensity q X ≤ qhi ^ N := by
    unfold ProductDensity
    calc ∏ i, q (X i) ≤ ∏ _i : Fin N, qhi :=
          Finset.prod_le_prod₀ (fun i _ => hq0 _) fun i _ => hqhi _
      _ = qhi ^ N := by simp
  show |Real.exp (-β * PairEnergy g X) * ProductDensity q X| ≤ _
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hP0)]
  have hA := RieszPoincare.Providers.TorusKernel.pairEnergy_lower g c₀ hc₀ hg X
  have hex : Real.exp (-β * PairEnergy g X) ≤ Real.exp (β * c₀ * N) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hA hβ]
  exact mul_le_mul hex hP hP0 (Real.exp_pos _).le

lemma measurable_pairDrift (g : UnitAddTorus (Fin d) → ℝ) (k : Fin d) (i : Fin N) :
    Measurable fun X : Configuration d N => pairDrift g k X i := by
  unfold pairDrift
  refine measurable_const.mul (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun b _ => ?_)
  by_cases hab : a < b
  · simp only [hab, if_true]
    exact measurable_const.mul ((measurable_kdir g k).comp
      ((measurable_pi_apply a).sub (measurable_pi_apply b)))
  · simp only [hab, if_false]; exact measurable_const

lemma integrable_pairDrift (hd : 2 ≤ d) {s A : ℝ} (hs : 0 < s) (hsd : s + 1 < (d : ℝ))
    (hA : 0 < A) (k : Fin d) (i : Fin N) :
    Integrable fun X : Configuration d N => pairDrift (RieszKernel d s A 0) k X i := by
  unfold pairDrift
  refine (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_).const_mul _
  by_cases hab : a < b
  · simp only [hab, if_true]
    exact (integrable_kdir_pair hd hs hsd hA k (ne_of_lt hab)).const_mul _
  · simp only [hab, if_false]; exact integrable_zero _ _ _

/-! ### Integrability of the line integrand -/

lemma bdd_sigO_oCoord (σ : ℝ → ℝ) (hσc : Continuous σ) {o : ℝ} (ho : o = 1 ∨ o = -1)
    (k₀ : Fin d) (i : Fin N) : Bdd fun X : Configuration d N => sigO σ o (oCoord o k₀ X i) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hσc.continuousOn
  refine ⟨C, fun X => ?_⟩
  obtain ⟨h0, h1⟩ := oCoord_mem o k₀ X i
  have hmem : o * oCoord o k₀ X i ∈ Icc (-1 : ℝ) 1 := by
    rcases ho with rfl | rfl <;> constructor <;> linarith
  have := hC _ hmem
  rwa [Real.norm_eq_abs] at this

section integrand

variable (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t) (hσp : Function.Periodic σ 1)
  {o : ℝ} (ho : o = 1 ∨ o = -1)

include hσc hσ0 hσp ho in
lemma bdd_velA (k₀ : Fin d) (J : ℕ) [NeZero J] (lam : ℝ) (i : Fin N) :
    Bdd fun X : Configuration d N => velA (aO σ o) J lam (oCoord o k₀ X) i := by
  refine ⟨3 * Real.exp (massO σ o), fun X => ?_⟩
  obtain ⟨-, -, h0, h3⟩ := RieszPoincare.Providers.Planar.rough_velocity_bounds J lam
    (oCoord o k₀ X) (oCoord_mem o k₀ X) i
  obtain ⟨h1, h2⟩ := aO_bounds σ hσc hσ0 hσp ho (oCoord o k₀ X i)
  unfold velA
  rw [abs_of_nonneg (mul_nonneg ((Real.exp_pos _).le.trans h1) h0)]
  nlinarith [Real.exp_pos (massO σ o)]

include hσc hσ0 hσp ho in
lemma bdd_divA (k₀ : Fin d) (J : ℕ) [NeZero J] (lam : ℝ) (i : Fin N) :
    Bdd fun X : Configuration d N => divA (aO σ o) (aO' σ o) J lam (oCoord o k₀ X) i := by
  have hne : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  have hA : Bdd fun X : Configuration d N => aO σ o (oCoord o k₀ X i) :=
    ⟨Real.exp (massO σ o), fun X => by
      obtain ⟨h1, h2⟩ := aO_bounds σ hσc hσ0 hσp ho (oCoord o k₀ X i)
      rw [abs_of_nonneg ((Real.exp_pos _).le.trans h1)]; exact h2⟩
  have hW : Bdd fun X : Configuration d N => roughVelocity J lam (oCoord o k₀ X) i :=
    ⟨3, fun X => by
      obtain ⟨-, -, h0, h3⟩ := RieszPoincare.Providers.Planar.rough_velocity_bounds J lam
        (oCoord o k₀ X) (oCoord_mem o k₀ X) i
      rw [abs_of_nonneg h0]; exact h3⟩
  have hG : Bdd fun X : Configuration d N =>
      binCorrDeriv J (delWeights J lam (oCoord o k₀ X) i) (oCoord o k₀ X i) :=
    ⟨J + 1, fun X => abs_binCorrDeriv_le J _
      (fun ℓ => RieszPoincare.Providers.Planar.softmaxWeight_nonneg _ _ _)
      (RieszPoincare.Providers.Planar.sum_softmaxWeight _ _) _⟩
  have hS := bdd_sigO_oCoord σ hσc ho k₀ i (N := N)
  unfold divA aO'
  exact ((hA.mul (hS.sub (Bdd.const _))).mul hW).add (hA.mul (hG.sub (Bdd.const _)))

include hσc in
lemma measurable_aO : Measurable (aO σ o) := (contDiff_aO σ hσc).continuous.measurable

include hσc in
lemma measurable_aO' : Measurable (aO' σ o) := by
  unfold aO'
  exact ((contDiff_aO σ hσc).continuous.mul
    ((continuous_sigO σ hσc).sub continuous_const)).measurable

include hσc in
lemma measurable_lineIntegrand (g q : UnitAddTorus (Fin d) → ℝ) (hg : Measurable g)
    (hq : Measurable q) (β : ℝ) {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (k₀ : Fin d) (J : ℕ) [NeZero J] (lam : ℝ) (i : Fin N) :
    Measurable (lineIntegrand g q β f σ o k₀ J lam i) := by
  have hV := (measurable_velA (measurable_aO σ hσc (o := o)) J lam i).comp (measurable_oCoord o k₀)
  have hD := (measurable_divA (measurable_aO σ hσc (o := o)) (measurable_aO' σ hσc (o := o)) J lam
    i).comp (measurable_oCoord (N := N) o k₀)
  have hS : Measurable fun X : Configuration d N => sigO σ o (oCoord o k₀ X i) :=
    (continuous_sigO σ hσc).measurable.comp ((measurable_pi_apply i).comp (measurable_oCoord o k₀))
  have hfm := measurable_of_smoothCore hf
  unfold lineIntegrand
  refine (measurable_gibbsWeight g q hg hq β).mul (Measurable.add ?_ ?_)
  · exact ((measurable_const.mul hfm).mul (measurable_const.mul
      (measurable_coordGrad f (i, k₀)))).mul hV
  · exact (hfm.pow_const 2).mul (((hD.sub (hS.mul hV)).sub
      (((measurable_const.mul measurable_const).mul (measurable_pairDrift g k₀ i)).mul hV)))

include hσc hσ0 hσp ho in
theorem integrable_lineIntegrand (hd : 2 ≤ d) {s A : ℝ} (hs : 0 < s) (hs1 : s < 1) (hA : 0 < A)
    (q : UnitAddTorus (Fin d) → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {qhi : ℝ}
    (hqhi : ∀ x, q x ≤ qhi) {β : ℝ} (hβ : 0 ≤ β) {f : Configuration d N → ℝ}
    (hf : f ∈ SmoothCore d N) (k₀ : Fin d) (J : ℕ) [NeZero J] (lam : ℝ) (i : Fin N) :
    Integrable (lineIntegrand (RieszKernel d s A 0) q β f σ o k₀ J lam i) := by
  have hsd : s < (d : ℝ) := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  obtain ⟨c₀, hc₀, hR⟩ := RieszL1Foundation d hd s A hs.le hsd hA
  obtain ⟨hgm, -, -, -, hgl, -⟩ := hR 0 le_rfl
  set g := RieszKernel d s A 0
  obtain ⟨hfb, -, hgb⟩ := smoothCore_bdd hf
  have hwb := gibbsWeight_bdd (N := N) g q hc₀ hgl hq0 hqhi hβ
  have hVb := bdd_velA σ hσc hσ0 hσp ho k₀ J lam i (N := N)
  have hDb := bdd_divA σ hσc hσ0 hσp ho k₀ J lam i (N := N)
  have hSb := bdd_sigO_oCoord σ hσc ho k₀ i (N := N)
  have hfm := measurable_of_smoothCore hf
  have hV := (measurable_velA (measurable_aO σ hσc (o := o)) J lam i).comp (measurable_oCoord o k₀)
  have hD := (measurable_divA (measurable_aO σ hσc (o := o)) (measurable_aO' σ hσc (o := o)) J lam
    i).comp (measurable_oCoord (N := N) o k₀)
  have hS : Measurable fun X : Configuration d N => sigO σ o (oCoord o k₀ X i) :=
    (continuous_sigO σ hσc).measurable.comp ((measurable_pi_apply i).comp (measurable_oCoord o k₀))
  have hwm := measurable_gibbsWeight (N := N) g q hgm hq β
  set P1 : Configuration d N → ℝ := fun X => GibbsWeight g q β X *
    (2 * f X * (o * CoordinateGradient f X (i, k₀)) * velA (aO σ o) J lam (oCoord o k₀ X) i +
      f X ^ 2 * (divA (aO σ o) (aO' σ o) J lam (oCoord o k₀ X) i -
        sigO σ o (oCoord o k₀ X i) * velA (aO σ o) J lam (oCoord o k₀ X) i))
  set P2 : Configuration d N → ℝ := fun X =>
    GibbsWeight g q β X * f X ^ 2 * (β * o * velA (aO σ o) J lam (oCoord o k₀ X) i)
  have hsplit : lineIntegrand g q β f σ o k₀ J lam i =
      fun X => P1 X - P2 X * pairDrift g k₀ X i := by
    funext X; simp only [lineIntegrand, P1, P2]; ring
  rw [hsplit]
  have hf2b : Bdd fun X => f X ^ 2 := by
    obtain ⟨C, hC⟩ := hfb.mul hfb
    exact ⟨C, fun X => by simpa only [sq] using hC X⟩
  have hP1 : Integrable P1 := by
    refine Bdd.integrable ?_ ?_
    · exact hwb.mul (((((Bdd.const 2).mul hfb).mul ((Bdd.const o).mul (hgb (i, k₀)))).mul
        hVb).add (hf2b.mul (hDb.sub (hSb.mul hVb))))
    · exact hwm.mul ((((measurable_const.mul hfm).mul (measurable_const.mul
        (measurable_coordGrad f (i, k₀)))).mul hV).add ((hfm.pow_const 2).mul (hD.sub (hS.mul hV))))
  have hP2b : Bdd P2 := (hwb.mul hf2b).mul ((Bdd.const (β * o)).mul hVb)
  have hP2m : Measurable P2 := (hwm.mul (hfm.pow_const 2)).mul (measurable_const.mul hV)
  obtain ⟨C2, hC2⟩ := hP2b
  have hs1d : s + 1 < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hPD := (integrable_pairDrift (N := N) hd hs hs1d hA k₀ i).bdd_mul hP2m.aestronglyMeasurable
    (c := C2) (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hC2 X)
  exact hP1.sub hPD

include hσc hσ0 hσp ho in
/-- **Fubini split + one-dimensional integration by parts**: `∫ H_i ≤ 0`. -/
theorem integral_lineIntegrand_nonpos (hd : 2 ≤ d) {s A : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hA : 0 < A) (q : UnitAddTorus (Fin d) → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 < q x)
    {qhi : ℝ} (hqhi : ∀ x, q x ≤ qhi) {β : ℝ} (hβ : 0 ≤ β) (k₀ : Fin d)
    (hqs : ∀ y : UnitAddTorus (Fin d),
      ContDiff ℝ ∞ (fun t : ℝ => q (Function.update y k₀ (t : UnitAddCircle))))
    (hgood : ∀ᵐ y : UnitAddTorus (Fin d), ∀ t : ℝ, -σ t ≤
      o * deriv (fun t : ℝ => Real.log (q (Function.update y k₀ (t : UnitAddCircle)))) t)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) (J : ℕ) [NeZero J] (lam : ℝ)
    (i : Fin N) :
    ∫ X, lineIntegrand (RieszKernel d s A 0) q β f σ o k₀ J lam i X ≤ 0 := by
  have hsd : s < (d : ℝ) := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  obtain ⟨c₀, hc₀, hR⟩ := RieszL1Foundation d hd s A hs.le hsd hA
  obtain ⟨hgm, -⟩ := hR 0 le_rfl
  rw [integral_eq_integral_line (measurable_lineIntegrand σ hσc (o := o) _ q hgm hq β hf k₀ J lam i)
    (integrable_lineIntegrand σ hσc hσ0 hσp ho hd hs hs1 hA q hq (fun x => (hq0 x).le) hqhi hβ hf
      k₀ J lam i) i k₀ o ho]
  refine integral_nonpos_of_ae ?_
  have hgoodX : ∀ᵐ X : Configuration d N, ∀ t : ℝ, -σ t ≤
      o * deriv (fun t : ℝ => Real.log (q (Function.update (X i) k₀ (t : UnitAddCircle)))) t := by
    have := (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N =>
      (volume : Measure (UnitAddTorus (Fin d)))) (i := i)).eventually hgood
    simpa [← MeasureTheory.volume_pi] using this
  filter_upwards [hgoodX, ae_lineCollisionFree (N := N) hd i k₀] with X hX hcol
  exact line_ibp d s A hsd β q hq0 k₀ hqs σ hσc hσ0 hσp ho J lam hf X i hcol hX

end integrand

end RieszPoincare.Providers.PlanarCount
