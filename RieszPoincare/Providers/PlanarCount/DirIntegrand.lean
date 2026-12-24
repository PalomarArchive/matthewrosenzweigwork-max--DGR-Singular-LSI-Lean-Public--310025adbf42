module

public import RieszPoincare.Providers.PlanarCount.DirLine
public import RieszPoincare.Providers.TorusKernel.KernelRegularity

@[expose] public section

/-!
# The summed line integrand (App. B.3): pointwise lower bound and integrability

* `dirConst s B L c C`: the constant `C_L` of `eq:rough-a-occupation` plus `eq:rough-drift-lower`;
* `sum_lineIntegrand_lower`: at configurations with distinct oriented coordinates off the grid,
  `∑_i H_i ≥ w (f² (e^{-L} J e^{-λ} (n_ℓ - log J/λ)_+ - N C_L) - 6 e^L √N |f| |∇f|)`;
* `integrable_lineIntegrand`: each `H_i` is integrable (the singular pair drift by
  `integrable_kdir_pair`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology
open RieszPoincare.Providers.Planar (binRamp binCorr rankCorr binIndex delWeights roughVelocity
  softmaxWeight binCountDel integratingFactor arcCount)
open RieszPoincare.Providers.TorusPair (shortLift)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

/-- The constant `C_L` (`eq:rough-a-occupation` and `eq:rough-drift-lower`). -/
noncomputable def dirConst (s B L c C : ℝ) : ℝ :=
  3 * (L * Real.exp L) + 2 * Real.exp L +
    max B 0 * (3 * Real.exp L * (C + c * s * 2 ^ (s + 1)) +
      c * s * (2 * Real.exp L + 3 * (L * Real.exp L)) *
        ((2 * Real.exp L + 3 * (L * Real.exp L)) / Real.exp (-L)) ^ s * (1 - s)⁻¹)

lemma abs_sum_coordGrad_le (f : Configuration d N → ℝ) (X : Configuration d N) (k₀ : Fin d)
    (V : Fin N → ℝ) {M3 : ℝ} (hV : ∀ j, 0 ≤ V j ∧ V j ≤ M3) :
    |∑ i, CoordinateGradient f X (i, k₀) * V i| ≤ M3 * Real.sqrt N * ‖CoordinateGradient f X‖ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hM3 : 0 ≤ M3 := (hV ⟨0, hN⟩).1.trans (hV ⟨0, hN⟩).2
  set x : Fin N → ℝ := fun i => CoordinateGradient f X (i, k₀)
  have h1 : |∑ i, x i * V i| ≤ M3 * ∑ i, |x i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hV i).1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hV i).2 (abs_nonneg _)
  have h2 : (∑ i, |x i|) ^ 2 ≤ N * ‖CoordinateGradient f X‖ ^ 2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sq_abs] at cs
    have hsub : ∑ i, x i ^ 2 ≤ ‖CoordinateGradient f X‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have himg : ∑ i, x i ^ 2 = ∑ p ∈ Finset.univ.image (fun i : Fin N => (i, k₀)),
          ‖CoordinateGradient f X p‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => by simpa using congrArg Prod.fst h)]
        simp [x, Real.norm_eq_abs, sq_abs]
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    nlinarith
  have h3 : ∑ i, |x i| ≤ Real.sqrt N * ‖CoordinateGradient f X‖ := by
    have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq (norm_nonneg (CoordinateGradient f X)),
      ← Real.sqrt_mul (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt h2
  calc |∑ i, x i * V i| ≤ M3 * ∑ i, |x i| := h1
    _ ≤ M3 * (Real.sqrt N * ‖CoordinateGradient f X‖) := mul_le_mul_of_nonneg_left h3 hM3
    _ = _ := by ring

/-- **Pointwise lower bound for `∑_i H_i`** (`eq:div`, `eq:rough-a-occupation`,
`eq:rough-drift-lower`, Cauchy–Schwarz in `i`). -/
theorem sum_lineIntegrand_lower (d : ℕ) (hd : 2 ≤ d) (s A B : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hA : 0 < A) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ (k : Fin d) (x : UnitAddTorus (Fin d)), x ≠ 0 →
      (‖shortLift d x‖ < 1 / 2 →
        |kdir (RieszKernel d s A 0) k x + c * s * ‖shortLift d x‖ ^ (-s - 2) * shortLift d x k| ≤ C) ∧
      |kdir (RieszKernel d s A 0) k x| ≤ C + c * s * ‖shortLift d x‖ ^ (-s - 1))
    {β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) (q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 < q x)
    (k₀ : Fin d) (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t)
    (hσp : Function.Periodic σ 1) {L : ℝ} (hL : (∫ t in (0 : ℝ)..1, σ t) ≤ L)
    {o : ℝ} (ho : o = 1 ∨ o = -1) (J : ℕ) [NeZero J] (lam : ℝ) (hlam : 0 < lam)
    (f : Configuration d N → ℝ) (X : Configuration d N)
    (hinj : Function.Injective (oCoord o k₀ X)) (hgrid : ∀ j, oCoord o k₀ X j ∉ binGrid J)
    (ℓ₀ : Fin J) :
    GibbsWeight (RieszKernel d s A 0) q β X *
        (f X ^ 2 * (Real.exp (-L) * J * Real.exp (-lam) *
            max (RieszPoincare.Providers.Planar.binCount
              (fun k => binIndex J (oCoord o k₀ X k)) ℓ₀ - Real.log J / lam) 0 -
          N * dirConst s B L c C) -
          2 * (3 * Real.exp L) * Real.sqrt N * (|f X| * ‖CoordinateGradient f X‖)) ≤
      ∑ i, lineIntegrand (RieszKernel d s A 0) q β f σ o k₀ J lam i X := by
  set g := RieszKernel d s A 0
  set t := oCoord o k₀ X with htdef
  set w := GibbsWeight g q β X
  have hw0 : 0 ≤ w := mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => (hq0 _).le)
  have hLt_eq : massO σ o = ∫ t in (0 : ℝ)..1, σ t := massO_eq σ hσc hσp ho
  have hLt0 : 0 ≤ massO σ o := by
    rw [hLt_eq]; exact intervalIntegral.integral_nonneg zero_le_one fun u _ => hσ0 u
  have hLtL : massO σ o ≤ L := hLt_eq ▸ hL
  have hL0 : 0 ≤ L := hLt0.trans hLtL
  set m := Real.exp (-L) with hmdef
  set M := Real.exp L with hMdef
  have hm : 0 < m := Real.exp_pos _
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have haM : ∀ x, m ≤ aO σ o x ∧ aO σ o x ≤ M := fun x => by
    obtain ⟨h1, h2⟩ := aO_bounds σ hσc hσ0 hσp ho x
    exact ⟨(Real.exp_le_exp.2 (by linarith)).trans h1, h2.trans (Real.exp_le_exp.2 hLtL)⟩
  have hK : 0 ≤ L * M := mul_nonneg hL0 hM0
  have ha' : ∀ x, -(L * M) ≤ aO' σ o x - sigO σ o x * aO σ o x := fun x => by
    have e : aO' σ o x - sigO σ o x * aO σ o x = -(massO σ o * aO σ o x) := by
      unfold aO'; ring
    rw [e]
    have : massO σ o * aO σ o x ≤ L * M :=
      mul_le_mul hLtL (haM x).2 (hm.le.trans (haM x).1) hL0
    linarith
  have harc : ∀ x y, -(L * M) * Int.fract (y - x) ≤ aO σ o y - aO σ o x := fun x y => by
    have h := integratingFactor_arc (sigO σ o) (continuous_sigO σ hσc) (sigO_nonneg σ hσ0)
      (periodic_sigO σ hσp ho) x y
    change -(massO σ o * Real.exp (massO σ o)) * Int.fract (y - x) ≤ aO σ o y - aO σ o x at h
    have h1 : massO σ o * Real.exp (massO σ o) ≤ L * M := mul_le_mul hLtL
      (Real.exp_le_exp.2 hLtL) (Real.exp_pos _).le hL0
    have h2 := mul_le_mul_of_nonneg_right h1 (Int.fract_nonneg (y - x))
    linarith
  have ht := oCoord_mem o k₀ X
  -- the three ingredients
  have hdiv := sum_div_lower (aO σ o) (aO' σ o) (sigO σ o) hm haM hK ha' J lam hlam t ht hgrid ℓ₀
  set V : Fin N → ℝ := fun j => velA (aO σ o) J lam t j with hVdef
  have hV : ∀ j, 0 ≤ V j ∧ V j ≤ 3 * M := fun j => by
    obtain ⟨-, -, h0, h3⟩ := RieszPoincare.Providers.Planar.rough_velocity_bounds J lam t ht j
    obtain ⟨h1, h2⟩ := haM (t j)
    refine ⟨mul_nonneg (hm.le.trans h1) h0, ?_⟩
    calc V j = aO σ o (t j) * roughVelocity J lam t j := rfl
      _ ≤ M * 3 := mul_le_mul h2 h3 h0 hM0
      _ = 3 * M := by ring
  have hrank : ∀ i j, m * (arcCount t i j : ℝ) / N - (2 * M + 3 * (L * M)) * Int.fract (t j - t i) ≤
      V j - V i := fun i j =>
    velA_rank (aO σ o) hm haM hK harc J lam hlam.le t ht i j
  have hCL : 0 < 2 * M + 3 * (L * M) := by
    have : 0 < M := Real.exp_pos _
    linarith
  have hsd : s < (d : ℝ) := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hdrift := drift_lower d hd s A hs hs1 hsd hA hc hC hb ho k₀ X V hm hCL hβ hV hrank hinj
  have hgrad := abs_sum_coordGrad_le f X k₀ V hV
  -- assemble
  set Kd := 3 * M * (C + c * s * 2 ^ (s + 1)) +
      c * s * (2 * M + 3 * (L * M)) * ((2 * M + 3 * (L * M)) / m) ^ s * (1 - s)⁻¹ with hKd
  have hKd0 : 0 ≤ Kd := by
    have h1 : 0 ≤ (1 - s)⁻¹ := inv_nonneg.2 (by linarith)
    have h2 : 0 ≤ ((2 * M + 3 * (L * M)) / m) ^ s :=
      Real.rpow_nonneg (div_nonneg hCL.le hm.le) _
    have h3 : 0 ≤ C + c * s * 2 ^ (s + 1) :=
      add_nonneg hC (mul_nonneg (mul_nonneg hc.le hs.le) (Real.rpow_nonneg (by norm_num) _))
    have h4 : 0 ≤ c * s * (2 * M + 3 * (L * M)) := mul_nonneg (mul_nonneg hc.le hs.le) hCL.le
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) h3)
      (mul_nonneg (mul_nonneg h4 h2) h1)
  have hβK : β * N * Kd ≤ max B 0 * N * Kd := by
    have h1 : β ≤ max B 0 := le_max_of_le_left hβB
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN0) hKd0
  have hdc : dirConst s B L c C = 3 * (L * M) + 2 * M + max B 0 * Kd := by
    simp only [dirConst, hKd, hmdef, hMdef]
  have hsum1 : ∑ i, lineIntegrand g q β f σ o k₀ J lam i X =
      w * ∑ i, (2 * f X * o * (CoordinateGradient f X (i, k₀) * V i) +
        f X ^ 2 * ((divA (aO σ o) (aO' σ o) J lam t i - sigO σ o (t i) * V i) -
          β * o * (V i * pairDrift g k₀ X i))) := by
    unfold lineIntegrand
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [← htdef, ← hVdef]; ring
  have hsum2 : ∑ i, (2 * f X * o * (CoordinateGradient f X (i, k₀) * V i) +
        f X ^ 2 * ((divA (aO σ o) (aO' σ o) J lam t i - sigO σ o (t i) * V i) -
          β * o * (V i * pairDrift g k₀ X i))) =
      2 * f X * o * ∑ i, CoordinateGradient f X (i, k₀) * V i +
        f X ^ 2 * (∑ i, (divA (aO σ o) (aO' σ o) J lam t i - sigO σ o (t i) * V i) -
          β * o * ∑ i, V i * pairDrift g k₀ X i) := by
    simp only [Finset.mul_sum, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum1, hsum2, hdc]
  apply mul_le_mul_of_nonneg_left _ hw0
  have hf2 : 0 ≤ f X ^ 2 := sq_nonneg _
  have hoabs : |o| = 1 := by rcases ho with rfl | rfl <;> norm_num
  have hA1 : -(2 * (3 * M) * Real.sqrt N * (|f X| * ‖CoordinateGradient f X‖)) ≤
      2 * f X * o * ∑ i, CoordinateGradient f X (i, k₀) * V i := by
    have : |2 * f X * o * ∑ i, CoordinateGradient f X (i, k₀) * V i| ≤
        2 * (3 * M) * Real.sqrt N * (|f X| * ‖CoordinateGradient f X‖) := by
      rw [abs_mul, abs_mul, abs_mul, hoabs, abs_two, mul_one]
      calc 2 * |f X| * |∑ i, CoordinateGradient f X (i, k₀) * V i|
          ≤ 2 * |f X| * (3 * M * Real.sqrt N * ‖CoordinateGradient f X‖) :=
            mul_le_mul_of_nonneg_left hgrad (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = _ := by ring
    exact (abs_le.1 this).1
  have hB1 : m * J * Real.exp (-lam) *
        max (RieszPoincare.Providers.Planar.binCount (fun k => binIndex J (t k)) ℓ₀ -
          Real.log J / lam) 0 - N * (3 * (L * M) + 2 * M + max B 0 * Kd) ≤
      ∑ i, (divA (aO σ o) (aO' σ o) J lam t i - sigO σ o (t i) * V i) -
        β * o * ∑ i, V i * pairDrift g k₀ X i := by
    have e1 : ∑ i, (divA (aO σ o) (aO' σ o) J lam t i - sigO σ o (t i) * V i) =
        ∑ i, (divA (aO σ o) (aO' σ o) J lam t i - sigO σ o (t i) * velA (aO σ o) J lam t i) := rfl
    rw [e1]
    have h2 : -(β * N * Kd) ≤ -(β * o * ∑ i, V i * pairDrift g k₀ X i) := hdrift
    linarith
  have hB2 := mul_le_mul_of_nonneg_left hB1 hf2
  linarith

end RieszPoincare.Providers.PlanarCount
