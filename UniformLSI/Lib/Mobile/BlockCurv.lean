module

public import Mathlib
public import UniformLSI.Lib.Mobile.BlockBound

/-!
# Curvature of the pair block against the Newton Hessian
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem sum_q_formula {d : ℕ} (w a b : Fin d → ℝ) (M γ α β f T : ℝ) (p : Fin d) :
    ∑ q, ((T * (if p = q then 1 else 0)) - (α * w p * w q + β * (if p = q then 1 else 0) - f * w p * a q + f * w q * b p)) * (M * (γ * w p * w q - (if p = q then 1 else 0)))
    = M * (T * (γ * w p ^ 2 - 1)) - M * (α * w p * (γ * w p * ∑ q, w q ^ 2 - w p) + β * (γ * w p ^ 2 - 1) - f * w p * (γ * w p * ∑ q, a q * w q - a p) + f * b p * (γ * w p * ∑ q, w q ^ 2 - w p)) := by
  have e : ∀ q, ((T * (if p = q then 1 else 0)) - (α * w p * w q + β * (if p = q then 1 else 0) - f * w p * a q + f * w q * b p)) * (M * (γ * w p * w q - (if p = q then 1 else 0))) =
      M * (T * γ * w p * ((if p = q then 1 else 0) * w q) - T * (if p = q then 1 else 0)) 
      - M * (α * w p * γ * w p * (w q * w q) - α * w p * ((if p = q then 1 else 0) * w q) + β * γ * w p * ((if p = q then 1 else 0) * w q) - β * (if p = q then 1 else 0)
          - f * w p * γ * w p * (a q * w q) + f * w p * ((if p = q then 1 else 0) * a q) + f * b p * γ * w p * (w q * w q) - f * b p * ((if p = q then 1 else 0) * w q)) := by
    intro q
    by_cases h : p = q
    · subst h; simp; ring
    · simp [h]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [ite_mul, Finset.sum_ite_eq]
  have : ∑ i, w i * w i = ∑ q, w q ^ 2 := by simp [sq]
  rw [this]
  ring

theorem contract_formula {d : ℕ} (w a b : Fin d → ℝ) (M γ α β f T : ℝ)
    (hγ : γ * ∑ p, w p ^ 2 = d) :
    ∑ p, ∑ q, ((T * (if p = q then 1 else 0)) - (α * w p * w q + β * (if p = q then 1 else 0) - f * w p * a q + f * w q * b p)) * (M * (γ * w p * w q - (if p = q then 1 else 0)))
    = M * ((d : ℝ) - 1) * (-α * ∑ p, w p ^ 2 + f * (∑ p, a p * w p - ∑ p, b p * w p)) := by
  simp only [sum_q_formula]
  set R := ∑ q, w q ^ 2 with hR
  set P := ∑ q, a q * w q with hP
  set Q := ∑ q, b q * w q with hQ
  have e : ∀ p, M * (T * (γ * w p ^ 2 - 1)) - M * (α * w p * (γ * w p * R - w p) + β * (γ * w p ^ 2 - 1) - f * w p * (γ * w p * P - a p) + f * b p * (γ * w p * R - w p))
      = (M * T * γ - M * (α * γ * R - α + β * γ - f * γ * P)) * w p ^ 2 + (-(M * f)) * (a p * w p)
        + (-(M * (f * γ * R - f))) * (b p * w p) + (-(M * T) + M * β) := by
    intro p; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← hR, ← hP, ← hQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination M * (T - α * R - β + f * P - f * Q) * hγ

theorem fderiv_apply_vec {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (z h w : Eucl d) :
    fderiv ℝ (fun x => fderiv ℝ f x w) z h = fderiv ℝ (fderiv ℝ f) z h w := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have hc := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z h1.hasFDerivAt
  have e : (fun x => fderiv ℝ f x w) = (⇑(ContinuousLinearMap.apply ℝ ℝ w)) ∘ fderiv ℝ f := rfl
  rw [e, hc.fderiv]
  rfl

theorem sum_pd_mul {d : ℕ} (f : Eucl d → ℝ) (z w : Eucl d) :
    ∑ p, pd f p z * w p = fderiv ℝ f z w := by
  have : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [this]
  simp only [map_sum, map_smul, smul_eq_mul, pd]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem hess_entry (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {w : Eucl d} (hw : w ≠ 0) (p q : Fin d) :
    fderiv ℝ (fderiv ℝ (newtonPot d a)) w (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      newtonConst d a * ((d : ℝ) - 2) * ‖w‖ ^ (-(d : ℝ)) *
        ((d : ℝ) / ‖w‖ ^ 2 * w p * w q - (if p = q then 1 else 0)) := by
  rw [newton_hessian d hd a hw]
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.single_apply]
  congr 1
  by_cases h : p = q
  · subst h; simp; ring
  · have h' : q ≠ p := fun e => h e.symm
    simp [h, h']; ring

theorem sum_sq_eq_norm_sq {d : ℕ} (w : Eucl d) : ∑ p, w p ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

theorem Eblk_hess_sum {d : ℕ} (hd : 3 ≤ d) (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4)
    {A : Torus d → ℝ} (hA : IsSmoothTorus A) {u v : Eucl d} (hw : u - v ≠ 0)
    (hw2 : ‖u - v‖ < 1 / 2) :
    ∑ p, ∑ q, Eblk d ℓ A u v p q *
        fderiv ℝ (fderiv ℝ (newtonPot d a)) (u - v) (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1) =
      newtonConst d a * ((d : ℝ) - 2) * ‖u - v‖ ^ (-(d : ℝ)) * ((d : ℝ) - 1) *
        (4 * (‖u - v‖ ^ 2 / ℓ ^ 2) * fprof2 (‖u - v‖ ^ 2 / ℓ ^ 2) * ((Ae A u + Ae A v) / 2) +
          deriv fprof (‖u - v‖ ^ 2 / ℓ ^ 2) *
            (fderiv ℝ (Ae A) u (u - v) - fderiv ℝ (Ae A) v (u - v))) := by
  set w := u - v with hwdef
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hCx : ∀ p q, Cx (Fe d ℓ) (Ae A) u v q p =
      (-(4 / ℓ ^ 2 * fprof2 (‖w‖ ^ 2 / ℓ ^ 2) * ((Ae A u + Ae A v) / 2))) * w p * w q +
        (-(2 * deriv fprof (‖w‖ ^ 2 / ℓ ^ 2) * ((Ae A u + Ae A v) / 2))) *
          (if p = q then 1 else 0) -
        deriv fprof (‖w‖ ^ 2 / ℓ ^ 2) * w p * pd (Ae A) q u +
        deriv fprof (‖w‖ ^ 2 / ℓ ^ 2) * w q * pd (Ae A) p v := by
    intro p q
    simp only [Cx, hwdef.symm, pd_Fe_eq_pd_Gr d ℓ _ hw2, pd_pd_Fe_eq_pd_pd_Gr d ℓ _ _ hw2,
      pd_Gr hℓ, pd_pd_Gr hℓ]
    ring
  have hE : ∀ p q, Eblk d ℓ A u v p q = (∑ c, Cx (Fe d ℓ) (Ae A) u v c c) *
      (if p = q then 1 else 0) - Cx (Fe d ℓ) (Ae A) u v q p := by
    intro p q
    simp only [Eblk, Cmix_eq hℓ hℓ1 hA]
  have hH := fun p q => hess_entry d hd a hw p q
  simp only [hE, hCx, hH]
  have hγ : (d : ℝ) / ‖w‖ ^ 2 * ∑ p, w p ^ 2 = d := by
    rw [sum_sq_eq_norm_sq]; field_simp
  rw [contract_formula w (fun p => pd (Ae A) p u) (fun p => pd (Ae A) p v) _ _ _ _ _ _ hγ]
  simp only [sum_pd_mul, sum_sq_eq_norm_sq]
  field_simp

theorem Ae_le_exp {d : ℕ} {ℓ L A0 : ℝ} (hℓ : 0 < ℓ) (hL : 1 ≤ L) {A : Torus d → ℝ}
    (hW : WeightBound d A A0 ℓ L) (x y : Eucl d) :
    Ae A x ≤ Real.exp (|A0| / (L * ℓ) * ‖x - y‖) * Ae A y := by
  have hLl : 0 < L * ℓ := by positivity
  have hAe : ContDiff ℝ ∞ (Ae A) := Ae_contDiff hW.1
  have hg : ∀ z, HasFDerivAt (fun z => Real.log (Ae A z))
      ((Ae A z)⁻¹ • fderiv ℝ (Ae A) z) z := fun z =>
    ((hAe.differentiable (by simp)) z).hasFDerivAt.log (hW.pos z).ne'
  have hb : ∀ z ∈ (Set.univ : Set (Eucl d)),
      ‖fderiv ℝ (fun z => Real.log (Ae A z)) z‖ ≤ |A0| / (L * ℓ) := by
    intro z _
    rw [(hg z).fderiv, norm_smul, norm_inv, Real.norm_of_nonneg (hW.pos z).le]
    have h1 := hW.2.2.1 z
    have hz := hW.pos z
    calc (Ae A z)⁻¹ * ‖fderiv ℝ (Ae A) z‖ ≤ (Ae A z)⁻¹ * (A0 * Ae A z / (L * ℓ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A0 / (L * ℓ) := by field_simp
      _ ≤ |A0| / (L * ℓ) := div_le_div_of_nonneg_right (le_abs_self _) hLl.le
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hg z).differentiableAt) hb
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs] at h
  have h2 : Real.log (Ae A x) ≤ Real.log (Ae A y) + |A0| / (L * ℓ) * ‖x - y‖ := by
    have := le_abs_self (Real.log (Ae A x) - Real.log (Ae A y))
    linarith
  calc Ae A x = Real.exp (Real.log (Ae A x)) := (Real.exp_log (hW.pos x)).symm
    _ ≤ Real.exp (Real.log (Ae A y) + |A0| / (L * ℓ) * ‖x - y‖) := Real.exp_le_exp.mpr h2
    _ = Real.exp (|A0| / (L * ℓ) * ‖x - y‖) * Ae A y := by
      rw [Real.exp_add, Real.exp_log (hW.pos y)]; ring

theorem diff_grad_bound {d : ℕ} {ℓ L A0 : ℝ} (hℓ : 0 < ℓ) (hL : 1 ≤ L) {A : Torus d → ℝ}
    (hW : WeightBound d A A0 ℓ L) (u v : Eucl d) :
    |fderiv ℝ (Ae A) u (u - v) - fderiv ℝ (Ae A) v (u - v)| ≤
      |A0| * Real.exp (|A0| / (L * ℓ) * ‖u - v‖) * Ae A v / (L * ℓ) ^ 2 * ‖u - v‖ * ‖u - v‖ := by
  have hLl : 0 < L * ℓ := by positivity
  have hAe : ContDiff ℝ ∞ (Ae A) := Ae_contDiff hW.1
  have hAe2 : ContDiff ℝ 2 (Ae A) := hAe.of_le (by simp)
  set w := u - v with hw
  set r := ‖w‖ with hr
  have hd : ∀ x, DifferentiableAt ℝ (fun x => fderiv ℝ (Ae A) x w) x := by
    intro x
    have h1 : DifferentiableAt ℝ (fderiv ℝ (Ae A)) x :=
      ((hAe2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    exact (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp x h1
  have hb : ∀ x ∈ Metric.closedBall v r, ‖fderiv ℝ (fun x => fderiv ℝ (Ae A) x w) x‖ ≤
      |A0| * Real.exp (|A0| / (L * ℓ) * r) * Ae A v / (L * ℓ) ^ 2 * r := by
    intro x hx
    have hxv : ‖x - v‖ ≤ r := by simpa [dist_eq_norm] using hx
    have h2 := hW.2.2.2 x
    have h3 : Ae A x ≤ Real.exp (|A0| / (L * ℓ) * r) * Ae A v :=
      (Ae_le_exp hℓ hL hW x v).trans (by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hW.pos v).le
        exact mul_le_mul_of_nonneg_left hxv (by positivity))
    have h4 : ‖fderiv ℝ (fderiv ℝ (Ae A)) x‖ ≤
        |A0| * (Real.exp (|A0| / (L * ℓ) * r) * Ae A v) / (L * ℓ) ^ 2 := by
      refine h2.trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hW.pos x).le).trans
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    have hAv := hW.pos v
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [fderiv_apply_vec hAe2]
    calc ‖fderiv ℝ (fderiv ℝ (Ae A)) x h w‖
        ≤ ‖fderiv ℝ (fderiv ℝ (Ae A)) x h‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ (Ae A)) x‖ * ‖h‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (|A0| * (Real.exp (|A0| / (L * ℓ) * r) * Ae A v) / (L * ℓ) ^ 2 * ‖h‖) * r := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ = _ := by ring
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) hb
    (convex_closedBall v r) (Metric.mem_closedBall_self (norm_nonneg w))
    (by simp [Metric.mem_closedBall, dist_eq_norm, hw, hr] : u ∈ Metric.closedBall v r)
  rw [Real.norm_eq_abs] at this
  calc _ ≤ _ := this
    _ = _ := by ring

theorem newtonConst_pos {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) : 0 < newtonConst d a := by
  unfold newtonConst
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hg : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

theorem grad_diff_le {d : ℕ} {ℓ L A0 : ℝ} (hℓ : 0 < ℓ) (hL0 : 1 + |A0| * Real.exp |A0| ≤ L)
    {A : Torus d → ℝ} (hW : WeightBound d A A0 ℓ L) (u v : Eucl d)
    (hr : ‖u - v‖ < ℓ) :
    |fderiv ℝ (Ae A) u (u - v) - fderiv ℝ (Ae A) v (u - v)| ≤
      2 * ((Ae A u + Ae A v) / 2) * (‖u - v‖ ^ 2 / ℓ ^ 2) := by
  have hL : 1 ≤ L := by
    have : 0 ≤ |A0| * Real.exp |A0| := by positivity
    linarith
  have hLl : 0 < L * ℓ := by positivity
  have hu := hW.pos u
  have hv := hW.pos v
  set r := ‖u - v‖ with hrdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have h1 := diff_grad_bound hℓ hL hW u v
  rw [← hrdef] at h1
  have hexp : Real.exp (|A0| / (L * ℓ) * r) ≤ Real.exp |A0| := by
    refine Real.exp_le_exp.mpr ?_
    have : r / (L * ℓ) ≤ 1 := by
      rw [div_le_one hLl]; nlinarith
    calc |A0| / (L * ℓ) * r = |A0| * (r / (L * ℓ)) := by ring
      _ ≤ |A0| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |A0| := mul_one _
  set K := |A0| * Real.exp |A0| with hK
  have hK0 : 0 ≤ K := by positivity
  have hKL : K ≤ L ^ 2 := by nlinarith
  have h2 : |A0| * Real.exp (|A0| / (L * ℓ) * r) * Ae A v / (L * ℓ) ^ 2 * r * r ≤
      K * (2 * ((Ae A u + Ae A v) / 2)) / (L * ℓ) ^ 2 * r * r := by
    have : |A0| * Real.exp (|A0| / (L * ℓ) * r) * Ae A v ≤ K * (2 * ((Ae A u + Ae A v) / 2)) := by
      rw [hK]
      have h3 : Ae A v ≤ 2 * ((Ae A u + Ae A v) / 2) := by linarith
      have h4 : |A0| * Real.exp (|A0| / (L * ℓ) * r) ≤ |A0| * Real.exp |A0| :=
        mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      calc |A0| * Real.exp (|A0| / (L * ℓ) * r) * Ae A v
          ≤ |A0| * Real.exp |A0| * Ae A v := mul_le_mul_of_nonneg_right h4 hv.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 0 ≤ r * r := by positivity
    have h6 : 0 < (L * ℓ) ^ 2 := by positivity
    have := div_le_div_of_nonneg_right this h6.le
    nlinarith
  have h3 : K * (2 * ((Ae A u + Ae A v) / 2)) / (L * ℓ) ^ 2 * r * r ≤
      2 * ((Ae A u + Ae A v) / 2) * (r ^ 2 / ℓ ^ 2) := by
    have e : K * (2 * ((Ae A u + Ae A v) / 2)) / (L * ℓ) ^ 2 * r * r =
        (K / L ^ 2) * (2 * ((Ae A u + Ae A v) / 2) * (r ^ 2 / ℓ ^ 2)) := by
      field_simp
    rw [e]
    have : K / L ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hKL
    have hnn : 0 ≤ 2 * ((Ae A u + Ae A v) / 2) * (r ^ 2 / ℓ ^ 2) := by positivity
    nlinarith
  exact h1.trans (h2.trans h3)

theorem Eblk_curvature (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (A0 : ℝ) :
    ∃ L0 c : ℝ, 1 ≤ L0 ∧ 0 < c ∧ ∀ (ℓ L : ℝ) (A : Torus d → ℝ), 0 < ℓ → ℓ ≤ 1 / 4 → L0 ≤ L →
      WeightBound d A A0 ℓ L → ∀ u v : Eucl d, 0 < ‖u - v‖ → ‖u - v‖ ≤ 1 / 4 →
        c * ((A (liftE d u) + A (liftE d v)) / 2) *
            (‖u - v‖ ^ 2 / ℓ ^ 2 * fprof2 (‖u - v‖ ^ 2 / ℓ ^ 2)) * ‖u - v‖ ^ (-(d : ℝ)) ≤
          ∑ p, ∑ q, Eblk d ℓ A u v p q *
            fderiv ℝ (fderiv ℝ (newtonPot d a)) (u - v) (EuclideanSpace.single p 1)
              (EuclideanSpace.single q 1) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : 0 < newtonConst d a * ((d : ℝ) - 2) :=
    mul_pos (newtonConst_pos hd ha) (by linarith)
  refine ⟨1 + |A0| * Real.exp |A0|, newtonConst d a * ((d : ℝ) - 2) * ((d : ℝ) - 1),
    by have : 0 ≤ |A0| * Real.exp |A0| := by positivity
       linarith, mul_pos hκ (by linarith), ?_⟩
  intro ℓ L A hℓ hℓ1 hL hW u v hr0 hr1
  have hL1 : 1 ≤ L := by
    have : 0 ≤ |A0| * Real.exp |A0| := by positivity
    linarith
  have hu := hW.pos u
  have hv := hW.pos v
  rw [Eblk_hess_sum hd a hℓ hℓ1 hW.1 (norm_pos_iff.mp hr0) (by linarith)]
  set r := ‖u - v‖ with hrdef
  set s := r ^ 2 / ℓ ^ 2 with hs
  set Ab := (Ae A u + Ae A v) / 2 with hAb
  have hAb0 : 0 < Ab := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hrpow : 0 ≤ r ^ (-(d : ℝ)) := Real.rpow_nonneg hr0.le _
  have key : s * fprof2 s * Ab ≤ 4 * s * fprof2 s * Ab +
      deriv fprof s * (fderiv ℝ (Ae A) u (u - v) - fderiv ℝ (Ae A) v (u - v)) := by
    by_cases hs1 : 1 ≤ s
    · rw [deriv_fprof_eq_zero hs1, fprof2_eq_zero hs1]; simp
    · have hs1 := not_le.mp hs1
      have hrl : r < ℓ := by
        by_contra hcon
        have : ℓ ≤ r := not_lt.mp hcon
        have : ℓ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hℓ.le this 2
        have : 1 ≤ s := by rw [hs, le_div_iff₀ (by positivity)]; linarith
        linarith
      have hΔ := grad_diff_le hℓ hL hW u v hrl
      rw [← hrdef, ← hs, ← hAb] at hΔ
      have hf2 : fprof2 s = 20 * (1 - s) ^ 3 := by simp [fprof2, hs1]
      have hf1 : deriv fprof s = -(5 * (1 - s) ^ 4) := by
        rw [deriv_fprof, max_eq_left (by linarith)]
      have h0 : 0 ≤ 1 - s := by linarith
      have h1 : 1 - s ≤ 1 := by linarith
      have hf1' : |deriv fprof s| ≤ fprof2 s / 4 := by
        rw [hf1, hf2, abs_neg, abs_of_nonneg (by positivity)]
        have : (1 - s) ^ 4 ≤ (1 - s) ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
        linarith
      have hf2nn : 0 ≤ fprof2 s := by rw [hf2]; positivity
      have hprod : |deriv fprof s *
          (fderiv ℝ (Ae A) u (u - v) - fderiv ℝ (Ae A) v (u - v))| ≤ fprof2 s / 4 * (2 * Ab * s) := by
        rw [abs_mul]
        exact mul_le_mul hf1' hΔ (abs_nonneg _) (by positivity)
      have := (abs_le.mp hprod).1
      nlinarith [mul_nonneg (mul_nonneg hs0 hf2nn) hAb0.le]
  have hfac : 0 ≤ newtonConst d a * ((d : ℝ) - 2) * r ^ (-(d : ℝ)) * ((d : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hκ.le hrpow) (by linarith)
  have := mul_le_mul_of_nonneg_left key hfac
  calc _ = newtonConst d a * ((d : ℝ) - 2) * ((d : ℝ) - 1) * r ^ (-(d : ℝ)) * (s * fprof2 s * Ab) := by
        simp only [hAb, hs, Ae]; ring
    _ = newtonConst d a * ((d : ℝ) - 2) * r ^ (-(d : ℝ)) * ((d : ℝ) - 1) * (s * fprof2 s * Ab) := by ring
    _ ≤ _ := this

theorem Eblk_curvature_annulus (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (A0 : ℝ) :
    ∃ L0 c : ℝ, 1 ≤ L0 ∧ 0 < c ∧ ∀ (ℓ L : ℝ) (A : Torus d → ℝ), 0 < ℓ → ℓ ≤ 1 / 4 → L0 ≤ L →
      WeightBound d A A0 ℓ L → ∀ u v : Eucl d, ℓ / 4 ≤ ‖u - v‖ → ‖u - v‖ ≤ ℓ / 2 →
        c * ((A (liftE d u) + A (liftE d v)) / 2) * ‖u - v‖ ^ (-(d : ℝ)) ≤
          ∑ p, ∑ q, Eblk d ℓ A u v p q *
            fderiv ℝ (fderiv ℝ (newtonPot d a)) (u - v) (EuclideanSpace.single p 1)
              (EuclideanSpace.single q 1) := by
  obtain ⟨L0, c, hL0, hc, H⟩ := Eblk_curvature d hd a ha A0
  refine ⟨L0, c * (135 / 256), hL0, by positivity, ?_⟩
  intro ℓ L A hℓ hℓ1 hL hW u v h1 h2
  have hr0 : 0 < ‖u - v‖ := lt_of_lt_of_le (by positivity) h1
  have hr1 : ‖u - v‖ ≤ 1 / 4 := by linarith
  have key := H ℓ L A hℓ hℓ1 hL hW u v hr0 hr1
  set r := ‖u - v‖ with hrdef
  set s := r ^ 2 / ℓ ^ 2 with hs
  have hs1 : 1 / 16 ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]; nlinarith
  have hs2 : s ≤ 1 / 4 := by
    rw [hs, div_le_iff₀ (by positivity)]; nlinarith
  have hf : fprof2 s = 20 * (1 - s) ^ 3 := by
    have : s < 1 := by linarith
    simp [fprof2, this]
  have hsf : 135 / 256 ≤ s * fprof2 s := by
    rw [hf]
    have h3 : (3 / 4 : ℝ) ≤ 1 - s := by linarith
    have h4 : (3 / 4 : ℝ) ^ 3 ≤ (1 - s) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
    nlinarith
  have hAb : 0 ≤ (A (liftE d u) + A (liftE d v)) / 2 := by
    have := hW.pos u; have := hW.pos v; unfold Ae at *; positivity
  have hrp : 0 ≤ r ^ (-(d : ℝ)) := Real.rpow_nonneg hr0.le _
  have hcc : 0 ≤ c * ((A (liftE d u) + A (liftE d v)) / 2) * r ^ (-(d : ℝ)) := by positivity
  calc c * (135 / 256) * ((A (liftE d u) + A (liftE d v)) / 2) * r ^ (-(d : ℝ))
      = (c * ((A (liftE d u) + A (liftE d v)) / 2) * r ^ (-(d : ℝ))) * (135 / 256) := by ring
    _ ≤ (c * ((A (liftE d u) + A (liftE d v)) / 2) * r ^ (-(d : ℝ))) * (s * fprof2 s) :=
        mul_le_mul_of_nonneg_left hsf hcc
    _ = c * ((A (liftE d u) + A (liftE d v)) / 2) * (s * fprof2 s) * r ^ (-(d : ℝ)) := by ring
    _ ≤ _ := key

end

end UniformLSI.Lib.Mobile
