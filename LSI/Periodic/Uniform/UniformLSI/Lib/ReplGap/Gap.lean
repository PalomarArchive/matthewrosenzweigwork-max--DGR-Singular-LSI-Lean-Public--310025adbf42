module

public import Mathlib
public import UniformLSI.Lib.ReplGap.SeqOp

/-!
# Replacement dynamics: the finite gap

The overlap of the sweep densities started at two configurations (`overlap_mass_ge`), the
comparison of `Var_P` with the sweep (`varP_le_seqOp`), the telescoping bound on the sweep
(`integral_seqOp_le`), and the finite-`N` gap (`finite_gap`).
-/

@[expose] public section

open MeasureTheory Filter

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-! ### Integrals against `∏ q_k` -/

/-- `∏_{k ≠ a} q_k(X_k)`. -/
noncomputable def restQ (q : Fin N → Torus d → ℝ) (a : Fin N) (X : Config d N) : ℝ :=
  ∏ k ∈ Finset.univ.erase a, q k (X k)

/-- `1[a < b] ∏ q · g(y_a - y_b)`. -/
noncomputable def pairTerm (g : Torus d → ℝ) (q : Fin N → Torus d → ℝ) (a b : Fin N)
    (y : Config d N) : ℝ :=
  if a < b then (∏ k, q k (y k)) * g (y a - y b) else 0

/-- `1[i < j] ∏ q · g(y_i - x_j)`. -/
noncomputable def crossTerm (g : Torus d → ℝ) (q : Fin N → Torus d → ℝ) (x : Config d N)
    (i j : Fin N) (y : Config d N) : ℝ :=
  if i < j then (∏ k, q k (y k)) * g (y i - x j) else 0

section Prod

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem prodq_update (a : Fin N) (X : Config d N) (z : Torus d) :
    ∏ k, q k (Function.update X a z k) = q a z * restQ q a X := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  unfold restQ
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem bm_restQ (hs : Std g β q qp) (a : Fin N) : BM (fun X : Config d N => restQ q a X) :=
  BM.prod _ fun k _ => ⟨(hs.qm k).comp (measurable_pi_apply k), qp, fun X => by
    rw [abs_of_nonneg (hs.q0 k _)]; exact hs.qle k _⟩

theorem restQ_nonneg (hs : Std g β q qp) (a : Fin N) (X : Config d N) : 0 ≤ restQ q a X :=
  Finset.prod_nonneg fun k _ => hs.q0 k _

theorem integral_restQ (hs : Std g β q qp) (a : Fin N) :
    ∫ X, restQ q a X ∂configHaar d N = 1 := by
  have h := integral_update a ((bm_prodq hs.qm hs.q0 hs.qle).integrable (μ := configHaar d N))
  rw [integral_prodq hs.q1] at h
  simp_rw [prodq_update, integral_mul_const, hs.q1, one_mul] at h
  exact h.symm

theorem integral_q_mul_g (hs : Std g β q qp) (a : Fin N) (x : Torus d) :
    Integrable (fun z => q a z * g (z - x)) (torusHaar d) ∧
      ∫ z, q a z * g (z - x) ∂torusHaar d ≤ qp * ∫ z, g z ∂torusHaar d := by
  have hgx : Integrable (fun z => g (z - x)) (torusHaar d) := hs.gi.comp_sub_right x
  have hi : Integrable (fun z => q a z * g (z - x)) (torusHaar d) :=
    hgx.bdd_mul (hs.qm a).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hs.q0 a z)]; exact hs.qle a z)
  refine ⟨hi, ?_⟩
  rw [← integral_sub_right_eq_self g x, ← integral_const_mul]
  exact integral_mono hi (hgx.const_mul qp) fun z =>
    mul_le_mul_of_nonneg_right (hs.qle a z) (hs.g0 _)

/-- `∫ ∏ q_k(y_k) g(y_a - c(y)) dy ≤ q⁺ ‖g‖₁` when `c` does not depend on `y_a`. -/
theorem integral_prodq_mul_g (hs : Std g β q qp) (a : Fin N) {c : Config d N → Torus d}
    (hc : Measurable c) (hca : ∀ X z, c (Function.update X a z) = c X) :
    Integrable (fun y => (∏ k, q k (y k)) * g (y a - c y)) (configHaar d N) ∧
      ∫ y, (∏ k, q k (y k)) * g (y a - c y) ∂configHaar d N ≤
        qp * ∫ z, g z ∂torusHaar d := by
  have hmp := measurePreserving_update (d := d) a
  have hFm : Measurable fun y : Config d N => (∏ k, q k (y k)) * g (y a - c y) :=
    (measurable_prodq hs.qm).mul (hs.gm.comp ((measurable_pi_apply a).sub hc))
  have hFφ : ∀ (X : Config d N) (z : Torus d),
      (∏ k, q k (Function.update X a z k)) *
        g (Function.update X a z a - c (Function.update X a z)) =
      restQ q a X * (q a z * g (z - c X)) := fun X z => by
    rw [prodq_update, Function.update_self, hca]
    ring
  have hGi : Integrable (fun p : Config d N × Torus d => qp ^ N * g (p.2 - c p.1))
      ((configHaar d N).prod (torusHaar d)) := by
    refine Integrable.const_mul ?_ _
    have haesm : AEStronglyMeasurable (fun p : Config d N × Torus d => g (p.2 - c p.1))
        ((configHaar d N).prod (torusHaar d)) :=
      (hs.gm.comp (measurable_snd.sub (hc.comp measurable_fst))).aestronglyMeasurable
    refine (integrable_prod_iff haesm).2
      ⟨Eventually.of_forall fun X => hs.gi.comp_sub_right (c X), ?_⟩
    have : (fun X : Config d N => ∫ z, ‖g (z - c X)‖ ∂torusHaar d) =
        fun _ => ∫ z, g z ∂torusHaar d := by
      funext X
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hs.g0 _)]
      exact integral_sub_right_eq_self g (c X)
    simp only at this ⊢
    rw [this]
    exact integrable_const _
  have hFφi : Integrable (fun p : Config d N × Torus d =>
      (∏ k, q k (Function.update p.1 a p.2 k)) *
        g (Function.update p.1 a p.2 a - c (Function.update p.1 a p.2)))
      ((configHaar d N).prod (torusHaar d)) := by
    refine hGi.mono' (hFm.comp (measurable_update_pair a)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have hprod := prodq_le hs.q0 hs.qle (Function.update p.1 a p.2)
    have hnn := prodq_nonneg hs.q0 (Function.update p.1 a p.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (hs.g0 _)), Function.update_self,
      hca]
    exact mul_le_mul_of_nonneg_right hprod (hs.g0 _)
  have hFi : Integrable (fun y : Config d N => (∏ k, q k (y k)) * g (y a - c y))
      (configHaar d N) := by
    have := (integrable_map_measure hFm.aestronglyMeasurable
      hmp.measurable.aemeasurable).2 hFφi
    rwa [hmp.map_eq] at this
  refine ⟨hFi, ?_⟩
  rw [integral_update a hFi]
  have hR := bm_restQ hs a
  calc ∫ X, ∫ z, (∏ k, q k (Function.update X a z k)) *
        g (Function.update X a z a - c (Function.update X a z)) ∂torusHaar d ∂configHaar d N
      ≤ ∫ X, restQ q a X * (qp * ∫ z, g z ∂torusHaar d) ∂configHaar d N := by
        refine integral_mono hFφi.integral_prod_left (hR.integrable.mul_const _) fun X => ?_
        simp only [hFφ]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_q_mul_g hs a (c X)).2 (restQ_nonneg hs a X)
    _ = qp * ∫ z, g z ∂torusHaar d := by rw [integral_mul_const, integral_restQ hs a, one_mul]

theorem pairTerm_spec (hs : Std g β q qp) (a b : Fin N) :
    Integrable (pairTerm g q a b) (configHaar d N) ∧
      ∫ y, pairTerm g q a b y ∂configHaar d N ≤
        if a < b then qp * ∫ z, g z ∂torusHaar d else 0 := by
  unfold pairTerm
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte]
    exact integral_prodq_mul_g hs a (measurable_pi_apply b)
      fun X z => Function.update_of_ne (ne_of_lt hab).symm z X
  · simp only [hab, ↓reduceIte, integral_zero, le_refl, and_true]
    exact integrable_zero _ _ _

theorem crossTerm_spec (hs : Std g β q qp) (x : Config d N) (i j : Fin N) :
    Integrable (crossTerm g q x i j) (configHaar d N) ∧
      ∫ y, crossTerm g q x i j y ∂configHaar d N ≤
        if i < j then qp * ∫ z, g z ∂torusHaar d else 0 := by
  unfold crossTerm
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact integral_prodq_mul_g hs i (c := fun _ => x j) measurable_const fun _ _ => rfl
  · simp only [hij, ↓reduceIte, integral_zero, le_refl, and_true]
    exact integrable_zero _ _ _

end Prod

/-! ### Counting pairs -/

theorem sum_sum_ite_lt (c : ℝ) :
    (∑ a : Fin N, ∑ b : Fin N, if a < b then c else 0) = c * (N * (N - 1) / 2) := by
  have h1 : (∑ a : Fin N, ∑ b : Fin N, if b < a then (1 : ℝ) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, if a < b then (1 : ℝ) else 0 := Finset.sum_comm
  have h2 : (∑ a : Fin N, ∑ b : Fin N, if a = b then (1 : ℝ) else 0) = N := by simp
  have h3 : ∀ a b : Fin N, (if a < b then (1 : ℝ) else 0) + (if b < a then 1 else 0) +
      (if a = b then 1 else 0) = 1 := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h4 : (∑ a : Fin N, ∑ b : Fin N, ((if a < b then (1 : ℝ) else 0) +
      (if b < a then 1 else 0) + (if a = b then 1 else 0))) = N * N := by
    simp_rw [h3]; simp
  simp only [Finset.sum_add_distrib] at h4
  rw [h1, h2] at h4
  calc (∑ a : Fin N, ∑ b : Fin N, if a < b then c else 0)
      = ∑ a : Fin N, ∑ b : Fin N, c * (if a < b then (1 : ℝ) else 0) := by
        simp only [mul_ite, mul_one, mul_zero]
    _ = c * ∑ a : Fin N, ∑ b : Fin N, (if a < b then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ = c * (N * (N - 1) / 2) := by
        congr 1
        linear_combination h4 / 2

theorem mul_sum_sum_ite (c P : ℝ) (p : Fin N → Fin N → Prop) [DecidableRel p]
    (F : Fin N → Fin N → ℝ) :
    (c * ∑ a, ∑ b, if p a b then F a b else 0) * P =
      c * ∑ a, ∑ b, if p a b then P * F a b else 0 := by
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

/-! ### Overlap of two sweeps -/

section Overlap

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem measurable_crossW (hgm : Measurable g) (x : Config d N) :
    Measurable (fun y : Config d N => crossW g β x y) := by
  unfold crossW
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact hgm.comp ((measurable_pi_apply i).sub measurable_const)
  · simp only [h, ↓reduceIte]
    exact measurable_const

theorem crossW_nonneg (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β) (x y : Config d N) :
    0 ≤ crossW g β x y := by
  unfold crossW
  refine mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact hg0 _
  · exact le_rfl

theorem bm_sweepDens (hs : Std g β q qp) (x x' : Config d N) (s : ℝ) (hs0 : 0 ≤ s) :
    BM (fun y : Config d N => Real.exp (-(β / N * pairEnergy g y) - crossW g β x y -
      s * crossW g β x' y) * ∏ k, q k (y k)) := by
  refine ⟨(((measurable_const.mul (measurable_pairEnergy hs.gm)).neg.sub
    (measurable_crossW hs.gm x)).sub (measurable_const.mul (measurable_crossW hs.gm x'))).exp.mul
      (measurable_prodq hs.qm), qp ^ N, fun y => ?_⟩
  have h1 : Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - s * crossW g β x' y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg (div_nonneg hs.β0 (Nat.cast_nonneg N)) (pairEnergy_nonneg hs.g0 y)
    have := crossW_nonneg hs.g0 hs.β0 x y
    have := mul_nonneg hs0 (crossW_nonneg hs.g0 hs.β0 x' y)
    linarith
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (prodq_nonneg hs.q0 y))]
  calc _ ≤ 1 * ∏ k, q k (y k) := mul_le_mul_of_nonneg_right h1 (prodq_nonneg hs.q0 y)
    _ ≤ qp ^ N := by rw [one_mul]; exact prodq_le hs.q0 hs.qle y

theorem Std.overlap_mass_ge (hs : Std g β q qp) (hN : 1 ≤ N) (x x' : Config d N) :
    Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) ≤
      ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
        ∏ i, q i (y i) ∂configHaar d N := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hP := (bm_prodq (N := N) hs.qm hs.q0 hs.qle).integrable (μ := configHaar d N)
  -- the energy times the reference density, expanded into pair terms
  have hU : ∀ y : Config d N,
      (β / N * pairEnergy g y + crossW g β x y + crossW g β x' y) * ∏ k, q k (y k) =
        β / N * (∑ a, ∑ b, pairTerm g q a b y) + β / N * (∑ i, ∑ j, crossTerm g q x i j y) +
          β / N * (∑ i, ∑ j, crossTerm g q x' i j y) := fun y => by
    rw [add_mul, add_mul]
    unfold pairEnergy crossW pairTerm crossTerm
    rw [mul_sum_sum_ite, mul_sum_sum_ite, mul_sum_sum_ite]
  have hT : Integrable (fun y => ∑ a, ∑ b, pairTerm g q a b y) (configHaar d N) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (pairTerm_spec hs a b).1
  have hC : ∀ z : Config d N, Integrable (fun y => ∑ i, ∑ j, crossTerm g q z i j y)
      (configHaar d N) := fun z =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (crossTerm_spec hs z i j).1
  have hUi : Integrable (fun y : Config d N =>
      (β / N * pairEnergy g y + crossW g β x y + crossW g β x' y) * ∏ k, q k (y k))
      (configHaar d N) := by
    simp_rw [hU]
    exact ((hT.const_mul _).add ((hC x).const_mul _)).add ((hC x').const_mul _)
  have hKg : 0 ≤ qp * ∫ z, g z ∂torusHaar d :=
    mul_nonneg ((hs.q0 ⟨0, hN⟩ 0).trans (hs.qle ⟨0, hN⟩ 0)) (integral_nonneg hs.g0)
  have hsumT : ∫ y, ∑ a, ∑ b, pairTerm g q a b y ∂configHaar d N ≤
      qp * (∫ z, g z ∂torusHaar d) * (N * (N - 1) / 2) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (pairTerm_spec hs a b).1,
      ← sum_sum_ite_lt]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (pairTerm_spec hs a b).1]
    exact Finset.sum_le_sum fun b _ => (pairTerm_spec hs a b).2
  have hsumC : ∀ z : Config d N, ∫ y, ∑ i, ∑ j, crossTerm g q z i j y ∂configHaar d N ≤
      qp * (∫ z, g z ∂torusHaar d) * (N * (N - 1) / 2) := fun z => by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (crossTerm_spec hs z i j).1, ← sum_sum_ite_lt]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (crossTerm_spec hs z i j).1]
    exact Finset.sum_le_sum fun j _ => (crossTerm_spec hs z i j).2
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ y, (β / N * pairEnergy g y + crossW g β x y + crossW g β x' y) *
      ∏ k, q k (y k) ∂configHaar d N := ⟨_, rfl⟩
  have hAle : A ≤ 3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2 := by
    rw [hA]
    simp_rw [hU]
    have i1 : Integrable (fun y => β / N * ∑ a, ∑ b, pairTerm g q a b y) (configHaar d N) :=
      hT.const_mul _
    have i2 : Integrable (fun y => β / N * ∑ i, ∑ j, crossTerm g q x i j y) (configHaar d N) :=
      (hC x).const_mul _
    have i3 : Integrable (fun y => β / N * ∑ i, ∑ j, crossTerm g q x' i j y) (configHaar d N) :=
      (hC x').const_mul _
    have i12 : Integrable (fun y => β / N * ∑ a, ∑ b, pairTerm g q a b y +
        β / N * ∑ i, ∑ j, crossTerm g q x i j y) (configHaar d N) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul]
    have hβN : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
    have e1 := mul_le_mul_of_nonneg_left hsumT hβN
    have e2 := mul_le_mul_of_nonneg_left (hsumC x) hβN
    have e3 := mul_le_mul_of_nonneg_left (hsumC x') hβN
    have e4 : β / N * (qp * (∫ z, g z ∂torusHaar d) * (N * (N - 1) / 2)) =
        β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2 := by
      field_simp
    linarith
  -- Jensen: e^{-U} ≥ e^{-A} (1 + A - U)
  have hm := bm_sweepDens hs x x' 1 zero_le_one
  have hpt : ∀ y : Config d N, (∏ k, q k (y k)) * (Real.exp (-A) * (1 + A)) - Real.exp (-A) *
      ((β / N * pairEnergy g y + crossW g β x y + crossW g β x' y) * ∏ k, q k (y k)) ≤
        Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
          ∏ i, q i (y i) := fun y => by
    set U := β / N * pairEnergy g y + crossW g β x y + crossW g β x' y
    have h := Real.add_one_le_exp (A - U)
    have h2 : Real.exp (-A) * (A - U + 1) ≤ Real.exp (-U) := by
      calc Real.exp (-A) * (A - U + 1) ≤ Real.exp (-A) * Real.exp (A - U) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = Real.exp (-U) := by rw [← Real.exp_add]; ring_nf
    have hU' : -(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y = -U := by ring
    rw [hU']
    have := mul_le_mul_of_nonneg_right h2 (prodq_nonneg hs.q0 y)
    linarith
  have hint : ∫ y, ((∏ k, q k (y k)) * (Real.exp (-A) * (1 + A)) - Real.exp (-A) *
      ((β / N * pairEnergy g y + crossW g β x y + crossW g β x' y) * ∏ k, q k (y k)))
        ∂configHaar d N = Real.exp (-A) := by
    rw [integral_sub (hP.mul_const _) (hUi.const_mul _), integral_mul_const, integral_const_mul,
      integral_prodq hs.q1, ← hA]
    ring
  have hlow : Real.exp (-A) ≤ ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y -
      crossW g β x' y) * ∏ i, q i (y i) ∂configHaar d N := by
    rw [← hint]
    refine integral_mono ((hP.mul_const _).sub (hUi.const_mul _)) ?_ hpt
    simpa using hm.integrable (μ := configHaar d N)
  exact (Real.exp_le_exp.2 (neg_le_neg hAle)).trans hlow

end Overlap

/-! ### Variance against the sweep -/

theorem integral_integral_sq_sub {P : Measure (Config d N)} [IsProbabilityMeasure P]
    {f : Config d N → ℝ} (hf : BM f) :
    ∫ x, ∫ x', (f x' - f x) ^ 2 ∂P ∂P = 2 * varP P f := by
  have h1 := integral_integral_weight_sq (μ := P) (BM.const 1) hf
  have h2 := integral_weight_sq_sub' (μ := P) (BM.const 1) hf (∫ x, f x ∂P)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1 h2
  unfold varP
  rw [h1, h2]
  ring

section Var

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem Std.bm_sweep (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    BM (fun x => seqOp g β q (fun y => (f x - f y) ^ 2) x) :=
  (bm_foldOp_param hs (List.finRange N) (α := Config d N) (H := fun x y => (f x - f y) ^ 2)
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow 2)).comp
    (measurable_id.prodMk measurable_id)

theorem Std.sweep_pair (hs : Std g β q qp) (hN : 1 ≤ N) {f : Config d N → ℝ} (hf : BM f)
    (x x' : Config d N) :
    Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) * (f x' - f x) ^ 2 ≤
      2 * seqOp g β q (fun y => (f x - f y) ^ 2) x +
        2 * seqOp g β q (fun y => (f x' - f y) ^ 2) x' := by
  have hov := hs.overlap_mass_ge hN x x'
  have hm := bm_sweepDens hs x x' 1 zero_le_one
  have hmx := bm_sweepDens hs x x' 0 le_rfl
  have hmx' := bm_sweepDens hs x' x 0 le_rfl
  simp only [one_mul, zero_mul, sub_zero] at hm hmx hmx'
  have hFx : BM (fun y => (f x - f y) ^ 2) := ((BM.const (f x)).sub hf).pow 2
  have hFx' : BM (fun y => (f x' - f y) ^ 2) := ((BM.const (f x')).sub hf).pow 2
  have hgx := hs.seqOp_ge hFx (fun _ => sq_nonneg _) x
  have hgx' := hs.seqOp_ge hFx' (fun _ => sq_nonneg _) x'
  have hW := crossW_nonneg hs.g0 hs.β0 x
  have hW' := crossW_nonneg hs.g0 hs.β0 x'
  calc Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) * (f x' - f x) ^ 2
      ≤ (∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
          ∏ i, q i (y i) ∂configHaar d N) * (f x' - f x) ^ 2 :=
        mul_le_mul_of_nonneg_right hov (sq_nonneg _)
    _ = ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
          (∏ i, q i (y i)) * (f x' - f x) ^ 2 ∂configHaar d N := (integral_mul_const _ _).symm
    _ ≤ ∫ y, (2 * (Real.exp (-(β / N * pairEnergy g y) - crossW g β x y) *
          (∏ i, q i (y i)) * (f x - f y) ^ 2) +
          2 * (Real.exp (-(β / N * pairEnergy g y) - crossW g β x' y) *
          (∏ i, q i (y i)) * (f x' - f y) ^ 2)) ∂configHaar d N := by
        refine integral_mono (hm.mul (BM.const _)).integrable
          (((hmx.mul hFx).const_mul 2).add ((hmx'.mul hFx').const_mul 2)).integrable
          fun y => ?_
        have hP := prodq_nonneg hs.q0 y
        have e1 : Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) ≤
            Real.exp (-(β / N * pairEnergy g y) - crossW g β x y) :=
          Real.exp_le_exp.2 (by linarith [hW' y])
        have e2 : Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) ≤
            Real.exp (-(β / N * pairEnergy g y) - crossW g β x' y) :=
          Real.exp_le_exp.2 (by linarith [hW y])
        have hsq : (f x' - f x) ^ 2 ≤ 2 * (f x - f y) ^ 2 + 2 * (f x' - f y) ^ 2 := by
          nlinarith [sq_nonneg (f x + f x' - 2 * f y)]
        have hE := (Real.exp_pos (-(β / N * pairEnergy g y) - crossW g β x y -
          crossW g β x' y)).le
        calc Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
              (∏ i, q i (y i)) * (f x' - f x) ^ 2
            ≤ Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
              (∏ i, q i (y i)) * (2 * (f x - f y) ^ 2 + 2 * (f x' - f y) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg hE hP)
          _ = 2 * (Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
              (∏ i, q i (y i)) * (f x - f y) ^ 2) +
              2 * (Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
              (∏ i, q i (y i)) * (f x' - f y) ^ 2) := by ring
          _ ≤ _ := by
              gcongr
    _ = 2 * ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y) *
          (∏ i, q i (y i)) * (f x - f y) ^ 2 ∂configHaar d N +
        2 * ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x' y) *
          (∏ i, q i (y i)) * (f x' - f y) ^ 2 ∂configHaar d N := by
        rw [integral_add ((hmx.mul hFx).const_mul 2).integrable
          ((hmx'.mul hFx').const_mul 2).integrable, integral_const_mul, integral_const_mul]
    _ ≤ _ := by gcongr

theorem Std.varP_le_seqOp (hs : Std g β q qp) (hN : 1 ≤ N) {f : Config d N → ℝ} (hf : BM f) :
    varP (repLaw g β q) f ≤
      2 / Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) *
        ∫ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ∂repLaw g β q := by
  have := hs.isProb
  set c := Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have hS := hs.bm_sweep hf
  set S := fun x => seqOp g β q (fun y => (f x - f y) ^ 2) x with hSdef
  have hpair : BM (Function.uncurry fun x x' : Config d N => c * (f x' - f x) ^ 2) :=
    (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).pow 2).const_mul c
  have hpair2 : BM (Function.uncurry fun x x' : Config d N => 2 * S x + 2 * S x') :=
    ((hS.comp measurable_fst).const_mul 2).add ((hS.comp measurable_snd).const_mul 2)
  have hout : ∫ x, ∫ x', c * (f x' - f x) ^ 2 ∂repLaw g β q ∂repLaw g β q ≤
      ∫ x, ∫ x', (2 * S x + 2 * S x') ∂repLaw g β q ∂repLaw g β q :=
    integral_mono hpair.integral_right.integrable hpair2.integral_right.integrable fun x =>
      integral_mono (hpair.comp measurable_prodMk_left).integrable
        (hpair2.comp measurable_prodMk_left).integrable fun x' =>
          hs.sweep_pair hN hf x x'
  have hL : ∫ x, ∫ x', c * (f x' - f x) ^ 2 ∂repLaw g β q ∂repLaw g β q =
      c * (2 * varP (repLaw g β q) f) := by
    simp_rw [integral_const_mul]
    rw [integral_integral_sq_sub hf]
  have hR : ∫ x, ∫ x', (2 * S x + 2 * S x') ∂repLaw g β q ∂repLaw g β q =
      4 * ∫ x, S x ∂repLaw g β q := by
    have h1 : ∀ x, ∫ x', (2 * S x + 2 * S x') ∂repLaw g β q =
        2 * S x + 2 * ∫ x', S x' ∂repLaw g β q := fun x => by
      rw [integral_add (integrable_const _) (hS.integrable.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    simp_rw [h1]
    rw [integral_add (hS.integrable.const_mul _) (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    ring
  rw [hL, hR] at hout
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end Var

end UniformLSI.Lib.ReplGap
