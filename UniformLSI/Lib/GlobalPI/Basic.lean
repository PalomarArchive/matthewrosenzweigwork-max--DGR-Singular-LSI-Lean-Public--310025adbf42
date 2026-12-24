module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Defs
public import UniformLSI.Frozen.GradientGraphClosure

/-!
# Law invariances and the closure step for the global Poincaré inequality

* `repLaw_congr_ae`: an a.e. change of the densities `q_i` does not change the law;
* `repLaw_add_const`: a constant shift of the kernel does not change the law;
* `isClosed_variance_le`, `variance_le_of_mem_closure`: a Poincaré inequality for smooth tests
  extends to the closure of the smooth gradient graph.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.GlobalPI

open UniformLSI UniformLSI.Lib.ReplGap

variable {d N : ℕ}

/-! ### Invariances of the law -/

/-- An a.e. change of the densities does not change the law. -/
theorem repLaw_congr_ae (g : Torus d → ℝ) (β : ℝ) {q q' : Fin N → Torus d → ℝ}
    (h : ∀ i, q i =ᵐ[torusHaar d] q' i) : repLaw g β q = repLaw g β q' := by
  have hX : ∀ᵐ X ∂configHaar d N, ∀ i, q i (X i) = q' i (X i) := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => torusHaar d) (i := i)).eventually
      (h i)
  have hW : (fun X => gibbsWeight g β q X) =ᵐ[configHaar d N] fun X => gibbsWeight g β q' X := by
    filter_upwards [hX] with X hX
    unfold gibbsWeight
    simp only [hX]
  unfold repLaw
  rw [integral_congr_ae hW]
  refine withDensity_congr_ae ?_
  filter_upwards [hW] with X hX
  rw [hX]

/-- The pair energy of a shifted kernel. -/
theorem pairEnergy_add_const (g : Torus d → ℝ) (c : ℝ) (X : Config d N) :
    pairEnergy (fun z => g z + c) X =
      pairEnergy g X + c * pairEnergy (fun _ : Torus d => (1 : ℝ)) X := by
  unfold pairEnergy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- A constant shift of the kernel does not change the law. -/
theorem repLaw_add_const (g : Torus d → ℝ) (c β : ℝ) (q : Fin N → Torus d → ℝ) :
    repLaw (fun z => g z + c) β q = repLaw g β q := by
  set K := pairEnergy (fun _ : Torus d => (1 : ℝ)) (0 : Config d N) with hK
  set l := Real.exp (-(β / N) * (c * K)) with hl
  have hW : ∀ X, gibbsWeight (fun z => g z + c) β q X = l * gibbsWeight g β q X := by
    intro X
    have hKX : pairEnergy (fun _ : Torus d => (1 : ℝ)) X = K := rfl
    unfold gibbsWeight
    rw [pairEnergy_add_const, hKX, hl, mul_add, Real.exp_add]
    ring
  have hl0 : l ≠ 0 := (Real.exp_pos _).ne'
  unfold repLaw
  simp_rw [hW]
  rw [integral_const_mul]
  congr 1
  funext X
  rw [mul_div_mul_left _ _ hl0]

/-! ### Variance on `L²` and the closure step -/

section Closure

variable (P : Measure (Config d N)) [IsProbabilityMeasure P]

/-- The variance of an `L²` class, through the inner product. -/
theorem variance_Lp_eq (f : Lp ℝ 2 P) :
    variance (fun X => f X) P = ‖f‖ ^ 2 -
      inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)) f ^ 2 := by
  rw [variance_eq_sub (Lp.memLp f), L2.inner_indicatorConstLp_one, Measure.restrict_univ,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [Pi.pow_apply]
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Closedness of the Poincaré set in the graph space. -/
theorem isClosed_variance_le (C : ℝ) :
    IsClosed {p : Lp ℝ 2 P × Lp (Cover d N) 2 P |
      variance (fun X => p.1 X) P ≤ C * ‖p.2‖ ^ 2} := by
  set e := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
  have hset : {p : Lp ℝ 2 P × Lp (Cover d N) 2 P |
      variance (fun X => p.1 X) P ≤ C * ‖p.2‖ ^ 2} =
      {p : Lp ℝ 2 P × Lp (Cover d N) 2 P | ‖p.1‖ ^ 2 - inner ℝ e p.1 ^ 2 ≤ C * ‖p.2‖ ^ 2} := by
    ext p
    simp only [Set.mem_ofPred_eq, variance_Lp_eq, e]
  rw [hset]
  exact isClosed_le ((continuous_fst.norm.pow 2).sub
    ((continuous_const.inner continuous_fst).pow 2)) (continuous_const.mul (continuous_snd.norm.pow 2))

/-- From smooth tests to the gradient-graph closure. -/
theorem variance_le_of_mem_closure (C : ℝ)
    (hsm : ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
      variance f P ≤ C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P)
    (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P) (hfv : (f, v) ∈ gradientGraphClosure P) :
    variance (fun X => f X) P ≤ C * ‖v‖ ^ 2 := by
  have hsub : smoothGraph P ⊆ {p : Lp ℝ 2 P × Lp (Cover d N) 2 P |
      variance (fun X => p.1 X) P ≤ C * ‖p.2‖ ^ 2} := by
    rintro p ⟨f0, hs, hf, hg, rfl⟩
    show variance (fun X => hf.toLp f0 X) P ≤ C * ‖hg.toLp (labeledGradient f0 hs)‖ ^ 2
    have hv : variance (fun X => hf.toLp f0 X) P = variance f0 P := variance_congr hf.coeFn_toLp
    have hn : ‖hg.toLp (labeledGradient f0 hs)‖ ^ 2 = ∫ X, ‖labeledGradient f0 hs X‖ ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with X hX
      rw [real_inner_self_eq_norm_sq, hX]
    rw [hv, hn]
    exact hsm f0 hs
  unfold gradientGraphClosure at hfv
  have h := closure_minimal hsub (isClosed_variance_le P C) hfv
  rw [Set.mem_ofPred_eq] at h
  exact h

end Closure

end UniformLSI.Lib.GlobalPI
