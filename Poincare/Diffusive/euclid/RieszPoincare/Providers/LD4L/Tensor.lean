import RieszPoincare.Providers.LD4L.Cyl

set_option autoImplicit false

/-!
# `C_c ⊗ C_c` approximation of pair kernels vanishing when one point escapes (E-67, L-a)

`tensorAlg`: the subalgebra of `C(ℝ^d × ℝ^d, ℝ)` of finite sums `∑ aᵢ(x) bᵢ(y)`; it separates
points, so by Stone–Weierstrass (`exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints`)
it is uniformly dense on compacts.  Multiplying by a cutoff `χ(x)χ(y)`, `χ = 1` on `B̄(0,R)`,
`χ = 0` off `B(0,R+1)`, gives `exists_tensor_approx`: a continuous `h` with `|h(x,y)| ≤ η` whenever
`|x| > R` or `|y| > R` is within `η + ε` of a `TensorSum` of `C_c` functions everywhere.  The pair
functional of a `TensorSum` is a cylinder functional (`isCyl_integral_tensor`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace RieszPoincare.Providers.LD4L

open RieszPoincare.Providers.BPFixed

variable {d : ℕ}

/-- Finite sums of `C_c ⊗ C_c`. -/
def TensorSum (T : OneParticle d × OneParticle d → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → OneParticle d → ℝ),
    (∀ i, Continuous (a i) ∧ HasCompactSupport (a i) ∧ Continuous (b i) ∧
      HasCompactSupport (b i)) ∧
    ∀ p, T p = ∑ i, a i p.1 * b i p.2

/-- The algebra of finite sums of continuous tensors. -/
def tensorAlg : Subalgebra ℝ C(OneParticle d × OneParticle d, ℝ) where
  carrier := {F | ∃ (ι : Type) (_ : Fintype ι) (a b : ι → OneParticle d → ℝ),
    (∀ i, Continuous (a i) ∧ Continuous (b i)) ∧ ∀ p, F p = ∑ i, a i p.1 * b i p.2}
  mul_mem' := by
    rintro F G ⟨ι, _, a, b, hab, hF⟩ ⟨κ, _, a', b', hab', hG⟩
    refine ⟨ι × κ, inferInstance, fun q x => a q.1 x * a' q.2 x, fun q y => b q.1 y * b' q.2 y,
      fun q => ⟨(hab q.1).1.mul (hab' q.2).1, (hab q.1).2.mul (hab' q.2).2⟩, fun p => ?_⟩
    rw [ContinuousMap.mul_apply, hF, hG, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  add_mem' := by
    rintro F G ⟨ι, _, a, b, hab, hF⟩ ⟨κ, _, a', b', hab', hG⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim b b', ?_, fun p => ?_⟩
    · rintro (i | j)
      · exact hab i
      · exact hab' j
    · rw [ContinuousMap.add_apply, hF, hG, Fintype.sum_sum_type]
      simp
  algebraMap_mem' := by
    intro r
    refine ⟨Unit, inferInstance, fun _ _ => r, fun _ _ => 1,
      fun _ => ⟨continuous_const, continuous_const⟩, fun p => ?_⟩
    simp

theorem tensorAlg_separatesPoints : (tensorAlg (d := d)).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
    refine ⟨fun z => dist z.2 q.2, ⟨⟨fun z => dist z.2 q.2, by fun_prop⟩,
      ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => dist y q.2,
        fun _ => ⟨continuous_const, by fun_prop⟩, fun z => by simp⟩, rfl⟩, ?_⟩
    simpa using h2
  · refine ⟨fun z => dist z.1 q.1, ⟨⟨fun z => dist z.1 q.1, by fun_prop⟩,
      ⟨Unit, inferInstance, fun _ x => dist x q.1, fun _ _ => 1,
        fun _ => ⟨by fun_prop, continuous_const⟩, fun z => by simp⟩, rfl⟩, ?_⟩
    simpa using h1

/-- The plateau cutoff `min 1 (max 0 (R + 1 − |x|))`. -/
noncomputable def plateau (R : ℝ) (x : OneParticle d) : ℝ := min 1 (max 0 (R + 1 - ‖x‖))

theorem continuous_plateau (R : ℝ) : Continuous (plateau (d := d) R) := by
  unfold plateau; fun_prop

theorem plateau_nonneg (R : ℝ) (x : OneParticle d) : 0 ≤ plateau R x :=
  le_min zero_le_one (le_max_left _ _)

theorem plateau_le_one (R : ℝ) (x : OneParticle d) : plateau R x ≤ 1 := min_le_left _ _

theorem plateau_eq_one {R : ℝ} {x : OneParticle d} (hx : ‖x‖ ≤ R) : plateau R x = 1 := by
  unfold plateau
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem plateau_eq_zero {R : ℝ} {x : OneParticle d} (hx : R + 1 ≤ ‖x‖) : plateau R x = 0 := by
  unfold plateau
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem hasCompactSupport_plateau (R : ℝ) : HasCompactSupport (plateau (d := d) R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : OneParticle d) (R + 1)) fun x hx => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact plateau_eq_zero hx.le

/-- **Tensor approximation.** -/
theorem exists_tensor_approx {h : OneParticle d × OneParticle d → ℝ} (hc : Continuous h)
    {R η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ x y : OneParticle d, (R < ‖x‖ ∨ R < ‖y‖) → |h (x, y)| ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, TensorSum T ∧ ∀ p, |h p - T p| ≤ η + ε := by
  set K : Set (OneParticle d × OneParticle d) :=
    closedBall (0 : OneParticle d) (R + 1) ×ˢ closedBall (0 : OneParticle d) (R + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨g, hgA, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    tensorAlg_separatesPoints ⟨h, hc⟩ hK hε
  obtain ⟨ι, _, a, b, hab, hgeq⟩ := hgA
  set χ := plateau (d := d) R
  refine ⟨fun p => ∑ i, (a i p.1 * χ p.1) * (b i p.2 * χ p.2), ⟨ι, inferInstance,
    fun i x => a i x * χ x, fun i y => b i y * χ y, fun i => ⟨(hab i).1.mul (continuous_plateau R),
      (hasCompactSupport_plateau R).mul_left, (hab i).2.mul (continuous_plateau R),
      (hasCompactSupport_plateau R).mul_left⟩, fun p => rfl⟩, fun p => ?_⟩
  obtain ⟨x, y⟩ := p
  have hT : (∑ i, (a i x * χ x) * (b i y * χ y)) = χ x * χ y * g (x, y) := by
    rw [hgeq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only
  rw [hT]
  have hχx0 := plateau_nonneg R x; have hχx1 := plateau_le_one R x
  have hχy0 := plateau_nonneg R y; have hχy1 := plateau_le_one R y
  have hχχ0 : 0 ≤ χ x * χ y := mul_nonneg hχx0 hχy0
  have hχχ1 : χ x * χ y ≤ 1 := mul_le_one₀ hχx1 hχy0 hχy1
  have hsplit : h (x, y) - χ x * χ y * g (x, y) =
      h (x, y) * (1 - χ x * χ y) + χ x * χ y * (h (x, y) - g (x, y)) := by ring
  -- the error inside `K`
  have hin : (x, y) ∈ K → χ x * χ y * |h (x, y) - g (x, y)| ≤ ε := by
    intro hp
    have := hg (x, y) hp
    rw [Real.norm_eq_abs, abs_sub_comm] at this
    calc χ x * χ y * |h (x, y) - g (x, y)| ≤ 1 * ε :=
          mul_le_mul hχχ1 this.le (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hχχ1), abs_of_nonneg hχχ0]
  by_cases hR : ‖x‖ ≤ R ∧ ‖y‖ ≤ R
  · rw [show χ x = 1 from plateau_eq_one hR.1, show χ y = 1 from plateau_eq_one hR.2]
    have hp : (x, y) ∈ K := ⟨by rw [mem_closedBall, dist_zero_right]; linarith,
      by rw [mem_closedBall, dist_zero_right]; linarith⟩
    have := hin hp
    rw [show χ x = 1 from plateau_eq_one hR.1, show χ y = 1 from plateau_eq_one hR.2] at this
    simp only [mul_one, sub_self, mul_zero, one_mul, zero_add] at this ⊢
    linarith
  · have hout : R < ‖x‖ ∨ R < ‖y‖ := by
      by_contra hc'; push Not at hc'; exact hR hc'
    have h1 : |h (x, y)| * (1 - χ x * χ y) ≤ η :=
      (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (hη x y hout)
    have h2 : χ x * χ y * |h (x, y) - g (x, y)| ≤ ε := by
      by_cases hp : (x, y) ∈ K
      · exact hin hp
      · have : χ x * χ y = 0 := by
          simp only [K, Set.mem_prod, mem_closedBall, dist_zero_right, not_and_or, not_le] at hp
          rcases hp with hp | hp
          · rw [show χ x = 0 from plateau_eq_zero hp.le, zero_mul]
          · rw [show χ y = 0 from plateau_eq_zero hp.le, mul_zero]
        rw [this, zero_mul]; exact hε.le
    linarith

/-- The pair functional of a `TensorSum` is a cylinder functional. -/
theorem isCyl_integral_tensor {T : OneParticle d × OneParticle d → ℝ} (hT : TensorSum T) :
    IsCyl fun μ => ∫ p, T p ∂(μ.prod μ) := by
  obtain ⟨ι, _, a, b, hab, hTeq⟩ := hT
  refine (isCyl_sum Finset.univ fun i _ =>
    (isCyl_integral (hab i).1 (hab i).2.1).mul (isCyl_integral (hab i).2.2.1 (hab i).2.2.2)).congr
    fun μ hμ => ?_
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hTf : T = fun p => ∑ i, a i p.1 * b i p.2 := funext hTeq
  rw [hTf, integral_finsetSum _ fun i _ =>
    ((hab i).1.integrable_of_hasCompactSupport (hab i).2.1).mul_prod
      ((hab i).2.2.1.integrable_of_hasCompactSupport (hab i).2.2.2)]
  exact Finset.sum_congr rfl fun i _ => integral_prod_mul _ _

theorem TensorSum.integrable {T : OneParticle d × OneParticle d → ℝ} (hT : TensorSum T)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] : Integrable T (μ.prod μ) := by
  obtain ⟨ι, _, a, b, hab, hTeq⟩ := hT
  have hTf : T = fun p => ∑ i, a i p.1 * b i p.2 := funext hTeq
  rw [hTf]
  exact integrable_finsetSum _ fun i _ =>
    ((hab i).1.integrable_of_hasCompactSupport (hab i).2.1).mul_prod
      ((hab i).2.2.1.integrable_of_hasCompactSupport (hab i).2.2.2)

end RieszPoincare.Providers.LD4L
