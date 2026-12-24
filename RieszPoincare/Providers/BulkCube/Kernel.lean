module

public import RieszPoincare.Providers.BulkCube.Defs

@[expose] public section

/-!
# The ordered displacement kernel `K_X(dV)` (node `lem:periodic-bulk-cube#ordered-displacement`,
App. A, L4665–L4670)

For every configuration `X` the labels are ordered independently in each coordinate `a`,
ties broken by label (`lexBefore X a`). The rank of label `i` in coordinate `a` is `rankR X a i`.
The `a`-th coordinate of `v_i` is drawn uniformly in the interval
`[1/4 + 2γ·rank, 1/4 + 2γ·rank + γ]`, `γ = gam n = 1/(16(n+1))`; these `n` ordered intervals have
length `γ`, mutual gaps `γ`, and lie in `[1/4, 3/8] ⊆ [L_a/4, 3L_a/4]` for every `L_a ∈ [1/2,1]`.
So `K_X` is the uniform law on the box `corner X + box0`, with density `kern X ·` (relative to
`volume box0`), bounded by `1 / volume box0`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.BulkCube

variable {n d : ℕ}

lemma measurable_coord (p : Fin n × Fin d) :
    Measurable fun X : EuclideanSpace ℝ (Fin n × Fin d) => X p :=
  (measurable_pi_apply p).comp (PiLp.continuous_ofLp 2 _).measurable

lemma continuous_coord (p : Fin n × Fin d) :
    Continuous fun X : EuclideanSpace ℝ (Fin n × Fin d) => X p :=
  (continuous_apply p).comp (PiLp.continuous_ofLp 2 _)

@[simp] lemma particle_apply (X : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) (a : Fin d) :
    particle X i a = X (i, a) := rfl

/-- Strict order of labels in coordinate `a`, ties broken by label. -/
def lexBefore (X : EuclideanSpace ℝ (Fin n × Fin d)) (a : Fin d) (i j : Fin n) : Prop :=
  X (i, a) < X (j, a) ∨ (X (i, a) = X (j, a) ∧ i < j)

section Lex

variable (X : EuclideanSpace ℝ (Fin n × Fin d)) (a : Fin d)

lemma lexBefore_irrefl (i : Fin n) : ¬ lexBefore X a i i := by
  simp [lexBefore]

lemma lexBefore_trans {i j k : Fin n} (h1 : lexBefore X a i j) (h2 : lexBefore X a j k) :
    lexBefore X a i k := by
  unfold lexBefore at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

lemma lexBefore_total {i j : Fin n} (hij : i ≠ j) : lexBefore X a i j ∨ lexBefore X a j i := by
  unfold lexBefore
  rcases lt_trichotomy (X (i, a)) (X (j, a)) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hij with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

lemma lexBefore_le {i j : Fin n} (h : lexBefore X a i j) : X (i, a) ≤ X (j, a) := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

lemma measurableSet_lexBefore (a : Fin d) (i j : Fin n) :
    MeasurableSet {X : EuclideanSpace ℝ (Fin n × Fin d) | lexBefore X a i j} := by
  have : {X : EuclideanSpace ℝ (Fin n × Fin d) | lexBefore X a i j} =
      {X | X (i, a) < X (j, a)} ∪ ({X | X (i, a) = X (j, a)} ∩ {_X | i < j}) := by
    ext X; simp [lexBefore]
  rw [this]
  exact (measurableSet_lt (measurable_coord _) (measurable_coord _)).union
    ((measurableSet_eq_fun (f := fun X : EuclideanSpace ℝ (Fin n × Fin d) => X (i, a))
      (g := fun X => X (j, a)) (measurable_coord _) (measurable_coord _)).inter
      (MeasurableSet.const _))

end Lex

open scoped Classical in
/-- Rank of label `i` in coordinate `a` (number of labels before it), as a real number. -/
noncomputable def rankR (X : EuclideanSpace ℝ (Fin n × Fin d)) (a : Fin d) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if lexBefore X a j i then 1 else 0

lemma rankR_nonneg (X : EuclideanSpace ℝ (Fin n × Fin d)) (a : Fin d) (i : Fin n) :
    0 ≤ rankR X a i := by
  classical
  unfold rankR
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

lemma rankR_le (X : EuclideanSpace ℝ (Fin n × Fin d)) (a : Fin d) (i : Fin n) :
    rankR X a i ≤ n - 1 := by
  classical
  unfold rankR
  calc (∑ j : Fin n, if lexBefore X a j i then (1 : ℝ) else 0)
      ≤ ∑ j : Fin n, ((1 : ℝ) - if j = i then 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · subst hj; simp [lexBefore_irrefl]
        · simp only [hj, if_false, sub_zero]; split_ifs <;> norm_num
    _ = n - 1 := by
        rw [Finset.sum_sub_distrib]; simp

lemma rankR_lt (X : EuclideanSpace ℝ (Fin n × Fin d)) (a : Fin d) {i j : Fin n}
    (h : lexBefore X a i j) : rankR X a i + 1 ≤ rankR X a j := by
  classical
  unfold rankR
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      (if lexBefore X a k i then (1 : ℝ) else 0) ≤ if lexBefore X a k j then 1 else 0 := by
    intro k _
    by_cases hk : lexBefore X a k i
    · simp [hk, lexBefore_trans X a hk h]
    · simp only [hk, if_false]; split_ifs <;> norm_num
  have hdiff : (1 : ℝ) ≤ ∑ k : Fin n, ((if lexBefore X a k j then (1 : ℝ) else 0) -
      if lexBefore X a k i then 1 else 0) := by
    have hi := Finset.single_le_sum (f := fun k : Fin n => ((if lexBefore X a k j then (1 : ℝ)
      else 0) - if lexBefore X a k i then 1 else 0)) (fun k hk => sub_nonneg.2 (hle k hk))
      (Finset.mem_univ i)
    simp only [h, if_true, lexBefore_irrefl, if_false, sub_zero] at hi
    exact hi
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

lemma measurable_rankR (a : Fin d) (i : Fin n) :
    Measurable fun X : EuclideanSpace ℝ (Fin n × Fin d) => rankR X a i := by
  classical
  unfold rankR
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_lexBefore a j i) measurable_const measurable_const

/-- `γ = 1/(16(n+1))`: length and mutual gap of the ordered intervals. -/
noncomputable def gam (n : ℕ) : ℝ := 1 / (16 * (n + 1))

lemma gam_pos (n : ℕ) : 0 < gam n := by unfold gam; positivity

lemma gam_mul_le (n : ℕ) : (2 * n + 2) * gam n ≤ 1 / 8 := by
  unfold gam
  rw [div_eq_mul_inv, one_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith

/-- Lower corner of the box of displacement targets: coordinate `(i, a)` is
`1/4 + 2γ · rank_a(i)`. -/
noncomputable def corner (X : EuclideanSpace ℝ (Fin n × Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  WithLp.toLp 2 (fun p => 1 / 4 + 2 * gam n * rankR X p.2 p.1)

lemma measurable_corner : Measurable (corner : EuclideanSpace ℝ (Fin n × Fin d) → _) := by
  unfold corner
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun p =>
    measurable_const.add (measurable_const.mul (measurable_rankR p.2 p.1)))

/-- The basic box `[0, γ]^{n d}`. -/
def box0 (n d : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
  {V | ∀ p, V p ∈ Icc 0 (gam n)}

/-- The fixed box `[1/4, 3/8]^{n d}` containing all displacement targets. -/
def boxB (n d : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
  {V | ∀ p, V p ∈ Icc (1 / 4) (3 / 8)}

lemma measurableSet_coordBox (lo hi : ℝ) :
    MeasurableSet {V : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, V p ∈ Icc lo hi} := by
  have : {V : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, V p ∈ Icc lo hi} =
      ⋂ p, (fun X : EuclideanSpace ℝ (Fin n × Fin d) => X p) ⁻¹' Icc lo hi := by
    ext; simp
  rw [this]
  exact MeasurableSet.iInter fun p => measurable_coord p measurableSet_Icc

lemma measurableSet_box0 : MeasurableSet (box0 n d) := measurableSet_coordBox _ _

lemma measurableSet_boxB : MeasurableSet (boxB n d) := measurableSet_coordBox _ _

lemma isOpen_coordBoxIoo (lo hi : EuclideanSpace ℝ (Fin n × Fin d)) :
    IsOpen {V : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, V p ∈ Ioo (lo p) (hi p)} := by
  have : {V : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, V p ∈ Ioo (lo p) (hi p)} =
      ⋂ p, (fun X : EuclideanSpace ℝ (Fin n × Fin d) => X p) ⁻¹' Ioo (lo p) (hi p) := by
    ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun p => (continuous_coord p).isOpen_preimage _ isOpen_Ioo

lemma volume_box0_pos : 0 < volume (box0 n d) := by
  set U := {V : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, V p ∈ Ioo ((0 : EuclideanSpace ℝ _) p)
    ((WithLp.toLp 2 (fun _ => gam n) : EuclideanSpace ℝ (Fin n × Fin d)) p)}
  have hU : IsOpen U := isOpen_coordBoxIoo _ _
  have hne : U.Nonempty := ⟨WithLp.toLp 2 (fun _ => gam n / 2), fun p => by
    simp only [PiLp.zero_apply, mem_Ioo]
    exact ⟨by linarith [gam_pos n], by show gam n / 2 < gam n; linarith [gam_pos n]⟩⟩
  refine (hU.measure_pos volume hne).trans_le (measure_mono fun V hV p => ?_)
  have := hV p
  simp only [PiLp.zero_apply, mem_Ioo] at this
  exact ⟨this.1.le, this.2.le⟩

lemma norm_le_sum_abs (V : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖V‖ ≤ ∑ p : Fin n × Fin d, |V p| := by
  have h1 : ‖V‖ ^ 2 ≤ (∑ p : Fin n × Fin d, |V p|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ p, ‖V.ofLp p‖ ^ 2 = ∑ p, |V p| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => abs_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun p _ => abs_nonneg _)
    two_ne_zero).1 h1

lemma volume_box0_lt_top : volume (box0 n d) < ⊤ := by
  have hb : Bornology.IsBounded (box0 n d) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨∑ p : Fin n × Fin d, gam n, fun V hV => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖V‖ ≤ ∑ p : Fin n × Fin d, |V p| := norm_le_sum_abs V
    refine h2.trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_of_nonneg (hV p).1]; exact (hV p).2
  exact hb.measure_lt_top

/-- Density of the conditional displacement law `K_X(dV)` w.r.t. `volume box0 · K_X`. -/
noncomputable def kern (X V : EuclideanSpace ℝ (Fin n × Fin d)) : ENNReal :=
  (box0 n d).indicator 1 (V - corner X)

lemma measurable_kern :
    Measurable fun q : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin n × Fin d) =>
      kern q.1 q.2 := by
  unfold kern
  exact (measurable_one.indicator measurableSet_box0).comp
    (measurable_snd.sub (measurable_corner.comp measurable_fst))

lemma kern_le_one (X V : EuclideanSpace ℝ (Fin n × Fin d)) : kern X V ≤ 1 := by
  unfold kern
  by_cases h : V - corner X ∈ box0 n d <;> simp [h]

lemma kern_eq_one_of_ne_zero {X V : EuclideanSpace ℝ (Fin n × Fin d)} (h : kern X V ≠ 0) :
    kern X V = 1 := by
  unfold kern at *
  by_cases h' : V - corner X ∈ box0 n d <;> simp_all

lemma mem_box0_of_kern_ne_zero {X V : EuclideanSpace ℝ (Fin n × Fin d)} (h : kern X V ≠ 0) :
    V - corner X ∈ box0 n d := by
  unfold kern at h
  by_contra h'
  simp [h'] at h

/-- `∫ K_X(dV)` in unnormalised form: the box has the fixed volume `volume box0`. -/
lemma lintegral_kern (X : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫⁻ V, kern X V = volume (box0 n d) := by
  unfold kern
  rw [lintegral_sub_right_eq_self (fun V => (box0 n d).indicator 1 V) (corner X),
    lintegral_indicator_one measurableSet_box0]

/-- The targets lie in `[1/4, 3/8]` and follow the prescribed coordinate orders with gaps `γ`. -/
lemma kern_ne_zero_props {X V : EuclideanSpace ℝ (Fin n × Fin d)} (h : kern X V ≠ 0) :
    V ∈ boxB n d ∧ ∀ (a : Fin d) (i j : Fin n), lexBefore X a i j →
      V (i, a) + gam n ≤ V (j, a) := by
  have hb := mem_box0_of_kern_ne_zero h
  have hγ := gam_pos n
  have hγ8 := gam_mul_le n
  have hcoord : ∀ p : Fin n × Fin d, corner X p ≤ V p ∧ V p ≤ corner X p + gam n := by
    intro p
    have := hb p
    simp only [PiLp.sub_apply, mem_Icc] at this
    constructor <;> linarith [this.1, this.2]
  have hc : ∀ p : Fin n × Fin d, corner X p = 1 / 4 + 2 * gam n * rankR X p.2 p.1 := fun _ => rfl
  refine ⟨fun p => ?_, fun a i j hij => ?_⟩
  · have h0 := rankR_nonneg X p.2 p.1
    have h1 := rankR_le X p.2 p.1
    obtain ⟨hl, hu⟩ := hcoord p
    rw [hc] at hl hu
    constructor
    · nlinarith
    · have : 2 * gam n * rankR X p.2 p.1 ≤ 2 * gam n * (n - 1) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
  · have hr := rankR_lt X a hij
    obtain ⟨_, hu⟩ := hcoord (i, a)
    obtain ⟨hl, _⟩ := hcoord (j, a)
    rw [hc] at hl hu
    simp only at hl hu
    have : 2 * gam n * (rankR X a i + 1) ≤ 2 * gam n * rankR X a j :=
      mul_le_mul_of_nonneg_left hr (by linarith)
    nlinarith

end RieszPoincare.Providers.BulkCube
