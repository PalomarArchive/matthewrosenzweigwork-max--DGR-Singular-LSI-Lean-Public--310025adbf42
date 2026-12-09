module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Defs
public import UniformLSI.Lib.Port.Collision

/-!
# Replacement dynamics: basic measure-theoretic facts

Bounded measurable functions, resampling one coordinate of `m^{⊗N}`, the one-site factorization
of the Gibbs weight, and the one-site disintegration of the law `P`.
-/

@[expose] public section

open MeasureTheory Filter

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def BM {α : Type*} [MeasurableSpace α] (F : α → ℝ) : Prop := Measurable F ∧ ∃ C, ∀ x, |F x| ≤ C

namespace BM

variable {α : Type*} [MeasurableSpace α]

theorem integrable {F : α → ℝ} (h : BM F) {μ : Measure α} [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨hm, C, hC⟩ := h
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem exists_bound {F : α → ℝ} (h : BM F) : ∃ C, 0 ≤ C ∧ ∀ x, |F x| ≤ C := by
  obtain ⟨_, C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

theorem const (a : ℝ) : BM (fun _ : α => a) := ⟨measurable_const, |a|, fun _ => le_rfl⟩

theorem add {F G : α → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x + G x) := by
  obtain ⟨hFm, CF, hCF⟩ := hF
  obtain ⟨hGm, CG, hCG⟩ := hG
  exact ⟨hFm.add hGm, CF + CG, fun x => (abs_add_le _ _).trans (add_le_add (hCF x) (hCG x))⟩

theorem neg {F : α → ℝ} (hF : BM F) : BM (fun x => -F x) := by
  obtain ⟨hFm, C, hC⟩ := hF
  exact ⟨hFm.neg, C, fun x => by rw [abs_neg]; exact hC x⟩

theorem sub {F G : α → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x - G x) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem mul {F G : α → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x * G x) := by
  obtain ⟨hFm, CF, hCF⟩ := hF
  obtain ⟨hGm, CG, hCG⟩ := hG
  refine ⟨hFm.mul hGm, CF * CG, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hCF x) (hCG x) (abs_nonneg _) ((abs_nonneg _).trans (hCF x))

theorem const_mul {F : α → ℝ} (hF : BM F) (a : ℝ) : BM (fun x => a * F x) := (const a).mul hF

theorem pow {F : α → ℝ} (hF : BM F) (n : ℕ) : BM (fun x => F x ^ n) := by
  induction n with
  | zero => simpa using const (α := α) 1
  | succ n ih => simpa [pow_succ] using ih.mul hF

theorem comp {β : Type*} [MeasurableSpace β] {F : α → ℝ} (hF : BM F) {φ : β → α}
    (hφ : Measurable φ) : BM (fun y => F (φ y)) := by
  obtain ⟨hFm, C, hC⟩ := hF
  exact ⟨hFm.comp hφ, C, fun y => hC _⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → α → ℝ} (h : ∀ i ∈ s, BM (F i)) :
    BM (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem integral_right {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : BM F) : BM (fun x => ∫ y, F (x, y) ∂ν) := by
  obtain ⟨hFm, C, hC⟩ := hF
  refine ⟨hFm.stronglyMeasurable.integral_prod_right'.measurable, C, fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖∫ y, F (x, y) ∂ν‖ ≤ C * ν.real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact hC _)
    _ = C := by rw [probReal_univ, mul_one]

end BM

/-! ### Resampling one coordinate -/

variable {d N : ℕ}

theorem measurable_update_pair (i : Fin N) :
    Measurable (fun p : Config d N × Torus d => Function.update p.1 i p.2) :=
  measurable_update'

/-- `(X, z) ↦ X^{i→z}` pushes `m^{⊗N} ⊗ m` to `m^{⊗N}`. -/
theorem measurePreserving_update (i : Fin N) :
    MeasurePreserving (fun p : Config d N × Torus d => Function.update p.1 i p.2)
      ((configHaar d N).prod (torusHaar d)) (configHaar d N) := by
  refine ⟨measurable_update_pair i, ?_⟩
  unfold configHaar
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_update_pair i) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : Config d N × Torus d => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨X, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, by simpa using h i⟩
      by_cases ha : a = i
      · subst ha; simp
      · simpa [Function.update_of_ne ha] using h a
    · rintro ⟨h1, h2⟩ a
      by_cases ha : a = i
      · subst ha; simpa using h2
      · simpa [Function.update_of_ne ha] using h1 a
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun a => torusHaar d (s a)) (Finset.mem_univ i)]
  have : ∏ a ∈ Finset.univ.erase i, torusHaar d (Function.update s i Set.univ a) =
      ∏ a ∈ Finset.univ.erase i, torusHaar d (s a) :=
    Finset.prod_congr rfl fun a ha => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [this, Function.update_self, measure_univ, one_mul, mul_comm]

theorem integral_update (i : Fin N) {F : Config d N → ℝ} (hF : Integrable F (configHaar d N)) :
    ∫ X, F X ∂configHaar d N =
      ∫ X, ∫ z, F (Function.update X i z) ∂torusHaar d ∂configHaar d N := by
  have hmp := measurePreserving_update (d := d) i
  have hint : Integrable (fun p : Config d N × Torus d => F (Function.update p.1 i p.2))
      ((configHaar d N).prod (torusHaar d)) := hmp.integrable_comp_of_integrable hF
  calc ∫ X, F X ∂configHaar d N
      = ∫ X, F X ∂(Measure.map (fun p : Config d N × Torus d => Function.update p.1 i p.2)
          ((configHaar d N).prod (torusHaar d))) := by rw [hmp.map_eq]
    _ = ∫ p, F (Function.update p.1 i p.2) ∂((configHaar d N).prod (torusHaar d)) :=
        integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
    _ = _ := integral_prod _ hint

/-! ### The one-site potential and weight -/

section Site

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ}

theorem sitePot_update_self (X : Config d N) (i : Fin N) (z' z : Torus d) :
    sitePot g β (Function.update X i z') i z = sitePot g β X i z := by
  unfold sitePot
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem siteWeight_update_self (X : Config d N) (i : Fin N) (z' z : Torus d) :
    siteWeight g β q (Function.update X i z') i z = siteWeight g β q X i z := by
  unfold siteWeight; rw [sitePot_update_self]

theorem siteZ_update_self (X : Config d N) (i : Fin N) (z' : Torus d) :
    siteZ g β q (Function.update X i z') i = siteZ g β q X i := by
  unfold siteZ; simp_rw [siteWeight_update_self]

theorem sitePot_nonneg (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β) (X : Config d N) (i : Fin N)
    (z : Torus d) : 0 ≤ sitePot g β X i z :=
  mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => hg0 _)

theorem siteWeight_nonneg (hq0 : ∀ i z, 0 ≤ q i z) (X : Config d N) (i : Fin N) (z : Torus d) :
    0 ≤ siteWeight g β q X i z :=
  mul_nonneg (hq0 i z) (Real.exp_pos _).le

theorem siteWeight_le (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β) (hq0 : ∀ i z, 0 ≤ q i z)
    (X : Config d N) (i : Fin N) (z : Torus d) : siteWeight g β q X i z ≤ q i z :=
  mul_le_of_le_one_right (hq0 i z)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (sitePot_nonneg hg0 hβ X i z)))

theorem measurable_sitePot (hgm : Measurable g) (i : Fin N) :
    Measurable (fun p : Config d N × Torus d => sitePot g β p.1 i p.2) := by
  unfold sitePot
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    hgm.comp (measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst)))

theorem measurable_siteWeight (hgm : Measurable g) (hqm : ∀ i, Measurable (q i)) (i : Fin N) :
    Measurable (fun p : Config d N × Torus d => siteWeight g β q p.1 i p.2) :=
  ((hqm i).comp measurable_snd).mul (measurable_sitePot hgm i).neg.exp

theorem bm_siteWeight (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) {qp : ℝ} (hqle : ∀ i z, q i z ≤ qp)
    (i : Fin N) : BM (fun p : Config d N × Torus d => siteWeight g β q p.1 i p.2) :=
  ⟨measurable_siteWeight hgm hqm i, qp, fun p => by
    rw [abs_of_nonneg (siteWeight_nonneg hq0 _ _ _)]
    exact (siteWeight_le hg0 hβ hq0 _ _ _).trans (hqle _ _)⟩

end Site

/-! ### Factorization of the Gibbs weight at one site -/

/-- Pair energy among the sites other than `i`. -/
noncomputable def restPE (g : Torus d → ℝ) (i : Fin N) (X : Config d N) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ a ≠ i ∧ b ≠ i then g (X a - X b) else 0

/-- The part of the Gibbs weight not involving site `i`. -/
noncomputable def restW (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i : Fin N)
    (X : Config d N) : ℝ :=
  Real.exp (-(β / N * restPE g i X)) * ∏ k ∈ Finset.univ.erase i, q k (X k)

section Factor

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ}

theorem restPE_update (i : Fin N) (X : Config d N) (z : Torus d) :
    restPE g i (Function.update X i z) = restPE g i X := by
  unfold restPE
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [Function.update_of_ne h.2.1, Function.update_of_ne h.2.2]
  · rfl

theorem restW_update (i : Fin N) (X : Config d N) (z : Torus d) :
    restW g β q i (Function.update X i z) = restW g β q i X := by
  unfold restW
  rw [restPE_update]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem sum_erase_eq_lt_add_gt (i : Fin N) (F : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, F j =
      (∑ j, if i < j then F j else 0) + ∑ j, if j < i then F j else 0 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [lt_self_iff_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

theorem pairEnergy_update (hge : ∀ x, g (-x) = g x) (i : Fin N) (X : Config d N) (z : Torus d) :
    pairEnergy g (Function.update X i z) =
      restPE g i X + ∑ j ∈ Finset.univ.erase i, g (z - X j) := by
  have key : ∀ a b : Fin N,
      (if a < b then g (Function.update X i z a - Function.update X i z b) else 0) =
        (if a < b ∧ a ≠ i ∧ b ≠ i then g (X a - X b) else 0) +
          ((if a = i then (if i < b then g (z - X b) else 0) else 0) +
            (if b = i then (if a < i then g (z - X a) else 0) else 0)) := by
    intro a b
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; simp
    · subst ha
      simp [hb]
    · subst hb
      by_cases hab : a < b
      · simp [ha, hab, ← hge (X a - z)]
      · simp [ha, hab]
    · simp [ha, hb]
  unfold pairEnergy restPE
  simp_rw [key, Finset.sum_add_distrib]
  rw [sum_erase_eq_lt_add_gt i (fun j => g (z - X j))]
  congr 1
  have h1 : (∑ a : Fin N, ∑ b : Fin N, if a = i then (if i < b then g (z - X b) else 0) else 0) =
      ∑ b, if i < b then g (z - X b) else 0 := by
    rw [Finset.sum_comm]
    simp
  have h2 : (∑ a : Fin N, ∑ b : Fin N, if b = i then (if a < i then g (z - X a) else 0) else 0) =
      ∑ a, if a < i then g (z - X a) else 0 := by
    simp
  rw [h1, h2]

theorem gibbsWeight_update (hge : ∀ x, g (-x) = g x) (i : Fin N) (X : Config d N)
    (z : Torus d) :
    gibbsWeight g β q (Function.update X i z) = restW g β q i X * siteWeight g β q X i z := by
  unfold gibbsWeight restW siteWeight sitePot
  rw [pairEnergy_update hge, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  have hp : ∏ k ∈ Finset.univ.erase i, q k (Function.update X i z k) =
      ∏ k ∈ Finset.univ.erase i, q k (X k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hp, mul_add, Real.exp_add, neg_mul, neg_mul]
  ring

theorem gibbsWeight_eq (hge : ∀ x, g (-x) = g x) (i : Fin N) (X : Config d N) :
    gibbsWeight g β q X = restW g β q i X * siteWeight g β q X i (X i) := by
  conv_lhs => rw [← Function.update_eq_self i X]
  exact gibbsWeight_update hge i X (X i)

end Factor

/-! ### Standing hypotheses and the law `P` -/

/-- The standing hypotheses of the proposition (Fourier positivity excluded). -/
structure Std (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (qp : ℝ) : Prop where
  gm : Measurable g
  g0 : ∀ x, 0 ≤ g x
  ge : ∀ x, g (-x) = g x
  gi : Integrable g (torusHaar d)
  β0 : 0 ≤ β
  qm : ∀ i, Measurable (q i)
  q0 : ∀ i z, 0 ≤ q i z
  qle : ∀ i z, q i z ≤ qp
  q1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1

section Law

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem measurable_pairEnergy (hgm : Measurable g) :
    Measurable (fun X : Config d N => pairEnergy g X) := by
  unfold pairEnergy
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  by_cases h : a < b
  · simp only [h, ite_true]
    exact hgm.comp ((measurable_pi_apply a).sub (measurable_pi_apply b))
  · simp only [h, ite_false]
    exact measurable_const

theorem pairEnergy_nonneg (hg0 : ∀ x, 0 ≤ g x) (X : Config d N) : 0 ≤ pairEnergy g X := by
  unfold pairEnergy
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact hg0 _
  · exact le_rfl

theorem measurable_prodq (hqm : ∀ i, Measurable (q i)) :
    Measurable (fun X : Config d N => ∏ k, q k (X k)) :=
  Finset.measurable_prod _ fun k _ => (hqm k).comp (measurable_pi_apply k)

theorem prodq_nonneg (hq0 : ∀ i z, 0 ≤ q i z) (X : Config d N) : 0 ≤ ∏ k, q k (X k) :=
  Finset.prod_nonneg fun k _ => hq0 k _

theorem prodq_le (hq0 : ∀ i z, 0 ≤ q i z) (hqle : ∀ i z, q i z ≤ qp) (X : Config d N) :
    ∏ k, q k (X k) ≤ qp ^ N := by
  calc ∏ k, q k (X k) ≤ ∏ _k : Fin N, qp :=
        Finset.prod_le_prod₀ (fun k _ => hq0 k _) fun k _ => hqle k _
    _ = qp ^ N := by simp

theorem bm_prodq (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z)
    (hqle : ∀ i z, q i z ≤ qp) : BM (fun X : Config d N => ∏ k, q k (X k)) :=
  ⟨measurable_prodq hqm, qp ^ N, fun X => by
    rw [abs_of_nonneg (prodq_nonneg hq0 X)]; exact prodq_le hq0 hqle X⟩

theorem integral_prodq (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) :
    ∫ X, ∏ k, q k (X k) ∂configHaar d N = 1 := by
  unfold configHaar
  rw [integral_fintype_prod_eq_prod (fun k (y : Torus d) => q k y)]
  simp [hq1]

theorem gibbsWeight_nonneg (hq0 : ∀ i z, 0 ≤ q i z) (X : Config d N) :
    0 ≤ gibbsWeight g β q X :=
  mul_nonneg (Real.exp_pos _).le (prodq_nonneg hq0 X)

theorem gibbsWeight_le (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β) (hq0 : ∀ i z, 0 ≤ q i z)
    (hqle : ∀ i z, q i z ≤ qp) (X : Config d N) : gibbsWeight g β q X ≤ qp ^ N := by
  unfold gibbsWeight
  have h1 : Real.exp (-(β / N) * pairEnergy g X) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.2 (mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (pairEnergy_nonneg hg0 X))
  calc Real.exp (-(β / N) * pairEnergy g X) * ∏ i, q i (X i) ≤ 1 * ∏ i, q i (X i) :=
        mul_le_mul_of_nonneg_right h1 (prodq_nonneg hq0 X)
    _ ≤ qp ^ N := by rw [one_mul]; exact prodq_le hq0 hqle X

theorem bm_gibbsWeight (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) (hqle : ∀ i z, q i z ≤ qp) :
    BM (gibbsWeight g β q : Config d N → ℝ) :=
  ⟨(measurable_const.mul (measurable_pairEnergy hgm)).exp.mul (measurable_prodq hqm), qp ^ N,
    fun X => by
      rw [abs_of_nonneg (gibbsWeight_nonneg hq0 X)]
      exact gibbsWeight_le hg0 hβ hq0 hqle X⟩

/-- The normalizer of `P`. -/
noncomputable abbrev Zp (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) : ℝ :=
  ∫ Y, gibbsWeight g β q Y ∂configHaar d N

theorem Zp_pos (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) (hqle : ∀ i z, q i z ≤ qp)
    (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) : 0 < Zp g β q := by
  have hint := (bm_gibbsWeight (N := N) hgm hg0 hβ hqm hq0 hqle).integrable
    (μ := configHaar d N)
  rw [Zp, integral_pos_iff_support_of_nonneg (gibbsWeight_nonneg hq0) hint]
  have hsupp : Function.support (gibbsWeight g β q : Config d N → ℝ) =
      Function.support (fun X : Config d N => ∏ k, q k (X k)) := by
    ext X
    simp [gibbsWeight, Function.mem_support, Real.exp_ne_zero]
  rw [hsupp]
  have h1 : 0 < ∫ X, ∏ k, q k (X k) ∂configHaar d N := by rw [integral_prodq hq1]; exact one_pos
  rwa [integral_pos_iff_support_of_nonneg (prodq_nonneg hq0)
    ((bm_prodq hqm hq0 hqle).integrable)] at h1

theorem integral_repLaw (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) (hqle : ∀ i z, q i z ≤ qp)
    (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) (h : Config d N → ℝ) :
    ∫ X, h X ∂repLaw g β q = (∫ X, gibbsWeight g β q X * h X ∂configHaar d N) / Zp g β q := by
  have hZ := Zp_pos hgm hg0 hβ hqm hq0 hqle hq1
  have hm : Measurable fun X : Config d N =>
      ENNReal.ofReal (gibbsWeight g β q X / ∫ Y, gibbsWeight g β q Y ∂configHaar d N) :=
    ENNReal.measurable_ofReal.comp ((bm_gibbsWeight hgm hg0 hβ hqm hq0 hqle).1.div_const _)
  rw [repLaw, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (gibbsWeight_nonneg hq0 X) hZ.le)]
  ring

theorem repLaw_isProbability' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hβ : 0 ≤ β)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) (hqle : ∀ i z, q i z ≤ qp)
    (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) : IsProbabilityMeasure (repLaw g β q) := by
  have hZ := Zp_pos (N := N) hgm hg0 hβ hqm hq0 hqle hq1
  have hb := bm_gibbsWeight (N := N) hgm hg0 hβ hqm hq0 hqle
  constructor
  rw [repLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hb.integrable.div_const _)
      (Eventually.of_forall fun X => div_nonneg (gibbsWeight_nonneg hq0 X) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

end Law

end UniformLSI.Lib.ReplGap
