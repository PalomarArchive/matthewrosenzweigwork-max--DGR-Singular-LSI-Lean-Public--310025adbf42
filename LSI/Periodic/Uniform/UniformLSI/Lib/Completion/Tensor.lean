module

public import Mathlib
public import UniformLSI.Lib.LSI.Subadditivity

/-!
# Sub-additivity of entropy on non-identical product measures

For `μ = Measure.pi ν` with each `ν c` a probability measure and `F` bounded measurable `≥ 0`:
`Ent_μ(F) ≤ ∑ c, ∫ Ent_{ν c}(t ↦ F (update x c t)) dμ(x)`.

This is the non-identical version of `LSI.entR_subadditive` (same telescoping proof through the
Donsker-Varadhan dual formula), needed for the product laws with label-dependent references.
Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.LSI

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrate out the coordinate `c` against `ν c`. -/
noncomputable def condExpP (ν : ι → Measure X) (c : ι) (φ : (ι → X) → ℝ) : (ι → X) → ℝ :=
  fun x => ∫ t, φ (update x c t) ∂ν c

theorem measurePreserving_updateP (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (c : ι) :
    MeasurePreserving (fun p : (ι → X) × X => update p.1 c p.2)
      ((Measure.pi ν).prod (ν c)) (Measure.pi ν) := by
  refine ⟨measurable_update', ?_⟩
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → X) × X => update p.1 c p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i => if i = c then Set.univ else s i)) ×ˢ s c := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h c⟩
      by_cases hi : i = c
      · simp [hi]
      · simpa [hi, update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = c
      · subst hi; simpa using h2
      · simpa [hi, update_of_ne hi] using h1 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hq : ∀ i, ν i (if i = c then Set.univ else s i) = if i = c then 1 else ν i (s i) := by
    intro i; split_ifs <;> simp
  simp only [hq]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ν i (s i)) (Finset.mem_univ c),
    ← Finset.mul_prod_erase Finset.univ (fun i => if i = c then (1 : ENNReal) else ν i (s i))
      (Finset.mem_univ c)]
  simp only [ite_true]
  rw [one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]

section
variable (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (c : ι)

omit [Fintype ι] in
theorem measurable_condExpP {φ : (ι → X) → ℝ} (hφ : Measurable φ) :
    Measurable (condExpP ν c φ) :=
  (hφ.comp measurable_update').stronglyMeasurable.integral_prod_right'.measurable

omit [Fintype ι] in
theorem condExpP_bounds {φ : (ι → X) → ℝ} (hφ : Measurable φ) {a b : ℝ}
    (hab : ∀ x, a ≤ φ x ∧ φ x ≤ b) (x : ι → X) :
    a ≤ condExpP ν c φ x ∧ condExpP ν c φ x ≤ b := by
  have hm : Measurable fun t => φ (update x c t) := hφ.comp (measurable_update x)
  have hi : Integrable (fun t => φ (update x c t)) (ν c) :=
    integrable_of_bdd_meas hm (C := |a| + |b|) fun t => by
      have := hab (update x c t)
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a,
        abs_nonneg b, this.1, this.2, le_abs_self a, neg_abs_le b]
  constructor
  · have := integral_mono (integrable_const a) hi fun t => (hab (update x c t)).1
    simpa [condExpP] using this
  · have := integral_mono hi (integrable_const b) fun t => (hab (update x c t)).2
    simpa [condExpP] using this

omit [Fintype ι] [∀ i, IsProbabilityMeasure (ν i)] in
theorem condExpP_update (φ : (ι → X) → ℝ) (x : ι → X) (s : X) :
    condExpP ν c φ (update x c s) = condExpP ν c φ x := by
  simp [condExpP]

theorem integral_condExpP {φ : (ι → X) → ℝ} (hφ : Measurable φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) :
    ∫ x, condExpP ν c φ x ∂Measure.pi ν = ∫ x, φ x ∂Measure.pi ν := by
  have hmp := measurePreserving_updateP ν c
  have h1 := integral_map (μ := (Measure.pi ν).prod (ν c))
    (φ := fun p : (ι → X) × X => update p.1 c p.2) measurable_update'.aemeasurable
    (f := φ) (by rw [hmp.map_eq]; exact hφ.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  rw [h1, integral_prod]
  · rfl
  · exact integrable_of_bdd_meas (hφ.comp measurable_update') (C := B) fun p => hB _

/-- The entropy of the slice `t ↦ F (update x c t)` along coordinate `c`. -/
noncomputable def entSliceP (F : (ι → X) → ℝ) (x : ι → X) : ℝ :=
  entR (ν c) (fun t => F (update x c t))

omit [Fintype ι] [∀ i, IsProbabilityMeasure (ν i)] in
theorem entSliceP_eq (F : (ι → X) → ℝ) (x : ι → X) :
    entSliceP ν c F x = condExpP ν c (fun y => F y * Real.log (F y)) x -
      condExpP ν c F x * Real.log (condExpP ν c F x) := rfl

omit [Fintype ι] in
theorem measurable_entSliceP {F : (ι → X) → ℝ} (hFm : Measurable F) :
    Measurable (entSliceP ν c F) := by
  have h1 := measurable_condExpP ν c (hFm.mul (Real.measurable_log.comp hFm))
  have h2 := measurable_condExpP ν c hFm
  have : entSliceP ν c F = fun x => condExpP ν c (fun y => F y * Real.log (F y)) x -
      condExpP ν c F x * Real.log (condExpP ν c F x) := funext (entSliceP_eq ν c F)
  rw [this]
  exact h1.sub (h2.mul (Real.measurable_log.comp h2))

omit [Fintype ι] in
theorem bdd_entSliceP {F : (ι → X) → ℝ} (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    {K : ℝ} (hK : ∀ x, F x ≤ K) : ∃ M, ∀ x, |entSliceP ν c F x| ≤ M := by
  obtain ⟨C, hC⟩ := exists_mul_log_bound K
  have hb := condExpP_bounds ν c (hFm.mul (Real.measurable_log.comp hFm)) (a := -C) (b := C)
    (fun y => abs_le.1 (hC _ (h0 y) (hK y)))
  have hb2 := condExpP_bounds ν c hFm (a := 0) (b := K) (fun y => ⟨h0 y, hK y⟩)
  refine ⟨C + C, fun x => ?_⟩
  rw [entSliceP_eq]
  have h3 := hC _ (hb2 x).1 (hb2 x).2
  have h4 := abs_le.1 (show |condExpP ν c (fun y => F y * Real.log (F y)) x| ≤ C from
    abs_le.2 ⟨(hb x).1, (hb x).2⟩)
  calc _ ≤ |condExpP ν c (fun y => F y * Real.log (F y)) x| +
        |condExpP ν c F x * Real.log (condExpP ν c F x)| := abs_sub _ _
    _ ≤ C + C := add_le_add (abs_le.2 h4) h3

omit [Fintype ι] in
theorem slice_dualP {F : (ι → X) → ℝ} (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    {K : ℝ} (hK : ∀ x, F x ≤ K) {H : (ι → X) → ℝ} (hHm : Measurable H) {B : ℝ}
    (hHb : ∀ x, |H x| ≤ B) (x : ι → X)
    (hnorm : ∫ t, Real.exp (H (update x c t)) ∂ν c ≤ 1) :
    condExpP ν c (fun y => F y * H y) x ≤ entSliceP ν c F x :=
  integral_mul_le_entR (ν c) (F := fun t => F (update x c t)) (hFm.comp (measurable_update x))
    (fun _ => h0 _) (K := K) (fun _ => hK _) (fun t => H (update x c t))
    (hHm.comp (measurable_update x)) ⟨B, fun _ => hHb _⟩ hnorm

end

/-- Chain of marginals `E_{c₁} E_{c₂} ⋯ E_{cₖ} g`. -/
noncomputable def chainP (ν : ι → Measure X) (g : (ι → X) → ℝ) : List ι → (ι → X) → ℝ
  | [] => g
  | c :: l => condExpP ν c (chainP ν g l)

section
variable (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]

omit [Fintype ι] in
theorem chainP_props {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    ∀ l : List ι, Measurable (chainP ν (fun x => Real.exp (h x)) l) ∧
      ∀ x, Real.exp (-B) ≤ chainP ν (fun x => Real.exp (h x)) l x ∧
        chainP ν (fun x => Real.exp (h x)) l x ≤ Real.exp B
  | [] => ⟨Real.measurable_exp.comp hm, fun x => ⟨Real.exp_le_exp.2 (abs_le.1 (hB x)).1,
      Real.exp_le_exp.2 (abs_le.1 (hB x)).2⟩⟩
  | c :: l => by
    obtain ⟨h1, h2⟩ := chainP_props hm hB l
    exact ⟨measurable_condExpP ν c h1, condExpP_bounds ν c h1 h2⟩

omit [Fintype ι] in
theorem abs_log_chainP_le {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ}
    (hB : ∀ x, |h x| ≤ B) (l : List ι) (x : ι → X) :
    |Real.log (chainP ν (fun x => Real.exp (h x)) l x)| ≤ B := by
  obtain ⟨_, hb⟩ := chainP_props ν hm hB l
  obtain ⟨h1, h2⟩ := hb x
  have hpos : 0 < chainP ν (fun x => Real.exp (h x)) l x := lt_of_lt_of_le (Real.exp_pos _) h1
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 h1, (Real.log_le_iff_le_exp hpos).2 h2⟩

theorem chainP_integral {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    ∀ l : List ι, ∫ x, chainP ν (fun x => Real.exp (h x)) l x ∂Measure.pi ν =
      ∫ x, Real.exp (h x) ∂Measure.pi ν
  | [] => rfl
  | c :: l => by
    obtain ⟨h1, h2⟩ := chainP_props ν hm hB l
    have : ∫ x, chainP ν (fun x => Real.exp (h x)) (c :: l) x ∂Measure.pi ν =
        ∫ x, chainP ν (fun x => Real.exp (h x)) l x ∂Measure.pi ν :=
      integral_condExpP ν c h1 (B := Real.exp B) fun x => by
        rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) (h2 x).1)]; exact (h2 x).2
    rw [this]
    exact chainP_integral hm hB l

omit [Fintype ι] [∀ i, IsProbabilityMeasure (ν i)] in
theorem chainP_indep (g : (ι → X) → ℝ) :
    ∀ (l : List ι) (x y : ι → X), (∀ i, i ∉ l → x i = y i) → chainP ν g l x = chainP ν g l y
  | [], x, y, hxy => by
    have : x = y := funext fun i => hxy i (by simp)
    subst this; rfl
  | c :: l, x, y, hxy => by
    show ∫ t, chainP ν g l (update x c t) ∂ν c = ∫ t, chainP ν g l (update y c t) ∂ν c
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    refine chainP_indep g l _ _ fun i hi => ?_
    by_cases hic : i = c
    · subst hic; simp
    · rw [update_of_ne hic, update_of_ne hic]
      exact hxy i (by simp [hic, hi])

/-- The telescoping chain inequality. -/
theorem chainP_dual {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B)
    {F : (ι → X) → ℝ} (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) :
    ∀ l : List ι, ∫ x, F x * (h x - Real.log (chainP ν (fun x => Real.exp (h x)) l x))
        ∂Measure.pi ν ≤
      (l.map fun c => ∫ x, entSliceP ν c F x ∂Measure.pi ν).sum
  | [] => by
    simp [chainP, Real.log_exp]
  | c :: l => by
    have ih := chainP_dual hm hB hFm h0 hK l
    obtain ⟨hGm, hGb⟩ := chainP_props ν hm hB l
    set G := chainP ν (fun x => Real.exp (h x)) l with hG
    have hG'def : chainP ν (fun x => Real.exp (h x)) (c :: l) = condExpP ν c G := rfl
    have hG'm : Measurable (condExpP ν c G) := measurable_condExpP ν c hGm
    have hG'b := condExpP_bounds ν c hGm hGb
    have hGpos : ∀ x, 0 < G x := fun x => lt_of_lt_of_le (Real.exp_pos _) (hGb x).1
    have hG'pos : ∀ x, 0 < condExpP ν c G x :=
      fun x => lt_of_lt_of_le (Real.exp_pos _) (hG'b x).1
    have hlogG := abs_log_chainP_le ν hm hB l
    have hlogG' := abs_log_chainP_le ν hm hB (c :: l)
    rw [hG'def] at hlogG'
    rw [← hG] at hlogG
    set H : (ι → X) → ℝ := fun x => Real.log (G x) - Real.log (condExpP ν c G x) with hH
    have hHm : Measurable H :=
      (Real.measurable_log.comp hGm).sub (Real.measurable_log.comp hG'm)
    have hHb : ∀ x, |H x| ≤ B + B := fun x =>
      (abs_sub _ _).trans (add_le_add (hlogG x) (hlogG' x))
    have hFHm : Measurable (fun y => F y * H y) := hFm.mul hHm
    have hFHb : ∀ y, |F y * H y| ≤ |K| * (B + B) := fun y => by
      rw [abs_mul, abs_of_nonneg (h0 y)]
      exact mul_le_mul ((hK y).trans (le_abs_self K)) (hHb y) (abs_nonneg _) (abs_nonneg _)
    have hcut : ∀ x, F x * (h x - Real.log (condExpP ν c G x)) =
        F x * (h x - Real.log (G x)) + F x * H x := fun x => by simp only [hH]; ring
    have hnorm : ∀ x, ∫ t, Real.exp (H (update x c t)) ∂ν c ≤ 1 := by
      intro x
      have hpt : ∀ t, Real.exp (H (update x c t)) = G (update x c t) / condExpP ν c G x := by
        intro t
        simp only [hH]
        rw [Real.exp_sub, Real.exp_log (hGpos _), Real.exp_log (hG'pos _), condExpP_update]
      simp_rw [hpt]
      rw [integral_div]
      have : ∫ t, G (update x c t) ∂ν c = condExpP ν c G x := rfl
      rw [this, div_self (hG'pos x).ne']
    have hslice : ∫ x, F x * H x ∂Measure.pi ν ≤ ∫ x, entSliceP ν c F x ∂Measure.pi ν := by
      have h1 := integral_condExpP ν c hFHm hFHb
      rw [← h1]
      obtain ⟨M, hM⟩ := bdd_entSliceP ν c hFm h0 hK
      refine integral_mono
        (integrable_of_bdd_meas (measurable_condExpP ν c hFHm) (C := |K| * (B + B)) fun x => ?_)
        (integrable_of_bdd_meas (measurable_entSliceP ν c hFm) hM)
        fun x => slice_dualP ν c hFm h0 hK hHm hHb x (hnorm x)
      have hb := condExpP_bounds ν c hFHm (a := -(|K| * (B + B))) (b := |K| * (B + B))
        (fun y => abs_le.1 (hFHb y)) x
      exact abs_le.2 hb
    have hI1 : Integrable (fun x => F x * (h x - Real.log (G x))) (Measure.pi ν) :=
      integrable_of_bdd_meas (hFm.mul (hm.sub (Real.measurable_log.comp hGm)))
        (C := |K| * (B + B)) fun y => by
        rw [abs_mul, abs_of_nonneg (h0 y)]
        exact mul_le_mul ((hK y).trans (le_abs_self K))
          ((abs_sub _ _).trans (add_le_add (hB y) (hlogG y))) (abs_nonneg _) (abs_nonneg _)
    have hI2 : Integrable (fun x => F x * H x) (Measure.pi ν) :=
      integrable_of_bdd_meas hFHm hFHb
    rw [hG'def]
    simp_rw [hcut]
    rw [integral_add hI1 hI2, List.map_cons, List.sum_cons]
    linarith [ih, hslice]

end

/-- **Sub-additivity of entropy on non-identical products.** -/
theorem entR_subadditiveP (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    {F : (ι → X) → ℝ} (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) :
    entR (Measure.pi ν) F ≤
      ∑ c : ι, ∫ x, entR (ν c) (fun t => F (update x c t)) ∂Measure.pi ν := by
  refine entR_le_of_dual _ hFm h0 hK fun h hm hb h1 => ?_
  obtain ⟨B, hB⟩ := hb
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have hall : ∀ i, i ∈ l := fun i => by simp [hl]
  obtain ⟨hGm, hGb⟩ := chainP_props ν hm hB l
  have hconst : ∀ x y, chainP ν (fun x => Real.exp (h x)) l x =
      chainP ν (fun x => Real.exp (h x)) l y :=
    fun x y => chainP_indep ν _ l x y fun i hi => absurd (hall i) hi
  have hval : ∀ x, chainP ν (fun x => Real.exp (h x)) l x =
      ∫ y, Real.exp (h y) ∂Measure.pi ν := by
    intro x
    rw [← chainP_integral ν hm hB l]
    have : (fun y => chainP ν (fun x => Real.exp (h x)) l y) =
        fun _ => chainP ν (fun x => Real.exp (h x)) l x := funext fun y => hconst y x
    rw [this]
    simp
  have hG1 : ∀ x, chainP ν (fun x => Real.exp (h x)) l x ≤ 1 := fun x => by
    rw [hval x]; exact h1
  have hGpos : ∀ x, 0 < chainP ν (fun x => Real.exp (h x)) l x :=
    fun x => lt_of_lt_of_le (Real.exp_pos _) (hGb x).1
  have hmain := chainP_dual ν hm hB hFm h0 hK l
  have hsum : (l.map fun c => ∫ x, entSliceP ν c F x ∂Measure.pi ν).sum =
      ∑ c : ι, ∫ x, entR (ν c) (fun t => F (update x c t)) ∂Measure.pi ν := by
    rw [hl, Finset.sum_map_toList]; rfl
  rw [← hsum]
  refine le_trans ?_ hmain
  refine integral_mono
    (integrable_of_bdd_meas (hFm.mul hm) (C := |K| * B) fun y => ?_)
    (integrable_of_bdd_meas (hFm.mul (hm.sub (Real.measurable_log.comp hGm)))
      (C := |K| * (B + B)) fun y => ?_)
    fun x => sub_mul_log_nonneg h0 _ hG1 hGpos x
  · rw [abs_mul, abs_of_nonneg (h0 y)]
    exact mul_le_mul ((hK y).trans (le_abs_self K)) (hB y) (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (h0 y)]
    exact mul_le_mul ((hK y).trans (le_abs_self K))
      ((abs_sub _ _).trans (add_le_add (hB y) (abs_log_chainP_le ν hm hB l y))) (abs_nonneg _)
      (abs_nonneg _)

end UniformLSI.Lib.Completion

end
