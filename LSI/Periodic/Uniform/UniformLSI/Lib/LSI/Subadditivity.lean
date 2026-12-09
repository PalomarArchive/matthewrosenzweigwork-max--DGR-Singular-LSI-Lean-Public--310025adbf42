module

public import Mathlib
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.LSI.CoordSlice

/-!
# Sub-additivity of entropy on product measures (`ext:lsi-tensorization`)

For `μ = Measure.pi (fun _ : ι => ν)` with `ν` a probability measure and `F` bounded measurable
`≥ 0`:
`Ent_μ(F) ≤ ∑ c, ∫ Ent_ν(t ↦ F (update x c t)) dμ(x)`.

Proof: dual (Donsker-Varadhan) formula, telescoping the marginals `E_{c₁} ⋯ E_{cₖ} e^h` along a
list of coordinates, and the one-coordinate dual bound on each slice.
Namespace `UniformLSI.Lib.LSI`.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal NNReal

namespace UniformLSI.Lib.LSI

open UniformLSI

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entropy of the slice `t ↦ F (update x c t)` along coordinate `c`. -/
noncomputable def entSlice (ν : Measure X) (c : ι) (F : (ι → X) → ℝ) (x : ι → X) : ℝ :=
  entR ν (fun t => F (update x c t))

theorem exists_mul_log_bound (K : ℝ) : ∃ C : ℝ, ∀ y : ℝ, 0 ≤ y → y ≤ K → |y * Real.log y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).exists_bound_of_continuousOn
    (f := fun y : ℝ => y * Real.log y) Real.continuous_mul_log.continuousOn
  exact ⟨C, fun y h0 hK => by simpa [Real.norm_eq_abs] using hC y ⟨h0, hK⟩⟩

section
variable (ν : Measure X) [IsProbabilityMeasure ν]

omit [Fintype ι] [IsProbabilityMeasure ν] in
theorem entSlice_eq (c : ι) (F : (ι → X) → ℝ) (x : ι → X) :
    entSlice ν c F x = condExp ν c (fun y => F y * Real.log (F y)) x -
      condExp ν c F x * Real.log (condExp ν c F x) := rfl

omit [Fintype ι] in
theorem measurable_entSlice (c : ι) {F : (ι → X) → ℝ} (hFm : Measurable F) :
    Measurable (entSlice ν c F) := by
  have h1 := measurable_condExp ν c (hFm.mul (Real.measurable_log.comp hFm))
  have h2 := measurable_condExp ν c hFm
  have : entSlice ν c F = fun x => condExp ν c (fun y => F y * Real.log (F y)) x -
      condExp ν c F x * Real.log (condExp ν c F x) := funext (entSlice_eq ν c F)
  rw [this]
  exact h1.sub (h2.mul (Real.measurable_log.comp h2))

omit [Fintype ι] in
theorem bdd_entSlice (c : ι) {F : (ι → X) → ℝ} (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    {K : ℝ} (hK : ∀ x, F x ≤ K) : ∃ M, ∀ x, |entSlice ν c F x| ≤ M := by
  obtain ⟨C, hC⟩ := exists_mul_log_bound K
  have hb := condExp_bounds ν c (hFm.mul (Real.measurable_log.comp hFm)) (a := -C) (b := C)
    (fun y => abs_le.1 (hC _ (h0 y) (hK y)))
  have hb2 := condExp_bounds ν c hFm (a := 0) (b := K) (fun y => ⟨h0 y, hK y⟩)
  refine ⟨C + C, fun x => ?_⟩
  rw [entSlice_eq]
  have h3 := hC _ (hb2 x).1 (hb2 x).2
  have h4 := abs_le.1 (show |condExp ν c (fun y => F y * Real.log (F y)) x| ≤ C from
    abs_le.2 ⟨(hb x).1, (hb x).2⟩)
  calc _ ≤ |condExp ν c (fun y => F y * Real.log (F y)) x| +
        |condExp ν c F x * Real.log (condExp ν c F x)| := abs_sub _ _
    _ ≤ C + C := add_le_add (abs_le.2 h4) h3

omit [Fintype ι] in
/-- One-coordinate dual bound on every slice. -/
theorem slice_dual (c : ι) {F : (ι → X) → ℝ} (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    {K : ℝ} (hK : ∀ x, F x ≤ K) {H : (ι → X) → ℝ} (hHm : Measurable H) {B : ℝ}
    (hHb : ∀ x, |H x| ≤ B) (x : ι → X)
    (hnorm : ∫ t, Real.exp (H (update x c t)) ∂ν ≤ 1) :
    condExp ν c (fun y => F y * H y) x ≤ entSlice ν c F x :=
  integral_mul_le_entR ν (F := fun t => F (update x c t)) (hFm.comp (measurable_update x))
    (fun _ => h0 _) (K := K) (fun _ => hK _) (fun t => H (update x c t))
    (hHm.comp (measurable_update x)) ⟨B, fun _ => hHb _⟩ hnorm

/-- Chain of marginals `E_{c₁} E_{c₂} ⋯ E_{cₖ} g`. -/
noncomputable def chain (g : (ι → X) → ℝ) : List ι → (ι → X) → ℝ
  | [] => g
  | c :: l => condExp ν c (chain g l)

omit [Fintype ι] in
theorem chain_props {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    ∀ l : List ι, Measurable (chain ν (fun x => Real.exp (h x)) l) ∧
      ∀ x, Real.exp (-B) ≤ chain ν (fun x => Real.exp (h x)) l x ∧
        chain ν (fun x => Real.exp (h x)) l x ≤ Real.exp B
  | [] => ⟨Real.measurable_exp.comp hm, fun x => ⟨Real.exp_le_exp.2 (abs_le.1 (hB x)).1,
      Real.exp_le_exp.2 (abs_le.1 (hB x)).2⟩⟩
  | c :: l => by
    obtain ⟨h1, h2⟩ := chain_props hm hB l
    exact ⟨measurable_condExp ν c h1, condExp_bounds ν c h1 h2⟩

omit [Fintype ι] in
theorem abs_log_chain_le {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B)
    (l : List ι) (x : ι → X) : |Real.log (chain ν (fun x => Real.exp (h x)) l x)| ≤ B := by
  obtain ⟨_, hb⟩ := chain_props ν hm hB l
  obtain ⟨h1, h2⟩ := hb x
  have hpos : 0 < chain ν (fun x => Real.exp (h x)) l x := lt_of_lt_of_le (Real.exp_pos _) h1
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 h1, (Real.log_le_iff_le_exp hpos).2 h2⟩

theorem chain_integral {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    ∀ l : List ι, ∫ x, chain ν (fun x => Real.exp (h x)) l x ∂(Measure.pi fun _ : ι => ν) =
      ∫ x, Real.exp (h x) ∂(Measure.pi fun _ : ι => ν)
  | [] => rfl
  | c :: l => by
    obtain ⟨h1, h2⟩ := chain_props ν hm hB l
    have : ∫ x, chain ν (fun x => Real.exp (h x)) (c :: l) x ∂(Measure.pi fun _ : ι => ν) =
        ∫ x, chain ν (fun x => Real.exp (h x)) l x ∂(Measure.pi fun _ : ι => ν) :=
      integral_condExp ν c h1 (B := Real.exp B) fun x => by
        rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) (h2 x).1)]; exact (h2 x).2
    rw [this]
    exact chain_integral hm hB l

omit [Fintype ι] [IsProbabilityMeasure ν] in
theorem chain_indep (g : (ι → X) → ℝ) :
    ∀ (l : List ι) (x y : ι → X), (∀ i, i ∉ l → x i = y i) → chain ν g l x = chain ν g l y
  | [], x, y, hxy => by
    have : x = y := funext fun i => hxy i (by simp)
    subst this; rfl
  | c :: l, x, y, hxy => by
    show ∫ t, chain ν g l (update x c t) ∂ν = ∫ t, chain ν g l (update y c t) ∂ν
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    refine chain_indep g l _ _ fun i hi => ?_
    by_cases hic : i = c
    · subst hic; simp
    · rw [update_of_ne hic, update_of_ne hic]
      exact hxy i (by simp [hic, hi])

/-- The telescoping chain inequality. -/
theorem chain_dual {h : (ι → X) → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B)
    {F : (ι → X) → ℝ} (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) :
    ∀ l : List ι, ∫ x, F x * (h x - Real.log (chain ν (fun x => Real.exp (h x)) l x))
        ∂(Measure.pi fun _ : ι => ν) ≤
      (l.map fun c => ∫ x, entSlice ν c F x ∂(Measure.pi fun _ : ι => ν)).sum
  | [] => by
    simp [chain, Real.log_exp]
  | c :: l => by
    have ih := chain_dual hm hB hFm h0 hK l
    obtain ⟨hGm, hGb⟩ := chain_props ν hm hB l
    set G := chain ν (fun x => Real.exp (h x)) l with hG
    have hG'def : chain ν (fun x => Real.exp (h x)) (c :: l) = condExp ν c G := rfl
    have hG'm : Measurable (condExp ν c G) := measurable_condExp ν c hGm
    have hG'b := condExp_bounds ν c hGm hGb
    have hGpos : ∀ x, 0 < G x := fun x => lt_of_lt_of_le (Real.exp_pos _) (hGb x).1
    have hG'pos : ∀ x, 0 < condExp ν c G x :=
      fun x => lt_of_lt_of_le (Real.exp_pos _) (hG'b x).1
    have hlogG := abs_log_chain_le ν hm hB l
    have hlogG' := abs_log_chain_le ν hm hB (c :: l)
    rw [hG'def] at hlogG'
    rw [← hG] at hlogG
    set H : (ι → X) → ℝ := fun x => Real.log (G x) - Real.log (condExp ν c G x) with hH
    have hHm : Measurable H :=
      (Real.measurable_log.comp hGm).sub (Real.measurable_log.comp hG'm)
    have hHb : ∀ x, |H x| ≤ B + B := fun x =>
      (abs_sub _ _).trans (add_le_add (hlogG x) (hlogG' x))
    have hFHm : Measurable (fun y => F y * H y) := hFm.mul hHm
    have hFHb : ∀ y, |F y * H y| ≤ |K| * (B + B) := fun y => by
      rw [abs_mul, abs_of_nonneg (h0 y)]
      exact mul_le_mul ((hK y).trans (le_abs_self K)) (hHb y) (abs_nonneg _) (abs_nonneg _)
    have hcut : ∀ x, F x * (h x - Real.log (condExp ν c G x)) =
        F x * (h x - Real.log (G x)) + F x * H x := fun x => by simp only [hH]; ring
    -- normalisation on slices
    have hnorm : ∀ x, ∫ t, Real.exp (H (update x c t)) ∂ν ≤ 1 := by
      intro x
      have hpt : ∀ t, Real.exp (H (update x c t)) = G (update x c t) / condExp ν c G x := by
        intro t
        simp only [hH]
        rw [Real.exp_sub, Real.exp_log (hGpos _), Real.exp_log (hG'pos _), condExp_update]
      simp_rw [hpt]
      rw [integral_div]
      have : ∫ t, G (update x c t) ∂ν = condExp ν c G x := rfl
      rw [this, div_self (hG'pos x).ne']
    have hslice : ∫ x, F x * H x ∂(Measure.pi fun _ : ι => ν) ≤
        ∫ x, entSlice ν c F x ∂(Measure.pi fun _ : ι => ν) := by
      have h1 := integral_condExp ν c hFHm hFHb
      rw [← h1]
      obtain ⟨M, hM⟩ := bdd_entSlice ν c hFm h0 hK
      refine integral_mono
        (integrable_of_bdd_meas (measurable_condExp ν c hFHm) (C := |K| * (B + B)) fun x => ?_)
        (integrable_of_bdd_meas (measurable_entSlice ν c hFm) hM)
        fun x => slice_dual ν c hFm h0 hK hHm hHb x (hnorm x)
      have hb := condExp_bounds ν c hFHm (a := -(|K| * (B + B))) (b := |K| * (B + B))
        (fun y => abs_le.1 (hFHb y)) x
      exact abs_le.2 hb
    have hI1 : Integrable (fun x => F x * (h x - Real.log (G x))) (Measure.pi fun _ : ι => ν) :=
      integrable_of_bdd_meas (hFm.mul (hm.sub (Real.measurable_log.comp hGm)))
        (C := |K| * (B + B)) fun y => by
        rw [abs_mul, abs_of_nonneg (h0 y)]
        exact mul_le_mul ((hK y).trans (le_abs_self K))
          ((abs_sub _ _).trans (add_le_add (hB y) (hlogG y))) (abs_nonneg _) (abs_nonneg _)
    have hI2 : Integrable (fun x => F x * H x) (Measure.pi fun _ : ι => ν) :=
      integrable_of_bdd_meas hFHm hFHb
    rw [hG'def]
    simp_rw [hcut]
    rw [integral_add hI1 hI2, List.map_cons, List.sum_cons]
    linarith [ih, hslice]

end

omit [MeasurableSpace X] [Fintype ι] [DecidableEq ι] in
theorem sub_mul_log_nonneg {F : (ι → X) → ℝ} (h0 : ∀ x, 0 ≤ F x) {h : (ι → X) → ℝ} (G : (ι → X) → ℝ)
    (hG : ∀ x, G x ≤ 1) (hGpos : ∀ x, 0 < G x) (x : ι → X) :
    F x * h x ≤ F x * (h x - Real.log (G x)) := by
  have : Real.log (G x) ≤ 0 := Real.log_nonpos (hGpos x).le (hG x)
  nlinarith [h0 x]

/-- **Sub-additivity of entropy on product measures.**  For a probability measure `ν` on `X`,
`μ = ν^{⊗ι}` and a bounded measurable `F ≥ 0` on `ι → X`:
`Ent_μ(F) ≤ ∑_c ∫ Ent_ν(t ↦ F (update x c t)) dμ(x)`. -/
theorem entR_subadditive (ν : Measure X) [IsProbabilityMeasure ν] {F : (ι → X) → ℝ}
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) :
    entR (Measure.pi fun _ : ι => ν) F ≤
      ∑ c : ι, ∫ x, entR ν (fun t => F (update x c t)) ∂(Measure.pi fun _ : ι => ν) := by
  refine entR_le_of_dual _ hFm h0 hK fun h hm hb h1 => ?_
  obtain ⟨B, hB⟩ := hb
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have hall : ∀ i, i ∈ l := fun i => by simp [hl]
  obtain ⟨hGm, hGb⟩ := chain_props ν hm hB l
  have hconst : ∀ x y, chain ν (fun x => Real.exp (h x)) l x = chain ν (fun x => Real.exp (h x)) l y :=
    fun x y => chain_indep ν _ l x y fun i hi => absurd (hall i) hi
  have hval : ∀ x, chain ν (fun x => Real.exp (h x)) l x =
      ∫ y, Real.exp (h y) ∂(Measure.pi fun _ : ι => ν) := by
    intro x
    rw [← chain_integral ν hm hB l]
    have : (fun y => chain ν (fun x => Real.exp (h x)) l y) =
        fun _ => chain ν (fun x => Real.exp (h x)) l x := funext fun y => hconst y x
    rw [this]
    simp
  have hG1 : ∀ x, chain ν (fun x => Real.exp (h x)) l x ≤ 1 := fun x => by
    rw [hval x]; exact h1
  have hGpos : ∀ x, 0 < chain ν (fun x => Real.exp (h x)) l x :=
    fun x => lt_of_lt_of_le (Real.exp_pos _) (hGb x).1
  have hmain := chain_dual ν hm hB hFm h0 hK l
  have hsum : (l.map fun c => ∫ x, entSlice ν c F x ∂(Measure.pi fun _ : ι => ν)).sum =
      ∑ c : ι, ∫ x, entR ν (fun t => F (update x c t)) ∂(Measure.pi fun _ : ι => ν) := by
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
      ((abs_sub _ _).trans (add_le_add (hB y) (abs_log_chain_le ν hm hB l y))) (abs_nonneg _)
      (abs_nonneg _)

/-- The same statement for the frozen `entropyExt`. -/
theorem entropyExt_subadditive (ν : Measure X) [IsProbabilityMeasure ν] {F : (ι → X) → ℝ}
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) :
    entropyExt (Measure.pi fun _ : ι => ν) (fun x => (F x).toNNReal)
        hFm.real_toNNReal.aemeasurable ≤
      ENNReal.ofReal (∑ c : ι, ∫ x, entR ν (fun t => F (update x c t))
        ∂(Measure.pi fun _ : ι => ν)) := by
  rw [entropyExt_eq_ofReal_entR _ F hFm h0 hK]
  exact ENNReal.ofReal_le_ofReal (entR_subadditive ν hFm h0 hK)

end UniformLSI.Lib.LSI
