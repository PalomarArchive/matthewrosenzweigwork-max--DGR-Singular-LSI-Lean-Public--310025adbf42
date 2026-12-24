module

public import Mathlib
public import UniformLSI.Frozen.CollisionSet
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.Core.Profile
public import UniformLSI.Lib.Core.PairMeasure

/-!
# Pair cutoffs `χ(X) = ∏_{i<j} Φ(S(X_i - X_j))`

* `χ` is a smooth labeled test (its cover lift is a finite product of smooth functions);
* if `Φ = 0` on `t ≤ τ` (`τ > 0`), then `h χ` is supported away from every collision;
* if `Φ_n → 1` on `t > 0`, then `χ_n → 1` off collisions;
* `|∇χ|² ≤ N² ∑_{p} 16π² d Φ'(S_p)² S_p`, hence, using the law of pair differences,
  `∫ |∇χ|² dm^{⊗N} ≤ N² · 16π² d · N² · ∫ Φ'(S)² S dm`.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ContDiff

namespace UniformLSI.Lib.Core

open UniformLSI UniformLSI.Lib.Calculus

variable {d N : ℕ}

/-! ### The surrogate on the cover -/

/-- Coordinate differences `y_{(i,k)} - y_{(j,k)}` as continuous linear functionals. -/
noncomputable def coordDiff (p : Fin N × Fin N) (k : Fin d) : Cover d N →L[ℝ] ℝ :=
  EuclideanSpace.proj (p.1, k) - EuclideanSpace.proj (p.2, k)

theorem coordDiff_apply (p : Fin N × Fin N) (k : Fin d) (y : Cover d N) :
    coordDiff p k y = y (p.1, k) - y (p.2, k) := rfl

theorem abs_coordDiff_le (p : Fin N × Fin N) (k : Fin d) (y : Cover d N) :
    |coordDiff p k y| ≤ 2 * ‖y‖ := by
  rw [coordDiff_apply]
  have h1 := PiLp.norm_apply_le y (p.1, k)
  have h2 := PiLp.norm_apply_le y (p.2, k)
  rw [Real.norm_eq_abs] at h1 h2
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (y (p.1, k)), le_abs_self (y (p.2, k))]
  · linarith [le_abs_self (y (p.1, k)), neg_abs_le (y (p.2, k))]

theorem norm_coordDiff_le (p : Fin N × Fin N) (k : Fin d) : ‖coordDiff p k‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    rw [Real.norm_eq_abs]; exact abs_coordDiff_le p k v

/-- The pair surrogate on the cover. -/
noncomputable def sCov (p : Fin N × Fin N) (y : Cover d N) : ℝ :=
  ∑ k, sinSq (coordDiff p k y)

theorem sTor_coverProj (p : Fin N × Fin N) (y : Cover d N) :
    sTor (coverProj y p.1 - coverProj y p.2) = sCov p y := by
  unfold sTor sCov
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordDiff_apply, ← circSq_coe, AddCircle.coe_sub]
  rfl

theorem sCov_coverRep (p : Fin N × Fin N) (X : Config d N) :
    sCov p (coverRep X) = sTor (X p.1 - X p.2) := by
  rw [← sTor_coverProj, coverProj_coverRep]

theorem contDiff_sinSq : ContDiff ℝ ∞ sinSq :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2

theorem contDiff_sCov (p : Fin N × Fin N) : ContDiff ℝ ∞ (sCov (d := d) p) :=
  ContDiff.sum fun k _ => contDiff_sinSq.comp (coordDiff p k).contDiff

/-- The derivative of `sin²(π t)`. -/
noncomputable def sinSqD (t : ℝ) : ℝ := 2 * Real.sin (π * t) * (Real.cos (π * t) * π)

theorem hasDerivAt_sinSq (t : ℝ) : HasDerivAt sinSq (sinSqD t) t := by
  have h1 : HasDerivAt (fun t => π * t) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h3 := h1.sin.pow 2
  unfold sinSq sinSqD
  convert h3 using 1
  norm_num

theorem abs_sinSqD_le (t : ℝ) : |sinSqD t| ≤ 2 * π * |Real.sin (π * t)| := by
  unfold sinSqD
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have := Real.abs_cos_le_one (π * t)
  calc 2 * |Real.sin (π * t)| * (|Real.cos (π * t)| * π)
      = (2 * π * |Real.sin (π * t)|) * |Real.cos (π * t)| := by ring
    _ ≤ 2 * π * |Real.sin (π * t)| := mul_le_of_le_one_right (by positivity) this

theorem hasFDerivAt_sCov (p : Fin N × Fin N) (y : Cover d N) :
    HasFDerivAt (sCov p) (∑ k, sinSqD (coordDiff p k y) • coordDiff p k) y :=
  HasFDerivAt.fun_sum fun k _ =>
    (hasDerivAt_sinSq _).comp_hasFDerivAt y (coordDiff p k).hasFDerivAt

theorem norm_fderiv_sCov_sq (p : Fin N × Fin N) (y : Cover d N) :
    ‖fderiv ℝ (sCov p) y‖ ^ 2 ≤ 16 * π ^ 2 * d * sCov p y := by
  have hD : ‖fderiv ℝ (sCov p) y‖ ≤ ∑ k, 4 * π * |Real.sin (π * coordDiff p k y)| := by
    rw [(hasFDerivAt_sCov p y).fderiv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |sinSqD (coordDiff p k y)| * ‖coordDiff p k‖
        ≤ (2 * π * |Real.sin (π * coordDiff p k y)|) * 2 :=
          mul_le_mul (abs_sinSqD_le _) (norm_coordDiff_le p k) (norm_nonneg _) (by positivity)
      _ = 4 * π * |Real.sin (π * coordDiff p k y)| := by ring
  calc ‖fderiv ℝ (sCov p) y‖ ^ 2
      ≤ (∑ k, 4 * π * |Real.sin (π * coordDiff p k y)|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hD 2
    _ ≤ (Finset.univ : Finset (Fin d)).card *
          ∑ k, (4 * π * |Real.sin (π * coordDiff p k y)|) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = 16 * π ^ 2 * d * sCov p y := by
        simp only [Finset.card_univ, Fintype.card_fin, sCov, sinSq, mul_pow, sq_abs,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-! ### Pair factors and the cutoff on the cover -/

/-- Pair factor on the cover. -/
noncomputable def pairCov (Φ : ℝ → ℝ) (p : Fin N × Fin N) (y : Cover d N) : ℝ :=
  if p.1 < p.2 then Φ (sCov p y) else 1

/-- The cutoff on the cover. -/
noncomputable def cutCov (Φ : ℝ → ℝ) (y : Cover d N) : ℝ := ∏ p : Fin N × Fin N, pairCov Φ p y

theorem contDiff_pairCov {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : Fin N × Fin N) :
    ContDiff ℝ ∞ (pairCov (d := d) Φ p) := by
  unfold pairCov
  split_ifs
  · exact hΦ.comp (contDiff_sCov p)
  · exact contDiff_const

theorem contDiff_cutCov {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (cutCov (d := d) (N := N) Φ) :=
  contDiff_prod fun p _ => contDiff_pairCov hΦ p

theorem abs_pairCov_le {Φ : ℝ → ℝ} (hΦb : ∀ t, |Φ t| ≤ 1) (p : Fin N × Fin N)
    (y : Cover d N) : |pairCov Φ p y| ≤ 1 := by
  unfold pairCov
  split_ifs
  · exact hΦb _
  · simp

/-- Energy density of a pair factor. -/
noncomputable def pairEn (Φ' : ℝ → ℝ) (p : Fin N × Fin N) (t : ℝ) : ℝ :=
  if p.1 < p.2 then Φ' t ^ 2 * t else 0

theorem norm_fderiv_pairCov_sq {Φ Φ' : ℝ → ℝ} (hΦ' : ∀ t, HasDerivAt Φ (Φ' t) t)
    (p : Fin N × Fin N) (y : Cover d N) :
    ‖fderiv ℝ (pairCov Φ p) y‖ ^ 2 ≤ 16 * π ^ 2 * d * pairEn Φ' p (sCov p y) := by
  unfold pairEn
  by_cases hp : p.1 < p.2
  · have he : pairCov (d := d) Φ p = fun y => Φ (sCov p y) := by
      funext y; simp [pairCov, hp]
    have hF : HasFDerivAt (fun y => Φ (sCov p y)) (Φ' (sCov p y) • fderiv ℝ (sCov p) y) y :=
      (hΦ' _).comp_hasFDerivAt y (hasFDerivAt_sCov p y).differentiableAt.hasFDerivAt
    rw [he, hF.fderiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hp, ↓reduceIte]
    have := norm_fderiv_sCov_sq p y
    calc Φ' (sCov p y) ^ 2 * ‖fderiv ℝ (sCov p) y‖ ^ 2
        ≤ Φ' (sCov p y) ^ 2 * (16 * π ^ 2 * d * sCov p y) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = 16 * π ^ 2 * d * (Φ' (sCov p y) ^ 2 * sCov p y) := by ring
  · have he : pairCov (d := d) Φ p = fun _ => 1 := by
      funext y; simp [pairCov, hp]
    rw [he]
    simp [hp]

/-- `‖D ∏ fᵢ‖ ≤ ∑ ‖D fᵢ‖` when every factor is bounded by one. -/
theorem norm_fderiv_prod_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → E → ℝ} (hd : ∀ i, ContDiff ℝ 1 (f i))
    (hb : ∀ i y, |f i y| ≤ 1) (x : E) :
    ‖fderiv ℝ (fun y => ∏ i ∈ s, f i y) x‖ ≤ ∑ i ∈ s, ‖fderiv ℝ (f i) x‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hP : Differentiable ℝ fun y => ∏ i ∈ s, f i y :=
      (contDiff_prod fun i _ => hd i).differentiable one_ne_zero
    have he : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; rw [Finset.prod_insert ha]
    rw [he, fderiv_fun_mul ((hd a).differentiable one_ne_zero x) (hP x), Finset.sum_insert ha]
    have hPb : |∏ i ∈ s, f i x| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hb i x
    calc ‖f a x • fderiv ℝ (fun y => ∏ i ∈ s, f i y) x +
          (∏ i ∈ s, f i x) • fderiv ℝ (f a) x‖
        ≤ ‖f a x • fderiv ℝ (fun y => ∏ i ∈ s, f i y) x‖ +
          ‖(∏ i ∈ s, f i x) • fderiv ℝ (f a) x‖ := norm_add_le _ _
      _ ≤ 1 * ‖fderiv ℝ (fun y => ∏ i ∈ s, f i y) x‖ + 1 * ‖fderiv ℝ (f a) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
          · exact hb a x
      _ ≤ ‖fderiv ℝ (f a) x‖ + ∑ i ∈ s, ‖fderiv ℝ (f i) x‖ := by linarith

theorem norm_fderiv_cutCov_sq {Φ Φ' : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ' : ∀ t, HasDerivAt Φ (Φ' t) t) (hΦb : ∀ t, |Φ t| ≤ 1) (y : Cover d N) :
    ‖fderiv ℝ (cutCov Φ) y‖ ^ 2 ≤
      ((N : ℝ) * N) * ∑ p : Fin N × Fin N, 16 * π ^ 2 * d * pairEn Φ' p (sCov p y) := by
  have hd : ∀ p : Fin N × Fin N, ContDiff ℝ 1 (pairCov (d := d) Φ p) := fun p =>
    (contDiff_pairCov hΦ p).of_le (by exact_mod_cast le_top)
  have h1 := norm_fderiv_prod_le (Finset.univ : Finset (Fin N × Fin N)) hd
    (abs_pairCov_le hΦb) y
  calc ‖fderiv ℝ (cutCov Φ) y‖ ^ 2
      ≤ (∑ p : Fin N × Fin N, ‖fderiv ℝ (pairCov Φ p) y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card *
          ∑ p : Fin N × Fin N, ‖fderiv ℝ (pairCov Φ p) y‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ ((N : ℝ) * N) * ∑ p : Fin N × Fin N, 16 * π ^ 2 * d * pairEn Φ' p (sCov p y) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        push_cast
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p _ => norm_fderiv_pairCov_sq hΦ' p y) (by positivity)

/-! ### The cutoff on configurations -/

/-- The pair cutoff `χ(X) = ∏_{i<j} Φ(S(X_i - X_j))`. -/
noncomputable def cutoff (Φ : ℝ → ℝ) (X : Config d N) : ℝ :=
  ∏ p : Fin N × Fin N, if p.1 < p.2 then Φ (sTor (X p.1 - X p.2)) else 1

theorem cutoff_comp_coverProj (Φ : ℝ → ℝ) :
    cutoff (d := d) (N := N) Φ ∘ coverProj = cutCov Φ := by
  funext y
  simp only [Function.comp_apply, cutoff, cutCov, pairCov]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [sTor_coverProj]

theorem cutoff_eq_cutCov_coverRep (Φ : ℝ → ℝ) (X : Config d N) :
    cutoff Φ X = cutCov Φ (coverRep X) := by
  rw [← cutoff_comp_coverProj, Function.comp_apply, coverProj_coverRep]

theorem isSmoothTest_cutoff {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    IsSmoothTest (cutoff (d := d) (N := N) Φ) := by
  unfold IsSmoothTest
  rw [cutoff_comp_coverProj]
  exact contDiff_cutCov hΦ

theorem cutoff_nonneg {Φ : ℝ → ℝ} (hΦ0 : ∀ t, 0 ≤ Φ t) (X : Config d N) : 0 ≤ cutoff Φ X :=
  Finset.prod_nonneg fun p _ => by split_ifs <;> simp [hΦ0]

theorem cutoff_le_one {Φ : ℝ → ℝ} (hΦ0 : ∀ t, 0 ≤ Φ t) (hΦ1 : ∀ t, Φ t ≤ 1)
    (X : Config d N) : cutoff Φ X ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ => by split_ifs <;> simp [hΦ0]) fun p _ => by
    split_ifs <;> simp [hΦ1]

theorem continuous_pairSubSTor (i j : Fin N) :
    Continuous fun X : Config d N => sTor (X i - X j) :=
  continuous_sTor.comp ((continuous_apply i).sub (continuous_apply j))

/-- **Support away from collisions.** -/
theorem disjoint_tsupport_mul_cutoff {Φ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hΦ0 : ∀ t, t ≤ τ → Φ t = 0) (h : Config d N → ℝ) :
    Disjoint (tsupport fun X => h X * cutoff Φ X) (collisionSet d N) := by
  set U : Set (Config d N) := {X | ∃ p : Fin N × Fin N, p.1 < p.2 ∧ sTor (X p.1 - X p.2) < τ}
  have hU : IsOpen U := by
    have : U = ⋃ p : {p : Fin N × Fin N // p.1 < p.2}, {X | sTor (X p.1.1 - X p.1.2) < τ} := by
      ext X
      simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [this]
    exact isOpen_iUnion fun p => isOpen_lt (continuous_pairSubSTor _ _) continuous_const
  have hts : tsupport (fun X => h X * cutoff Φ X) ⊆ Uᶜ := by
    refine closure_minimal (fun X hX hXU => hX ?_) hU.isClosed_compl
    obtain ⟨p, hp, hlt⟩ := hXU
    have : cutoff Φ X = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp, hΦ0 _ hlt.le])
    simp [this]
  have hcoll : collisionSet d N ⊆ U := by
    rintro X ⟨i, j, hij, heq⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨(i, j), hlt, by simp [heq, sTor_zero, hτ]⟩
    · exact ⟨(j, i), hlt, by simp [heq, sTor_zero, hτ]⟩
  exact Set.disjoint_of_subset hts hcoll disjoint_compl_left

/-- **Convergence off collisions.** -/
theorem tendsto_cutoff {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ t, 0 < t → Tendsto (fun n => Φ n t) atTop (𝓝 1))
    {X : Config d N} (hX : X ∉ collisionSet d N) :
    Tendsto (fun n => cutoff (Φ n) X) atTop (𝓝 1) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin N × Fin N))
    (f := fun p n => if p.1 < p.2 then Φ n (sTor (X p.1 - X p.2)) else 1)
    (a := fun _ => 1) fun p _ => by
      by_cases hp : p.1 < p.2
      · simp only [hp, ↓reduceIte]
        refine hΦ _ (sTor_pos_of_ne_zero fun h0 => hX ?_)
        exact ⟨p.1, p.2, hp.ne, sub_eq_zero.1 h0⟩
      · simp only [hp, ↓reduceIte]
        exact tendsto_const_nhds
  simpa [cutoff] using h

/-! ### Energy -/

theorem integrable_of_continuous_torus {G : Torus d → ℝ} (hG : Continuous G) :
    Integrable G (torusHaar d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact Integrable.of_bound hG.aestronglyMeasurable C
    (ae_of_all _ fun x => hC x (Set.mem_univ x))

theorem integral_pairSub {i j : Fin N} (hij : i ≠ j) {G : Torus d → ℝ} (hG : Continuous G) :
    ∫ X, G (X i - X j) ∂configHaar d N = ∫ x, G x ∂torusHaar d := by
  have hmp := measurePreserving_pairSub (d := d) hij
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  rw [hmp.map_eq]
  exact hG.aestronglyMeasurable

theorem integrable_pairSub {i j : Fin N} (hij : i ≠ j) {G : Torus d → ℝ} (hG : Continuous G) :
    Integrable (fun X : Config d N => G (X i - X j)) (configHaar d N) :=
  ((measurePreserving_pairSub (d := d) hij).integrable_comp hG.aestronglyMeasurable).2
    (integrable_of_continuous_torus hG)

/-- **Energy bound** for the cutoff, in `L²(m^{⊗N})`. -/
theorem integral_norm_fderiv_cutCov_sq_le {Φ Φ' : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ' : ∀ t, HasDerivAt Φ (Φ' t) t) (hΦb : ∀ t, |Φ t| ≤ 1) (hΦ'c : Continuous Φ')
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∫ x, Φ' (sTor x) ^ 2 * sTor x ∂torusHaar d ≤ B) :
    ∫ X, ‖fderiv ℝ (cutCov Φ) (coverRep X)‖ ^ 2 ∂configHaar d N ≤
      ((N : ℝ) * N) * (16 * π ^ 2 * d * ((N : ℝ) * N * B)) := by
  have hGc : Continuous fun x : Torus d => Φ' (sTor x) ^ 2 * sTor x :=
    ((hΦ'c.comp continuous_sTor).pow 2).mul continuous_sTor
  have hint : ∀ p : Fin N × Fin N, Integrable
      (fun X : Config d N => pairEn Φ' p (sTor (X p.1 - X p.2))) (configHaar d N) := by
    intro p
    unfold pairEn
    by_cases hp : p.1 < p.2
    · simp only [hp, ↓reduceIte]
      exact integrable_pairSub hp.ne hGc
    · simp only [hp, ↓reduceIte]
      exact integrable_zero _ _ _
  have hle : ∀ p : Fin N × Fin N,
      ∫ X, pairEn Φ' p (sTor (X p.1 - X p.2)) ∂configHaar d N ≤ B := by
    intro p
    unfold pairEn
    by_cases hp : p.1 < p.2
    · simp only [hp, ↓reduceIte]
      rw [integral_pairSub hp.ne hGc]
      exact hB
    · simp only [hp, ↓reduceIte, integral_zero]
      exact hB0
  calc ∫ X, ‖fderiv ℝ (cutCov Φ) (coverRep X)‖ ^ 2 ∂configHaar d N
      ≤ ∫ X, ((N : ℝ) * N) * ∑ p : Fin N × Fin N,
          16 * π ^ 2 * d * pairEn Φ' p (sTor (X p.1 - X p.2)) ∂configHaar d N := by
        refine integral_mono_of_nonneg (ae_of_all _ fun X => sq_nonneg _) ?_
          (ae_of_all _ fun X => ?_)
        · exact (integrable_finsetSum _ fun p _ => (hint p).const_mul _).const_mul _
        · have := norm_fderiv_cutCov_sq hΦ hΦ' hΦb (coverRep X)
          simp only [sCov_coverRep] at this
          exact this
    _ = ((N : ℝ) * N) * (16 * π ^ 2 * d *
          ∑ p : Fin N × Fin N, ∫ X, pairEn Φ' p (sTor (X p.1 - X p.2)) ∂configHaar d N) := by
        rw [integral_const_mul, integral_finsetSum _ fun p _ => (hint p).const_mul _]
        simp_rw [integral_const_mul]
        simp only [Finset.mul_sum]
    _ ≤ ((N : ℝ) * N) * (16 * π ^ 2 * d * ((N : ℝ) * N * B)) := by
        gcongr
        calc ∑ p : Fin N × Fin N, ∫ X, pairEn Φ' p (sTor (X p.1 - X p.2)) ∂configHaar d N
            ≤ ∑ _p : Fin N × Fin N, B := Finset.sum_le_sum fun p _ => hle p
          _ = (N : ℝ) * N * B := by simp

end UniformLSI.Lib.Core
