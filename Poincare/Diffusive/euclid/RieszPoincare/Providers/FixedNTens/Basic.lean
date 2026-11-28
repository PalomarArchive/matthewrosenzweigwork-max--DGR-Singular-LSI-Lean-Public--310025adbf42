import RieszPoincare.Providers.EuclidBulk.OneLabel

/-!
# Generic tools for the kernel-free fixed-`n` tensorization (lane E-38)


source L3714–L3747): a single-sweep path argument, no Markov kernels.

* `ofReal_variance_eq_half_lintegral` — the pathwise variance identity
  `Var_μ g = ½ ∫∫ |g x − g y|² dμ dμ` (ℝ≥0∞ form);
* `pathPt` and `lintegral_pathPt` — the path `X → (Z₁, X_{≥2}) → … → Z` and the fact that the
  `k`-th step `(pathPt k X Z, Z k)` of a pair `(X, Z) ∼ μ^n ⊗ μ^n` is distributed as `μ^n ⊗ μ`;
* `lintegral_ins` — integrating out one label (`μ^{m+1} ≅ μ ⊗ μ^m`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RieszPoincare.Providers.FixedNTens

/-! ### The pathwise variance identity -/

section Variance

variable {α : Type*} [MeasurableSpace α]

/-- `Var_μ g = ½ ∫∫ |g x − g y|² dμ(x) dμ(y)` for bounded measurable `g`. -/
theorem ofReal_variance_eq_half_lintegral (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    ENNReal.ofReal (variance g μ) =
      2⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2) ∂μ ∂μ := by
  set m := ∫ x, g x ∂μ with hm
  set V := variance g μ with hVdef
  have hV0 : 0 ≤ V := variance_nonneg g μ
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
  have hhi : Integrable (fun x => g x - m) μ := hgi.sub (integrable_const _)
  have hh2i : Integrable (fun x => (g x - m) ^ 2) μ := by
    refine Integrable.of_bound ((hg.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((M + |m|) ^ 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have h1 : |g x - m| ≤ M + |m| := (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hV : V = ∫ x, (g x - m) ^ 2 ∂μ := variance_eq_integral hg.aemeasurable
  have hmean : ∫ x, (g x - m) ∂μ = 0 := by
    rw [integral_sub hgi (integrable_const _)]; simp [hm]
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2) ∂μ =
      ENNReal.ofReal ((g x - m) ^ 2 + V) := by
    intro x
    have hsplit : (fun y => (g x - g y) ^ 2) = fun y =>
        ((g x - m) ^ 2 - (2 * (g x - m)) * (g y - m)) + (g y - m) ^ 2 := by
      funext y; ring
    have hi1 : Integrable (fun y => (g x - m) ^ 2 - (2 * (g x - m)) * (g y - m)) μ :=
      (integrable_const _).sub (hhi.const_mul _)
    have hint : Integrable (fun y => (g x - g y) ^ 2) μ := by
      rw [hsplit]; exact hi1.add hh2i
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => sq_nonneg _)]
    congr 1
    rw [hsplit, integral_add hi1 hh2i, integral_sub (integrable_const _) (hhi.const_mul _),
      integral_const_mul, hmean, ← hV]
    simp
  simp_rw [hinner]
  have hout : Integrable (fun x => (g x - m) ^ 2 + V) μ := hh2i.add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hout
    (Filter.Eventually.of_forall fun x => add_nonneg (sq_nonneg _) hV0),
    integral_add hh2i (integrable_const _), ← hV]
  simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul]
  rw [ENNReal.ofReal_add hV0 hV0, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end Variance

/-! ### Paths between two configurations -/

section Path

variable {E : Type*}

/-- The `j`-th point of the single-sweep path from `X` to `Z`: labels `< j` from `Z`, the
others from `X`. -/
def pathPt {n : ℕ} (j : ℕ) (X Z : Fin n → E) : Fin n → E :=
  fun a => if (a : ℕ) < j then Z a else X a

lemma pathPt_zero {n : ℕ} (X Z : Fin n → E) : pathPt 0 X Z = X := by
  funext a; simp [pathPt]

lemma pathPt_last {n : ℕ} (X Z : Fin n → E) : pathPt n X Z = Z := by
  funext a; simp [pathPt, a.isLt]

lemma pathPt_succ {n : ℕ} (k : Fin n) (X Z : Fin n → E) :
    pathPt ((k : ℕ) + 1) X Z = Function.update (pathPt k X Z) k (Z k) := by
  funext a
  by_cases h : a = k
  · subst h; simp [pathPt]
  · rw [Function.update_of_ne h]
    have : (a : ℕ) ≠ k := fun h' => h (Fin.ext h')
    simp only [pathPt]
    by_cases h2 : (a : ℕ) < k
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

variable [MeasurableSpace E]

lemma measurable_pathPt {n : ℕ} (j : ℕ) :
    Measurable fun p : (Fin n → E) × (Fin n → E) => pathPt j p.1 p.2 := by
  refine measurable_pi_lambda _ fun a => ?_
  by_cases h : (a : ℕ) < j
  · simp only [pathPt, if_pos h]; exact (measurable_pi_apply a).comp measurable_snd
  · simp only [pathPt, if_neg h]; exact (measurable_pi_apply a).comp measurable_fst

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- **Path step law.** For `(X, Z) ∼ μ^n ⊗ μ^n`, the pair `(pathPt k X Z, Z k)` (the current
point of the path and the new site of label `k`) is distributed as `μ^n ⊗ μ`. -/
theorem lintegral_pathPt {n : ℕ} (k : Fin n) {F : (Fin n → E) × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, ∫⁻ Z, F (pathPt k X Z, Z k) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) =
      ∫⁻ Y, ∫⁻ z, F (Y, z) ∂μ ∂(Measure.pi fun _ => μ) := by
  classical
  set π := Measure.pi fun _ : Fin n => μ with hπ
  let A := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)
  have hA : MeasurePreserving A (Measure.pi fun _ : Fin n => μ.prod μ) (π.prod π) :=
    measurePreserving_arrowProdEquivProdArrow E E (Fin n) (fun _ => μ) (fun _ => μ)
  let sw : Fin n → E × E → E × E := fun a => if (a : ℕ) < k then Prod.swap else id
  have hsw : MeasurePreserving (fun (p : Fin n → E × E) (a : Fin n) => sw a (p a))
      (Measure.pi fun _ : Fin n => μ.prod μ) (Measure.pi fun _ : Fin n => μ.prod μ) := by
    refine measurePreserving_pi _ _ fun a => ?_
    by_cases h : (a : ℕ) < k
    · simp only [sw, if_pos h]; exact Measure.measurePreserving_swap
    · simp only [sw, if_neg h]; exact MeasurePreserving.id _
  have hT := hA.comp (hsw.comp (MeasurePreserving.symm A hA))
  set T := A ∘ (fun (p : Fin n → E × E) (a : Fin n) => sw a (p a)) ∘ A.symm with hTdef
  have hTeq : ∀ p : (Fin n → E) × (Fin n → E), T p = (pathPt k p.1 p.2, pathPt k p.2 p.1) := by
    intro p
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · by_cases h : a < k
      · have h' : (a : ℕ) < k := h
        simp [hTdef, A, sw, pathPt, h, h', MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow]
      · have h' : ¬ (a : ℕ) < k := h
        simp [hTdef, A, sw, pathPt, h, h', MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow]
    · by_cases h : a < k
      · have h' : (a : ℕ) < k := h
        simp [hTdef, A, sw, pathPt, h, h', MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow]
      · have h' : ¬ (a : ℕ) < k := h
        simp [hTdef, A, sw, pathPt, h, h', MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow]
  let G : (Fin n → E) × (Fin n → E) → ℝ≥0∞ := fun q => F (q.1, q.2 k)
  have hG : Measurable G :=
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hGT : ∀ p, G (T p) = F (pathPt k p.1 p.2, p.2 k) := by
    intro p
    simp only [G, hTeq]
    congr 2
    simp [pathPt]
  calc ∫⁻ X, ∫⁻ Z, F (pathPt k X Z, Z k) ∂π ∂π
      = ∫⁻ p, G (T p) ∂(π.prod π) := by
        rw [lintegral_prod (fun p => G (T p)) (hG.comp hT.measurable).aemeasurable]
        simp only [hGT]
    _ = ∫⁻ p, G p ∂(π.prod π) := hT.lintegral_comp hG
    _ = ∫⁻ Y, ∫⁻ Z, F (Y, Z k) ∂π ∂π := lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ Y, ∫⁻ z, F (Y, z) ∂μ ∂π := by
        refine lintegral_congr fun Y => ?_
        exact (measurePreserving_eval (fun _ : Fin n => μ) k).lintegral_comp
          (hF.comp (measurable_const.prodMk measurable_id))

end Path

/-! ### Integrating out one label -/

section OneLabel

open RieszPoincare.Providers.EuclidBulk

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

/-- `∫ F dμ^{m+1} = ∫ μ(dx) ∫ μ^m(dY') F(ins k x Y')`. -/
theorem lintegral_ins {m : ℕ} (k : Fin (m + 1)) {F : (Fin (m + 1) → E) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ Y, F Y ∂(Measure.pi fun _ => μ) =
      ∫⁻ x, ∫⁻ Y', F (ins k x Y') ∂(Measure.pi fun _ : Fin m => μ) ∂μ := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) k
  have hFi : Measurable fun p : E × (Fin m → E) => F (ins k p.1 p.2) := hF.comp (measurable_ins k)
  rw [← lintegral_prod _ hFi.aemeasurable, ← e.lintegral_comp hFi]
  refine lintegral_congr fun Y => ?_
  exact congrArg F (ins_self k Y).symm

lemma ins_apply_self {m : ℕ} (k : Fin (m + 1)) (x : E) (Y' : Fin m → E) : ins k x Y' k = x := by
  rw [ins_eq]; exact Fin.insertNth_apply_same _ _ _

lemma ins_apply_succAbove {m : ℕ} (k : Fin (m + 1)) (x : E) (Y' : Fin m → E) (j : Fin m) :
    ins k x Y' (k.succAbove j) = Y' j := by
  rw [ins_eq]; exact Fin.insertNth_apply_succAbove _ _ _ _

lemma ins_comp_succAbove {m : ℕ} (k : Fin (m + 1)) (x : E) (Y' : Fin m → E) :
    (fun j => ins k x Y' (k.succAbove j)) = Y' := by
  funext j; exact ins_apply_succAbove k x Y' j

end OneLabel

end RieszPoincare.Providers.FixedNTens
