module

public import Mathlib
public import UniformLSI.Lib.GroundState.Defs

/-!
# Square completion for the weak divergence-free carrier

Node `thm:mobile-coulomb-forms#ibp-square-completion`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Calculus

variable {d m : ℕ}

noncomputable section

def hessEntry {d m : ℕ} (F : Config d m → ℝ) (X : Config d m) (c c' : Fin m × Fin d) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (F ∘ coverProj) y (EuclideanSpace.single c' 1)) (coverRep X)
    (EuclideanSpace.single c 1)

def gradEntry {d m : ℕ} (F : Config d m → ℝ) (X : Config d m) (c : Fin m × Fin d) : ℝ :=
  fderiv ℝ (F ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1)

theorem fderiv_coverRep_coverProj (F : Config d m → ℝ) (z : Cover d m) (c : Fin m × Fin d) :
    fderiv ℝ (F ∘ coverProj) (coverRep (coverProj z)) (EuclideanSpace.single c 1) =
      fderiv ℝ (F ∘ coverProj) z (EuclideanSpace.single c 1) := by
  rw [← Lib.Poincare.gradient_apply, ← Lib.Poincare.gradient_apply,
    gradient_comp_coverProj_eq F (y := z) (y' := coverRep (coverProj z))
      (by rw [coverProj_coverRep])]

theorem comp_coverProj_gradEntry (F : Config d m → ℝ) (c : Fin m × Fin d) :
    (fun X => gradEntry F X c) ∘ coverProj =
      fun z => fderiv ℝ (F ∘ coverProj) z (EuclideanSpace.single c 1) := by
  funext z
  exact fderiv_coverRep_coverProj F z c

theorem isSmoothTest_gradEntry {F : Config d m → ℝ} (hF : IsSmoothTest F) (c : Fin m × Fin d) :
    IsSmoothTest fun X => gradEntry F X c := by
  unfold IsSmoothTest
  rw [comp_coverProj_gradEntry]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hessEntry_eq (F : Config d m → ℝ) (X : Config d m) (c c' : Fin m × Fin d) :
    hessEntry F X c c' = gradEntry (fun X => gradEntry F X c') X c := by
  unfold hessEntry
  change _ = fderiv ℝ ((fun X => gradEntry F X c') ∘ coverProj) (coverRep X)
    (EuclideanSpace.single c 1)
  rw [comp_coverProj_gradEntry]

theorem isSmoothTest_hessEntry {F : Config d m → ℝ} (hF : IsSmoothTest F) (c c' : Fin m × Fin d) :
    IsSmoothTest fun X => hessEntry F X c c' := by
  simp_rw [hessEntry_eq]
  exact isSmoothTest_gradEntry (isSmoothTest_gradEntry hF c') c

theorem isSmoothTest_mul {f g : Config d m → ℝ} (hf : IsSmoothTest f) (hg : IsSmoothTest g) :
    IsSmoothTest fun X => f X * g X := hf.mul hg

theorem isSmoothTest_exp_neg {V : Config d m → ℝ} (hV : IsSmoothTest V) :
    IsSmoothTest fun X => Real.exp (-V X) := (hV.neg).exp

theorem gradEntry_mul {f g : Config d m → ℝ} (hf : IsSmoothTest f) (hg : IsSmoothTest g)
    (X : Config d m) (c : Fin m × Fin d) :
    gradEntry (fun X => f X * g X) X c = f X * gradEntry g X c + gradEntry f X c * g X := by
  have hfd : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X) :=
    (hf.differentiable (by simp)) _
  have hgd : DifferentiableAt ℝ (g ∘ coverProj) (coverRep X) :=
    (hg.differentiable (by simp)) _
  have e : (fun X => f X * g X) ∘ coverProj = fun z => (f ∘ coverProj) z * (g ∘ coverProj) z := rfl
  unfold gradEntry
  rw [e, fderiv_fun_mul hfd hgd]
  simp [Function.comp_apply, coverProj_coverRep, mul_comm]

theorem gradEntry_exp_neg {V : Config d m → ℝ} (hV : IsSmoothTest V) (X : Config d m)
    (c : Fin m × Fin d) :
    gradEntry (fun X => Real.exp (-V X)) X c = -(Real.exp (-V X) * gradEntry V X c) := by
  have hVd : DifferentiableAt ℝ (V ∘ coverProj) (coverRep X) :=
    (hV.differentiable (by simp)) _
  have e : (fun X => Real.exp (-V X)) ∘ coverProj = fun z => Real.exp (-(V ∘ coverProj) z) := rfl
  unfold gradEntry
  rw [e]
  have h : HasFDerivAt (fun z => Real.exp (-(V ∘ coverProj) z))
      (Real.exp (-(V ∘ coverProj) (coverRep X)) • -fderiv ℝ (V ∘ coverProj) (coverRep X))
      (coverRep X) := hVd.hasFDerivAt.neg.exp
  rw [h.fderiv]
  simp [Function.comp_apply, coverProj_coverRep]

theorem quad_single_add {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (i j : ι)
    (s : ℝ) :
    (Pi.single i 1 + s • Pi.single j 1 : ι → ℝ) ⬝ᵥ M *ᵥ (Pi.single i 1 + s • Pi.single j 1 : ι → ℝ)
      = M i i + s * M i j + s * M j i + s ^ 2 * M j j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem dot_single_add {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (s : ℝ) :
    (Pi.single i 1 + s • Pi.single j 1 : ι → ℝ) ⬝ᵥ (Pi.single i 1 + s • Pi.single j 1 : ι → ℝ)
      = 1 + s ^ 2 + 2 * s * (if i = j then 1 else 0) := by
  by_cases h : i = j
  · subst h
    simp [dotProduct, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  · simp [dotProduct, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, h, Ne.symm h]
    ring

theorem abs_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {C : ℝ}
    (hs : M.transpose = M) (h0 : ∀ ξ : ι → ℝ, 0 ≤ ξ ⬝ᵥ M *ᵥ ξ)
    (hC : ∀ ξ : ι → ℝ, ξ ⬝ᵥ M *ᵥ ξ ≤ C * (ξ ⬝ᵥ ξ)) (i j : ι) : |M i j| ≤ |C| := by
  have hji : M j i = M i j := by
    have := congrFun (congrFun hs i) j
    simpa [Matrix.transpose_apply] using this
  have hp := quad_single_add M i j 1
  have hn := quad_single_add M i j (-1)
  have hpd := dot_single_add i j 1
  have hnd := dot_single_add i j (-1)
  have hp1 := hC (Pi.single i 1 + (1:ℝ) • Pi.single j 1)
  have hn0 := h0 (Pi.single i 1 + (-1:ℝ) • Pi.single j 1)
  have hn1 := hC (Pi.single i 1 + (-1:ℝ) • Pi.single j 1)
  have hp0 := h0 (Pi.single i 1 + (1:ℝ) • Pi.single j 1)
  rw [hp, hpd] at *
  rw [hn] at hn0 hn1
  rw [hnd] at hn1
  have hq : (if i = j then (1:ℝ) else 0) = 0 ∨ (if i = j then (1:ℝ) else 0) = 1 := by
    split_ifs <;> simp
  have hCa : C ≤ |C| := le_abs_self C
  have hCn : 0 ≤ |C| := abs_nonneg C
  rw [abs_le]
  rcases hq with hq | hq <;> rw [hq] at hp1 hn1 <;> constructor <;> nlinarith [neg_abs_le C]

theorem quad_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hs : M.transpose = M)
    (a b : ι → ℝ) : a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := by
  have h : ∀ i j, M i j = M j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]; ring

theorem quad_sub_smul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hs : M.transpose = M)
    (s t : ι → ℝ) (w : ℝ) :
    (s - w • t) ⬝ᵥ M *ᵥ (s - w • t) =
      s ⬝ᵥ M *ᵥ s - 2 * w * (s ⬝ᵥ M *ᵥ t) + w ^ 2 * (t ⬝ᵥ M *ᵥ t) := by
  have := quad_symm hs t s
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [this]; ring

theorem gradEntry_W {v V : Config d m → ℝ} (hv : IsSmoothTest v) (hV : IsSmoothTest V)
    (X : Config d m) (c c' : Fin m × Fin d) :
    gradEntry (fun X => v X * v X * gradEntry V X c' * Real.exp (-V X)) X c =
      2 * (v X * gradEntry v X c * gradEntry V X c' * Real.exp (-V X)) +
        v X * v X * hessEntry V X c c' * Real.exp (-V X) -
        v X * v X * gradEntry V X c' * gradEntry V X c * Real.exp (-V X) := by
  have hvv : IsSmoothTest fun X => v X * v X := hv.mul hv
  have ht : IsSmoothTest fun X => gradEntry V X c' := isSmoothTest_gradEntry hV c'
  have hvvt : IsSmoothTest fun X => v X * v X * gradEntry V X c' := hvv.mul ht
  have hE := isSmoothTest_exp_neg hV
  have h1 := gradEntry_mul (f := fun X => v X * v X * gradEntry V X c')
    (g := fun X => Real.exp (-V X)) hvvt hE X c
  have h2 := gradEntry_mul (f := fun X => v X * v X) (g := fun X => gradEntry V X c') hvv ht X c
  have h3 := gradEntry_mul (f := v) (g := v) hv hv X c
  have h4 := gradEntry_exp_neg hV X c
  have h5 := hessEntry_eq V X c c'
  beta_reduce at h1 h2 h3 h4
  rw [h1, h2, h3, h4, ← h5]
  ring

theorem norm_labeledGradient_sq {v : Config d m → ℝ} (hv : IsSmoothTest v) (X : Config d m) :
    ‖labeledGradient v hv X‖ ^ 2 =
      (fun c => gradEntry v X c) ⬝ᵥ (fun c => gradEntry v X c) := by
  rw [labeledGradient, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs, Lib.Poincare.gradient_apply]
  simp only [sq]
  rfl

theorem ibp_square_completion {d m : ℕ}
    {B : Config d m → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} {q : Config d m → ℝ} {C qp : ℝ}
    (hBm : ∀ c c', Measurable fun X => B X c c') (hq : Measurable q)
    (hq0 : ∀ X, 0 ≤ q X) (hqp : ∀ X, q X ≤ qp)
    (hBs : ∀ᵐ X ∂configHaar d m, (B X).transpose = B X)
    (hB0 : ∀ᵐ X ∂configHaar d m, ∀ ξ : Fin m × Fin d → ℝ, 0 ≤ ξ ⬝ᵥ (B X) *ᵥ ξ)
    (hBC : ∀ᵐ X ∂configHaar d m, ∀ ξ : Fin m × Fin d → ℝ, ξ ⬝ᵥ (B X) *ᵥ ξ ≤ C * (ξ ⬝ᵥ ξ))
    (hdiv : ∀ φ : Config d m → ℝ, IsSmoothTest φ → ∀ c' : Fin m × Fin d,
      ∑ c, ∫ X, q X * B X c c' * gradEntry φ X c ∂configHaar d m = 0)
    {V : Config d m → ℝ} (hV : IsSmoothTest V) {v : Config d m → ℝ} (hv : IsSmoothTest v) :
    ∫ X, (-(v X ^ 2 * ∑ c, ∑ c', B X c c' * hessEntry V X c c')) *
        (q X * Real.exp (-V X)) ∂configHaar d m ≤
      ∫ X, (fun ξ : Fin m × Fin d → ℝ => ξ ⬝ᵥ (B X) *ᵥ ξ) (gradEntry v X) *
        (q X * Real.exp (-V X)) ∂configHaar d m ∧
    ∫ X, (fun ξ : Fin m × Fin d → ℝ => ξ ⬝ᵥ (B X) *ᵥ ξ) (gradEntry v X) *
        (q X * Real.exp (-V X)) ∂configHaar d m ≤
      C * ∫ X, ‖labeledGradient v hv X‖ ^ 2 * (q X * Real.exp (-V X)) ∂configHaar d m := by
  classical
  have hmeas : ∀ {g : Config d m → ℝ}, IsSmoothTest g → Measurable g :=
    fun hg => measurable_of_isSmoothTest hg
  have hqp0 : 0 ≤ qp := le_trans (hq0 (fun _ => 0)) (hqp _)
  have hBb : ∀ᵐ X ∂configHaar d m, ∀ c c', |B X c c'| ≤ |C| := by
    filter_upwards [hBs, hB0, hBC] with X h1 h2 h3 c c'
    exact abs_entry_le h1 h2 h3 c c'
  have hI : ∀ (c c' : Fin m × Fin d) {g : Config d m → ℝ}, IsSmoothTest g →
      Integrable (fun X => q X * B X c c' * g X) (configHaar d m) := by
    intro c c' g hg
    obtain ⟨Cg, hCg⟩ := exists_bound_of_isSmoothTest hg
    refine Integrable.of_bound ((hq.mul (hBm c c')).mul (hmeas hg)).aestronglyMeasurable
      (qp * |C| * Cg) ?_
    filter_upwards [hBb] with X hX
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hq0 X)]
    exact mul_le_mul (mul_le_mul (hqp X) (hX c c') (abs_nonneg _) hqp0) (hCg X) (abs_nonneg _)
      (mul_nonneg hqp0 (abs_nonneg _))
  have hI0 : ∀ {g : Config d m → ℝ}, IsSmoothTest g →
      Integrable (fun X => q X * g X) (configHaar d m) := by
    intro g hg
    obtain ⟨Cg, hCg⟩ := exists_bound_of_isSmoothTest hg
    refine Integrable.of_bound (hq.mul (hmeas hg)).aestronglyMeasurable (qp * Cg) ?_
    refine Filter.Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 X)]
    exact mul_le_mul (hqp X) (hCg X) (abs_nonneg _) hqp0
  have hE := isSmoothTest_exp_neg hV
  have hW : ∀ c', IsSmoothTest fun X => v X * v X * gradEntry V X c' * Real.exp (-V X) :=
    fun c' => ((hv.mul hv).mul (isSmoothTest_gradEntry hV c')).mul hE
  have hzero : ∫ X, ∑ c, ∑ c', q X * B X c c' *
      gradEntry (fun X => v X * v X * gradEntry V X c' * Real.exp (-V X)) X c
        ∂configHaar d m = 0 := by
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _
      (fun c' _ => hI c c' (isSmoothTest_gradEntry (hW c') c)))]
    have h2 : ∀ c ∈ (Finset.univ : Finset (Fin m × Fin d)),
        ∫ X, ∑ c', q X * B X c c' *
          gradEntry (fun X => v X * v X * gradEntry V X c' * Real.exp (-V X)) X c
            ∂configHaar d m = ∑ c', ∫ X, q X * B X c c' *
          gradEntry (fun X => v X * v X * gradEntry V X c' * Real.exp (-V X)) X c
            ∂configHaar d m := fun c _ =>
      integral_finsetSum _ (fun c' _ => hI c c' (isSmoothTest_gradEntry (hW c') c))
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    exact Finset.sum_eq_zero fun c' _ => hdiv _ (hW c') c'
  obtain ⟨F1, hF1⟩ : ∃ F : Config d m → ℝ, ∀ X, F X = ∑ c, ∑ c', q X * B X c c' *
      (v X * gradEntry v X c * gradEntry V X c' * Real.exp (-V X)) := ⟨_, fun _ => rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : Config d m → ℝ, ∀ X, F X = ∑ c, ∑ c', q X * B X c c' *
      (v X * v X * hessEntry V X c c' * Real.exp (-V X)) := ⟨_, fun _ => rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F : Config d m → ℝ, ∀ X, F X = ∑ c, ∑ c', q X * B X c c' *
      (v X * v X * gradEntry V X c' * gradEntry V X c * Real.exp (-V X)) := ⟨_, fun _ => rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F : Config d m → ℝ, ∀ X, F X = ∑ c, ∑ c', q X * B X c c' *
      (gradEntry v X c * gradEntry v X c' * Real.exp (-V X)) := ⟨_, fun _ => rfl⟩
  have hi1 : Integrable F1 (configHaar d m) := by
    have : F1 = fun X => ∑ c, ∑ c', q X * B X c c' *
        (v X * gradEntry v X c * gradEntry V X c' * Real.exp (-V X)) := funext hF1
    rw [this]
    exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
      hI c c' (((hv.mul (isSmoothTest_gradEntry hv c)).mul (isSmoothTest_gradEntry hV c')).mul hE)
  have hi2 : Integrable F2 (configHaar d m) := by
    have : F2 = fun X => ∑ c, ∑ c', q X * B X c c' *
        (v X * v X * hessEntry V X c c' * Real.exp (-V X)) := funext hF2
    rw [this]
    exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
      hI c c' (((hv.mul hv).mul (isSmoothTest_hessEntry hV c c')).mul hE)
  have hi3 : Integrable F3 (configHaar d m) := by
    have : F3 = fun X => ∑ c, ∑ c', q X * B X c c' *
        (v X * v X * gradEntry V X c' * gradEntry V X c * Real.exp (-V X)) := funext hF3
    rw [this]
    exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
      hI c c' ((((hv.mul hv).mul (isSmoothTest_gradEntry hV c')).mul
        (isSmoothTest_gradEntry hV c)).mul hE)
  have hi4 : Integrable F4 (configHaar d m) := by
    have : F4 = fun X => ∑ c, ∑ c', q X * B X c c' *
        (gradEntry v X c * gradEntry v X c' * Real.exp (-V X)) := funext hF4
    rw [this]
    exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
      hI c c' (((isSmoothTest_gradEntry hv c).mul (isSmoothTest_gradEntry hv c')).mul hE)
  have hG : ∫ X, (2 * F1 X + F2 X - F3 X) ∂configHaar d m = 0 := by
    rw [← hzero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only []
    rw [hF1 X, hF2 X, hF3 X, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [gradEntry_W hv hV]
    ring
  have hlin : 2 * ∫ X, F1 X ∂configHaar d m + ∫ X, F2 X ∂configHaar d m -
      ∫ X, F3 X ∂configHaar d m = 0 := by
    have hA : Integrable (fun X => 2 * F1 X + F2 X) (configHaar d m) :=
      (hi1.const_mul 2).add hi2
    rw [integral_sub hA hi3, integral_add (hi1.const_mul 2) hi2, integral_const_mul] at hG
    exact hG
  -- pointwise forms
  have hT1 : ∀ X, (-(v X ^ 2 * ∑ c, ∑ c', B X c c' * hessEntry V X c c')) *
      (q X * Real.exp (-V X)) = -F2 X := by
    intro X
    rw [hF2 X, neg_mul, neg_inj]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hT2 : ∀ X, (fun ξ : Fin m × Fin d → ℝ => ξ ⬝ᵥ (B X) *ᵥ ξ) (gradEntry v X) *
      (q X * Real.exp (-V X)) = F4 X := by
    intro X
    rw [hF4 X]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hF1' : ∀ X, F1 X = q X * Real.exp (-V X) * (v X *
      ((fun c => gradEntry v X c) ⬝ᵥ B X *ᵥ (fun c => gradEntry V X c))) := by
    intro X
    rw [hF1 X]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hF3' : ∀ X, F3 X = q X * Real.exp (-V X) * (v X ^ 2 *
      ((fun c => gradEntry V X c) ⬝ᵥ B X *ᵥ (fun c => gradEntry V X c))) := by
    intro X
    rw [hF3 X]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hF4' : ∀ X, F4 X = q X * Real.exp (-V X) *
      ((fun c => gradEntry v X c) ⬝ᵥ B X *ᵥ (fun c => gradEntry v X c)) := by
    intro X
    rw [hF4 X]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hqE : ∀ X, 0 ≤ q X * Real.exp (-V X) := fun X => mul_nonneg (hq0 X) (Real.exp_pos _).le
  have hlg : IsSmoothTest fun X => (∑ c, gradEntry v X c * gradEntry v X c) * Real.exp (-V X) :=
    (ContDiff.sum fun c _ => (isSmoothTest_gradEntry hv c).mul (isSmoothTest_gradEntry hv c)).mul hE
  have hi5 : Integrable (fun X => ‖labeledGradient v hv X‖ ^ 2 * (q X * Real.exp (-V X)))
      (configHaar d m) := by
    refine (hI0 hlg).congr (Filter.Eventually.of_forall fun X => ?_)
    simp only []
    rw [norm_labeledGradient_sq hv X]
    simp only [dotProduct]
    ring
  constructor
  · have e1 : ∫ X, (-(v X ^ 2 * ∑ c, ∑ c', B X c c' * hessEntry V X c c')) *
        (q X * Real.exp (-V X)) ∂configHaar d m = ∫ X, (2 * F1 X - F3 X) ∂configHaar d m := by
      rw [integral_sub (hi1.const_mul 2) hi3, integral_const_mul,
        integral_congr_ae (Filter.Eventually.of_forall hT1), integral_neg]
      linarith
    have e2 : ∫ X, (fun ξ : Fin m × Fin d → ℝ => ξ ⬝ᵥ (B X) *ᵥ ξ) (gradEntry v X) *
        (q X * Real.exp (-V X)) ∂configHaar d m = ∫ X, F4 X ∂configHaar d m :=
      integral_congr_ae (Filter.Eventually.of_forall hT2)
    rw [e1, e2]
    refine integral_mono_ae ((hi1.const_mul 2).sub hi3) hi4 ?_
    filter_upwards [hBs, hB0] with X h1 h2
    have hs := quad_sub_smul h1 (fun c => gradEntry v X c) (fun c => gradEntry V X c) (v X)
    have h3 := h2 ((fun c => gradEntry v X c) - v X • (fun c => gradEntry V X c))
    have h4 := mul_nonneg (hqE X) h3
    rw [hs] at h4
    show 2 * F1 X - F3 X ≤ F4 X
    rw [hF1' X, hF3' X, hF4' X]
    nlinarith [h4]
  · have e2 : ∫ X, (fun ξ : Fin m × Fin d → ℝ => ξ ⬝ᵥ (B X) *ᵥ ξ) (gradEntry v X) *
        (q X * Real.exp (-V X)) ∂configHaar d m = ∫ X, F4 X ∂configHaar d m :=
      integral_congr_ae (Filter.Eventually.of_forall hT2)
    rw [e2, ← integral_const_mul]
    refine integral_mono_ae hi4 (hi5.const_mul C) ?_
    filter_upwards [hBC] with X h1
    have h2 := h1 (fun c => gradEntry v X c)
    rw [hF4' X, norm_labeledGradient_sq hv X]
    nlinarith [mul_le_mul_of_nonneg_left h2 (hqE X)]

end

end UniformLSI.Lib.Mobile
