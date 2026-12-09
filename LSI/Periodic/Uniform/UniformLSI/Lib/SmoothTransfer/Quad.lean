module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Gauss
public import UniformLSI.Lib.ReplGap.Basic

/-!
# Gaussian averages of quadratic forms

`∫ g_μ(y) (α + Σ β_j (y_j - μ_j) + Σ γ_{jl} (y_j - μ_j)(y_l - μ_l)) dy = α + Σ_j γ_{jj}`, and the
Fubini form with coefficients depending boundedly and measurably on a second variable.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI.Lib.ReplGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `α + Σ_j β_j z_j + Σ_{j,l} γ_{jl} z_j z_l`. -/
noncomputable def qf (α : ℝ) (β : ι → ℝ) (γ : ι → ι → ℝ) (z : ι → ℝ) : ℝ :=
  α + ∑ j, β j * z j + ∑ j, ∑ l, γ j l * (z j * z l)

omit [DecidableEq ι] in
theorem gk_mul_qf (μ y : ι → ℝ) (α : ℝ) (β : ι → ℝ) (γ : ι → ι → ℝ) :
    gk μ y * qf α β γ (y - μ) = α * gk μ y + ∑ j, β j * (gk μ y * (y j - μ j)) +
      ∑ j, ∑ l, γ j l * (gk μ y * ((y j - μ j) * (y l - μ l))) := by
  simp only [qf, Pi.sub_apply, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem integrable_gk_mul_qf (μ : ι → ℝ) (α : ℝ) (β : ι → ℝ) (γ : ι → ι → ℝ) :
    Integrable fun y => gk μ y * qf α β γ (y - μ) := by
  simp_rw [gk_mul_qf]
  exact (((integrable_gk μ).const_mul α).add (integrable_finsetSum _ fun j _ =>
    (integrable_gk_mul_sub μ j).const_mul (β j))).add (integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (integrable_gk_mul_sub_mul μ j l).const_mul (γ j l))

theorem integral_gk_mul_qf (μ : ι → ℝ) (α : ℝ) (β : ι → ℝ) (γ : ι → ι → ℝ) :
    ∫ y, gk μ y * qf α β γ (y - μ) = α + ∑ j, γ j j := by
  simp_rw [gk_mul_qf]
  have h1 := ((integrable_gk μ).const_mul α)
  have h2 : Integrable fun y => ∑ j, β j * (gk μ y * (y j - μ j)) :=
    integrable_finsetSum _ fun j _ => (integrable_gk_mul_sub μ j).const_mul (β j)
  have h3 : ∀ j, Integrable fun y => ∑ l, γ j l * (gk μ y * ((y j - μ j) * (y l - μ l))) :=
    fun j => integrable_finsetSum _ fun l _ => (integrable_gk_mul_sub_mul μ j l).const_mul (γ j l)
  have h12 : Integrable fun y => α * gk μ y + ∑ j, β j * (gk μ y * (y j - μ j)) := h1.add h2
  rw [integral_add h12 (integrable_finsetSum _ fun j _ => h3 j), integral_add h1 h2,
    integral_const_mul, integral_gk, integral_finsetSum _ fun j _ => h3 j,
    integral_finsetSum _ fun j _ => (integrable_gk_mul_sub μ j).const_mul (β j)]
  simp_rw [integral_const_mul, integral_gk_mul_sub]
  have h4 : ∀ j, ∫ y, ∑ l, γ j l * (gk μ y * ((y j - μ j) * (y l - μ l))) = γ j j := fun j => by
    rw [integral_finsetSum _ fun l _ => (integrable_gk_mul_sub_mul μ j l).const_mul (γ j l)]
    simp_rw [integral_const_mul, integral_gk_mul_sub_mul]
    simp
  simp_rw [h4]
  simp

omit [DecidableEq ι] in
theorem abs_qf_le (α : ℝ) (β : ι → ℝ) (γ : ι → ι → ℝ) (z : ι → ℝ) :
    |qf α β γ z| ≤ (|α| + ∑ j, |β j| + ∑ j, ∑ l, |γ j l|) * (1 + ∑ j, z j ^ 2) := by
  set R := 1 + ∑ j, z j ^ 2
  have hS : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hz2 : ∀ j, z j ^ 2 ≤ ∑ j, z j ^ 2 := fun j =>
    Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hz1 : ∀ j, |z j| ≤ R := fun j => by
    have : |z j| ≤ 1 + z j ^ 2 := by
      rw [← sq_abs (z j)]; nlinarith [sq_nonneg (|z j| - 1), abs_nonneg (z j)]
    linarith [hz2 j]
  have hzz : ∀ j l, |z j * z l| ≤ R := fun j l => by
    rw [abs_mul]
    have h1 := hz2 j
    have h2 := hz2 l
    have : |z j| * |z l| ≤ (z j ^ 2 + z l ^ 2) / 2 := by
      rw [← sq_abs (z j), ← sq_abs (z l)]; nlinarith [sq_nonneg (|z j| - |z l|)]
    have h3 : (z j ^ 2 + z l ^ 2) / 2 ≤ ∑ j, z j ^ 2 := by linarith
    linarith
  have hR : 1 ≤ R := by linarith
  unfold qf
  calc |α + ∑ j, β j * z j + ∑ j, ∑ l, γ j l * (z j * z l)|
      ≤ |α| + ∑ j, |β j * z j| + ∑ j, ∑ l, |γ j l * (z j * z l)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))) ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ |α| * R + ∑ j, |β j| * R + ∑ j, ∑ l, |γ j l| * R := by
        refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_))
          (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_)
        · nlinarith [abs_nonneg α]
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz1 j) (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzz j l) (abs_nonneg _)
    _ = _ := by simp only [← Finset.sum_mul, add_mul]

/-- **Fubini for Gaussian quadratic forms.** -/
theorem integral_integral_gk_qf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Ω → ι → ℝ} (hμ : Measurable μ) {α : Ω → ℝ} {β : Ω → ι → ℝ}
    {γ : Ω → ι → ι → ℝ} (hα : BM α) (hβ : ∀ j, BM fun ω => β ω j)
    (hγ : ∀ j l, BM fun ω => γ ω j l) :
    Integrable (fun y => ∫ ω, gk (μ ω) y * qf (α ω) (β ω) (γ ω) (y - μ ω) ∂P) ∧
      ∫ y, ∫ ω, gk (μ ω) y * qf (α ω) (β ω) (γ ω) (y - μ ω) ∂P =
        ∫ ω, (α ω + ∑ j, γ ω j j) ∂P := by
  set H : (ι → ℝ) × Ω → ℝ := fun p => gk (μ p.2) p.1 * qf (α p.2) (β p.2) (γ p.2) (p.1 - μ p.2)
  have hz : ∀ j, Measurable fun p : (ι → ℝ) × Ω => (p.1 - μ p.2) j := fun j =>
    ((measurable_pi_apply j).comp measurable_fst).sub
      ((measurable_pi_apply j).comp (hμ.comp measurable_snd))
  have hHm : Measurable H := by
    refine (measurable_gk_comp hμ).mul ?_
    unfold qf
    refine ((hα.1.comp measurable_snd).add (Finset.measurable_sum _ fun j _ =>
      ((hβ j).1.comp measurable_snd).mul (hz j))).add (Finset.measurable_sum _ fun j _ =>
        Finset.measurable_sum _ fun l _ => ((hγ j l).1.comp measurable_snd).mul
          ((hz j).mul (hz l)))
  obtain ⟨Cα, -, hCα⟩ := hα.exists_bound
  choose Cβ _ hCβ using fun j => (hβ j).exists_bound
  choose Cγ _ hCγ using fun j l => (hγ j l).exists_bound
  have hb : ∀ y ω, |H (y, ω)| ≤ (Cα + ∑ j, Cβ j + ∑ j, ∑ l, Cγ j l) *
      (gk (μ ω) y * (1 + ∑ j, (y j - μ ω j) ^ 2)) := fun y ω => by
    simp only [H]
    rw [abs_mul, abs_of_pos (gk_pos _ _), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (gk_pos _ _).le
    refine (abs_qf_le _ _ _ _).trans ?_
    simp only [Pi.sub_apply]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact add_le_add (add_le_add (hCα ω) (Finset.sum_le_sum fun j _ => hCβ j ω))
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hCγ j l ω)
  have hint := integrable_gauss_prod (P := P) hHm hb
  refine ⟨hint.integral_prod_left, ?_⟩
  have hswap := integral_integral_swap (f := fun y ω => H (y, ω)) hint
  simp only [H] at hswap
  rw [hswap]
  simp_rw [integral_gk_mul_qf]

end UniformLSI.Lib.SmoothTransfer
