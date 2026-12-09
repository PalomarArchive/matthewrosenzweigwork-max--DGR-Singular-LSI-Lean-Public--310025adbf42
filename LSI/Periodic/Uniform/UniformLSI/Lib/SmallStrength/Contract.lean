module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Weights

/-!
# One-site density comparison and the weighted contraction estimate

For `i ≠ j ∈ S`, changing site `j` from `Z j` to `z'` changes the one-site conditional density
`pd G i · u` by at most `L [h(u - Z j) + h(u - z')] + 2 L a_h pd'(u)`  (`L = 2M`), and the
weighted `L¹` distance satisfies `∫ w |pd - pd'| ≤ C₀ a_h (w(Z j) + w z')`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- standing hypotheses of the covariance step -/
structure Cx (G : Data d ι) (M b D : ℝ) : Prop where
  good : G.Good M b
  hD : 1 ≤ D
  conv : ∀ᵐ x ∂torusHaar d, convH G.v x ≤ D * aH G.v * hFun G.v x

/-- the constant `C₀` -/
def C0 (M D : ℝ) : ℝ := 2 * M * (D + 1) + 2 * (2 * M) ^ 2

/-- a function with a constant `g u - g u' ≤ s u + s u'` is within `s` of a constant -/
theorem abs_integral_mul_le {g s f : Torus d → ℝ} (B : ℝ) (_hg : ∀ u, |g u| ≤ B)
    (hgs : ∀ u u', g u - g u' ≤ s u + s u')
    (hf : Integrable f (torusHaar d)) (hf0 : ∫ u, f u ∂torusHaar d = 0)
    (h1 : Integrable (fun u => g u * f u) (torusHaar d))
    (h2 : Integrable (fun u => s u * |f u|) (torusHaar d)) :
    |∫ u, g u * f u ∂torusHaar d| ≤ ∫ u, s u * |f u| ∂torusHaar d := by
  · obtain ⟨c, hc1, hc2⟩ : ∃ c, (∀ u, g u - s u ≤ c) ∧ (∀ u, c ≤ g u + s u) := by
      have hbdd : BddAbove (Set.range fun u => g u - s u) := by
        refine ⟨g 0 + s 0, ?_⟩
        rintro _ ⟨u, rfl⟩
        have := hgs u 0; simp only; linarith
      refine ⟨⨆ u, (g u - s u), fun u => le_ciSup hbdd u, fun u => ciSup_le fun u' => ?_⟩
      have := hgs u' u; linarith
    have hgc : ∀ u, |g u - c| ≤ s u := fun u => abs_le.mpr ⟨by linarith [hc2 u], by linarith [hc1 u]⟩
    have hsum : ∫ u, g u * f u ∂torusHaar d = ∫ u, (g u - c) * f u ∂torusHaar d := by
      have : (fun u => (g u - c) * f u) = fun u => g u * f u - c * f u := by funext u; ring
      rw [this, integral_sub h1 (hf.const_mul c), integral_const_mul, hf0]; ring
    have hint : Integrable (fun u => (g u - c) * f u) (torusHaar d) := by
      have : (fun u => (g u - c) * f u) = fun u => g u * f u - c * f u := by funext u; ring
      rw [this]; exact h1.sub (hf.const_mul c)
    rw [hsum]
    calc |∫ u, (g u - c) * f u ∂torusHaar d| ≤ ∫ u, |(g u - c) * f u| ∂torusHaar d :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u, s u * |f u| ∂torusHaar d := by
          refine integral_mono hint.abs h2 fun u => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hgc u) (abs_nonneg _)

/-- the oscillation bound with weight `W` -/
def Osc (G : Data d ι) (W : Torus d → ℝ) (t : ℝ) (H : (ι → Torus d) → ℝ) : Prop :=
  ∀ (Z : ι → Torus d) (j : ι), j ∈ G.S → ∀ z' : Torus d,
    |H (Function.update Z j z') - H Z| ≤ t * (W (Z j) + W z')

/-- `F_x` restricted to the active set -/
def Fs (G : Data d ι) (x : Torus d) (Z : ι → Torus d) : ℝ :=
  Real.exp (-∑ a ∈ G.S, G.v (x - Z a))

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_Fs {G : Data d ι} {M : ℝ} (hG : G.Ok M) (x : Torus d) : Measurable (Fs G x) :=
  Real.measurable_exp.comp (Finset.measurable_sum _ fun a _ =>
    hG.vm.comp (measurable_const.sub (measurable_pi_apply a))).neg

omit [Fintype ι] [DecidableEq ι] in
theorem Fs_nonneg (G : Data d ι) (x : Torus d) (Z : ι → Torus d) : 0 ≤ Fs G x Z :=
  Real.exp_nonneg _

omit [Fintype ι] [DecidableEq ι] in
theorem Fs_le_one {G : Data d ι} {M : ℝ} (hG : G.Ok M) (x : Torus d) (Z : ι → Torus d) :
    Fs G x Z ≤ 1 := by
  unfold Fs
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun a _ => hG.v0 _

omit [Fintype ι] in
theorem Fs_update_diff {G : Data d ι} {M : ℝ} (hG : G.Ok M) (x : Torus d) {j : ι} (hj : j ∈ G.S)
    (Z : ι → Torus d) (z' : Torus d) :
    |Fs G x (Function.update Z j z') - Fs G x Z| ≤ hFun G.v (x - Z j) + hFun G.v (x - z') := by
  have e : ∀ w : ι → Torus d, ∑ a ∈ G.S, G.v (x - w a) =
      G.v (x - w j) + ∑ a ∈ G.S.erase j, G.v (x - w a) := fun w => (Finset.add_sum_erase _ _ hj).symm
  have e2 : ∑ a ∈ G.S.erase j, G.v (x - Function.update Z j z' a) =
      ∑ a ∈ G.S.erase j, G.v (x - Z a) :=
    Finset.sum_congr rfl fun a ha => by simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  unfold Fs
  rw [e Z, e (Function.update Z j z'), e2, Function.update_self]
  set A := ∑ a ∈ G.S.erase j, G.v (x - Z a) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => hG.v0 _
  have hr0 : 0 ≤ Real.exp (-A) := Real.exp_nonneg _
  have hr1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 := hG.v0 (x - Z j)
  have h2 := hG.v0 (x - z')
  have e1 : Real.exp (-G.v (x - Z j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e1' : Real.exp (-G.v (x - z')) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have p1 := Real.exp_pos (-G.v (x - Z j))
  have p2 := Real.exp_pos (-G.v (x - z'))
  have hexp : ∀ (a : ℝ), Real.exp (-(a + A)) = Real.exp (-a) * Real.exp (-A) := fun a => by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, hexp]
  unfold hFun
  have : Real.exp (-G.v (x - z')) * Real.exp (-A) - Real.exp (-G.v (x - Z j)) * Real.exp (-A) =
      (Real.exp (-G.v (x - z')) - Real.exp (-G.v (x - Z j))) * Real.exp (-A) := by ring
  rw [this, abs_mul, abs_of_nonneg hr0]
  have h3 : |Real.exp (-G.v (x - z')) - Real.exp (-G.v (x - Z j))| ≤
      (1 - Real.exp (-G.v (x - Z j))) + (1 - Real.exp (-G.v (x - z'))) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc |Real.exp (-G.v (x - z')) - Real.exp (-G.v (x - Z j))| * Real.exp (-A)
      ≤ |Real.exp (-G.v (x - z')) - Real.exp (-G.v (x - Z j))| * 1 :=
        mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h3

omit [Fintype ι] in
theorem Fs_osc {G : Data d ι} {M D : ℝ} (hG : G.Ok M) (z₀ : Torus d) :
    Osc G (ww G.v D z₀) 1 (Fs G z₀) := by
  intro Z j hj z'
  refine (Fs_update_diff hG z₀ hj Z z').trans ?_
  rw [one_mul]
  exact add_le_add (hFun_sub_le_ww hG.vok D z₀ (Z j)) (hFun_sub_le_ww hG.vok D z₀ z')

omit [Fintype ι] [DecidableEq ι] in
theorem Fs_depOn {G : Data d ι} (x : Torus d) {Z Z' : ι → Torus d} (h : ∀ a ∈ G.S, Z a = Z' a) :
    Fs G x Z = Fs G x Z' := by
  unfold Fs
  rw [Finset.sum_congr rfl fun a ha => by rw [h a ha]]

end

end UniformLSI.Lib.SmallStrength
