module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.CondCov

/-!
# The covariance bound for the Gibbs law (core form)

`|Q(F_x F_z) - Q(F_x) Q(F_z)| ≤ 2 n CB(h*h)(x - z)` where `n = |S|`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the contraction factor -/
def theta (G : Data d ι) (M D : ℝ) : ℝ := (1 - 1 / (G.S.card : ℝ)) * (1 + C0 M D * aH G.v)

theorem Q_F_E_bound {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (z₀ x : Torus d)
    {H : (ι → Torus d) → ℝ} (hHm : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (hosc : Osc G (ww G.v D z₀) t H) {i : ι} (hi : i ∈ G.S) :
    |∫ Z, Fs G x Z * (H Z - Esite G i H Z) ∂(Qm G)| ≤ t * CB M (aH G.v) (convH G.v (x - z₀)) := by
  have hG := hC.good
  have := Qm_isProb hG.toOk
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set K : (ι → Torus d) → ℝ := fun Z => Fs G x Z * (H Z - Esite G i H Z) with hK
  have hKm : Measurable K :=
    (measurable_Fs hG.toOk x).mul (hHm.sub (measurable_Esite hG.toOk i hHm))
  have hKb : ∀ Z, |K Z| ≤ 2 * B := fun Z => by
    rw [hK]; simp only
    rw [abs_mul, abs_of_nonneg (Fs_nonneg G x Z)]
    calc Fs G x Z * |H Z - Esite G i H Z| ≤ 1 * (B + B) :=
          mul_le_mul (Fs_le_one hG.toOk x Z) ((abs_sub _ _).trans
            (add_le_add (hB Z) (abs_Esite_le hG hi hHm hB Z))) (abs_nonneg _) zero_le_one
      _ = 2 * B := by ring
  have h1 : ∫ Z, K Z ∂(Qm G) = ∫ Z, Esite G i K Z ∂(Qm G) := (integral_Esite hG hi hKm hKb).symm
  have h2 : ∀ Z, |Esite G i K Z| ≤ t * CB M (aH G.v) (convH G.v (x - z₀)) := fun Z => by
    have := cond_cov hC z₀ x hHm hB ht hosc hi Z
    have e : Esite G i K Z = ∫ u, Fs G x (Function.update Z i u) *
        (H (Function.update Z i u) - Esite G i H Z) * pd G i Z u ∂torusHaar d := by
      change (∫ u, K (Function.update Z i u) * pd G i Z u ∂torusHaar d) = _
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      show Fs G x (Function.update Z i u) *
        (H (Function.update Z i u) - Esite G i H (Function.update Z i u)) * pd G i Z u = _
      rw [Esite_update_self]
    rw [e]; exact this
  show |∫ Z, K Z ∂(Qm G)| ≤ _
  rw [h1]
  have := norm_integral_le_of_norm_le_const (μ := Qm G) (f := Esite G i K)
    (C := t * CB M (aH G.v) (convH G.v (x - z₀))) (Filter.Eventually.of_forall fun Z => by
      rw [Real.norm_eq_abs]; exact h2 Z)
  simpa [Real.norm_eq_abs] using this

theorem Q_F_T_bound {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (z₀ x : Torus d)
    (hS : G.S.Nonempty) {H : (ι → Torus d) → ℝ} (hHm : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (hosc : Osc G (ww G.v D z₀) t H) :
    |∫ Z, Fs G x Z * (H Z - Tsite G H Z) ∂(Qm G)| ≤ t * CB M (aH G.v) (convH G.v (x - z₀)) := by
  have hG := hC.good
  have := Qm_isProb hG.toOk
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpos : (0 : ℝ) < G.S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hint : ∀ i ∈ G.S, Integrable (fun Z => Fs G x Z * (H Z - Esite G i H Z)) (Qm G) := fun i hi =>
    integrable_of_bdd ((measurable_Fs hG.toOk x).mul (hHm.sub (measurable_Esite hG.toOk i hHm)))
      (B + B) fun Z => by
      rw [abs_mul, abs_of_nonneg (Fs_nonneg G x Z)]
      calc Fs G x Z * |H Z - Esite G i H Z| ≤ 1 * (B + B) :=
            mul_le_mul (Fs_le_one hG.toOk x Z) ((abs_sub _ _).trans
              (add_le_add (hB Z) (abs_Esite_le hG hi hHm hB Z))) (abs_nonneg _) zero_le_one
        _ = B + B := one_mul _
  have e : ∀ Z, Fs G x Z * (H Z - Tsite G H Z) =
      (1 / (G.S.card : ℝ)) * ∑ i ∈ G.S, Fs G x Z * (H Z - Esite G i H Z) := fun Z => by
    unfold Tsite
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ hint, abs_mul, abs_of_pos (by positivity)]
  have : |∑ i ∈ G.S, ∫ Z, Fs G x Z * (H Z - Esite G i H Z) ∂(Qm G)| ≤
      G.S.card * (t * CB M (aH G.v) (convH G.v (x - z₀))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_card_nsmul G.S
        (fun i => |∫ Z, Fs G x Z * (H Z - Esite G i H Z) ∂(Qm G)|)
        (t * CB M (aH G.v) (convH G.v (x - z₀)))
        fun i hi => Q_F_E_bound hC z₀ x hHm hB ht hosc hi)
  calc 1 / (G.S.card : ℝ) * |∑ i ∈ G.S, ∫ Z, Fs G x Z * (H Z - Esite G i H Z) ∂(Qm G)|
      ≤ 1 / (G.S.card : ℝ) * (G.S.card * (t * CB M (aH G.v) (convH G.v (x - z₀)))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by field_simp

omit [Fintype ι] in
/-- sup-oscillation from site-wise oscillation -/
theorem abs_sub_le_of_osc {G : Data d ι} {W : Torus d → ℝ} {t : ℝ} {H : (ι → Torus d) → ℝ}
    (hDep : DepOn G H) (hosc : Osc G W t H) (Z Z' : ι → Torus d) :
    |H Z - H Z'| ≤ t * ∑ a ∈ G.S, (W (Z a) + W (Z' a)) := by
  have key : ∀ T : Finset ι, T ⊆ G.S →
      |H Z - H (fun a => if a ∈ T then Z' a else Z a)| ≤ t * ∑ a ∈ T, (W (Z a) + W (Z' a)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T haT ih =>
      intro hsub
      have haS : a ∈ G.S := hsub (Finset.mem_insert_self a T)
      have hTS : T ⊆ G.S := (Finset.subset_insert a T).trans hsub
      have e : (fun c => if c ∈ insert a T then Z' c else Z c) =
          Function.update (fun c => if c ∈ T then Z' c else Z c) a (Z' a) := by
        funext c
        by_cases hca : c = a
        · subst hca; simp
        · simp [hca]
      have h2 := hosc (fun c => if c ∈ T then Z' c else Z c) a haS (Z' a)
      simp only [haT, ite_false] at h2
      rw [e, Finset.sum_insert haT]
      have := ih hTS
      calc |H Z - H (Function.update (fun c => if c ∈ T then Z' c else Z c) a (Z' a))|
          ≤ |H Z - H (fun c => if c ∈ T then Z' c else Z c)| +
            |H (fun c => if c ∈ T then Z' c else Z c) -
              H (Function.update (fun c => if c ∈ T then Z' c else Z c) a (Z' a))| :=
            abs_sub_le _ _ _
        _ ≤ t * ∑ a ∈ T, (W (Z a) + W (Z' a)) + t * (W (Z a) + W (Z' a)) :=
            add_le_add this (by rw [abs_sub_comm]; exact h2)
        _ = _ := by ring
  have h := key G.S le_rfl
  have e : H (fun a => if a ∈ G.S then Z' a else Z a) = H Z' :=
    hDep _ _ fun a ha => by simp [ha]
  rwa [e] at h

end

end UniformLSI.Lib.SmallStrength
