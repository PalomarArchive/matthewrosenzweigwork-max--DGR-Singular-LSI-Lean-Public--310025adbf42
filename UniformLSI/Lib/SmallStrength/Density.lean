module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Contract

/-!
# Comparison of one-site conditional densities
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Usite` with the contribution of site `j` removed -/
def Utl (G : Data d ι) (i j : ι) (Z : ι → Torus d) (u : Torus d) : ℝ :=
  G.q i u * Real.exp (-(G.φ u + ∑ c ∈ (G.S.erase i).erase j, G.v (u - Z c)))

omit [Fintype ι] in
theorem Usite_eq_Utl (G : Data d ι) {i j : ι} (hij : i ≠ j) (hj : j ∈ G.S) (Z : ι → Torus d)
    (u : Torus d) : Usite G i Z u = Utl G i j Z u * Real.exp (-G.v (u - Z j)) := by
  have hj' : j ∈ G.S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  unfold Usite psi Utl
  rw [← Finset.add_sum_erase _ _ hj']
  have : Real.exp (-(G.φ u + (G.v (u - Z j) + ∑ c ∈ (G.S.erase i).erase j, G.v (u - Z c)))) =
      Real.exp (-(G.φ u + ∑ c ∈ (G.S.erase i).erase j, G.v (u - Z c))) *
        Real.exp (-G.v (u - Z j)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

omit [Fintype ι] in
theorem Utl_update (G : Data d ι) (i j : ι) (Z : ι → Torus d) (z' u : Torus d) :
    Utl G i j (Function.update Z j z') u = Utl G i j Z u := by
  unfold Utl
  have : ∑ c ∈ (G.S.erase i).erase j, G.v (u - Function.update Z j z' c) =
      ∑ c ∈ (G.S.erase i).erase j, G.v (u - Z c) :=
    Finset.sum_congr rfl fun c hc => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  rw [this]

omit [Fintype ι] in
theorem Utl_nonneg {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) (Z : ι → Torus d) (u : Torus d) :
    0 ≤ Utl G i j Z u := mul_nonneg (hG.q0 i u) (Real.exp_nonneg _)

omit [Fintype ι] in
theorem Utl_le {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) (Z : ι → Torus d) (u : Torus d) :
    Utl G i j Z u ≤ M := by
  unfold Utl
  refine le_trans (mul_le_of_le_one_right (hG.q0 i u) ?_) (hG.qM i u)
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact add_nonneg (hG.φ0 u) (Finset.sum_nonneg fun c _ => hG.v0 _)

omit [Fintype ι] in
theorem Usite_diff {G : Data d ι} {M : ℝ} (hG : G.Ok M) {i j : ι} (hij : i ≠ j) (hj : j ∈ G.S)
    (Z : ι → Torus d) (z' u : Torus d) :
    |Usite G i Z u - Usite G i (Function.update Z j z') u| ≤
      M * (hFun G.v (u - Z j) + hFun G.v (u - z')) := by
  rw [Usite_eq_Utl G hij hj, Usite_eq_Utl G hij hj, Function.update_self, Utl_update, ← mul_sub,
    abs_mul, abs_of_nonneg (Utl_nonneg hG i j Z u)]
  have h1 := hG.v0 (u - Z j)
  have h2 := hG.v0 (u - z')
  have e1 : Real.exp (-G.v (u - Z j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e2 : Real.exp (-G.v (u - z')) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have p1 := Real.exp_pos (-G.v (u - Z j))
  have p2 := Real.exp_pos (-G.v (u - z'))
  have : |Real.exp (-G.v (u - Z j)) - Real.exp (-G.v (u - z'))| ≤
      hFun G.v (u - Z j) + hFun G.v (u - z') := by
    unfold hFun; exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc Utl G i j Z u * |Real.exp (-G.v (u - Z j)) - Real.exp (-G.v (u - z'))|
      ≤ M * |Real.exp (-G.v (u - Z j)) - Real.exp (-G.v (u - z'))| :=
        mul_le_mul_of_nonneg_right (Utl_le hG i j Z u) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left this ((Utl_nonneg hG i j Z u).trans (Utl_le hG i j Z u))

omit [Fintype ι] in
theorem abs_Nsite_diff {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i j : ι} (hij : i ≠ j)
    (hj : j ∈ G.S) (Z : ι → Torus d) (z' : Torus d) :
    |Nsite G i Z - Nsite G i (Function.update Z j z')| ≤ 2 * M * aH G.v := by
  have hv := hG.toOk.vok
  have hM0 : 0 ≤ M := (hG.q0 i 0).trans (hG.qM i 0)
  unfold Nsite
  rw [← integral_sub (integrable_Usite hG.toOk i Z) (integrable_Usite hG.toOk i _)]
  have hI : Integrable (fun u => M * (hFun G.v (u - Z j) + hFun G.v (u - z'))) (torusHaar d) :=
    ((integrable_hFun_sub hv _).add (integrable_hFun_sub hv _)).const_mul M
  calc |∫ u, (Usite G i Z u - Usite G i (Function.update Z j z') u) ∂torusHaar d|
      ≤ ∫ u, |Usite G i Z u - Usite G i (Function.update Z j z') u| ∂torusHaar d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u, M * (hFun G.v (u - Z j) + hFun G.v (u - z')) ∂torusHaar d :=
        integral_mono ((integrable_Usite hG.toOk i Z).sub (integrable_Usite hG.toOk i _)).abs hI
          fun u => Usite_diff hG.toOk hij hj Z z' u
    _ = 2 * M * aH G.v := by
        rw [integral_const_mul, integral_add (integrable_hFun_sub hv _) (integrable_hFun_sub hv _),
          integral_hFun_sub, integral_hFun_sub]; ring

omit [Fintype ι] in
theorem pd_diff {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i j : ι} (hij : i ≠ j)
    (hj : j ∈ G.S) (hi : i ∈ G.S) (Z : ι → Torus d) (z' u : Torus d) :
    |pd G i Z u - pd G i (Function.update Z j z') u| ≤
      2 * M * (hFun G.v (u - Z j) + hFun G.v (u - z')) +
        4 * M * aH G.v * pd G i (Function.update Z j z') u := by
  have hM0 : 0 ≤ M := (hG.q0 i 0).trans (hG.qM i 0)
  have hN := Nsite_ge hG hi Z
  have hN' := Nsite_ge hG hi (Function.update Z j z')
  have hNp := Nsite_pos hG hi Z
  have hNp' := Nsite_pos hG hi (Function.update Z j z')
  set N := Nsite G i Z
  set N' := Nsite G i (Function.update Z j z')
  set U := Usite G i Z u
  set U' := Usite G i (Function.update Z j z') u
  have hp' : pd G i (Function.update Z j z') u = U' / N' := rfl
  have hp : pd G i Z u = U / N := rfl
  have key : pd G i Z u - pd G i (Function.update Z j z') u =
      (U - U') / N + pd G i (Function.update Z j z') u * (N' - N) / N := by
    rw [hp, hp']; field_simp; ring
  have hd1 : |U - U'| ≤ M * (hFun G.v (u - Z j) + hFun G.v (u - z')) :=
    Usite_diff hG.toOk hij hj Z z' u
  have hd2 : |N - N'| ≤ 2 * M * aH G.v := abs_Nsite_diff hG hij hj Z z'
  have hpd0 := pd_nonneg hG hi (Function.update Z j z') u
  have ha0 : 0 ≤ aH G.v := aH_nonneg hG.toOk.vok
  rw [key]
  have t1 : |(U - U') / N| ≤ 2 * M * (hFun G.v (u - Z j) + hFun G.v (u - z')) := by
    rw [abs_div, abs_of_pos hNp, div_le_iff₀ hNp]
    have h0 : 0 ≤ hFun G.v (u - Z j) + hFun G.v (u - z') :=
      add_nonneg (hFun_nonneg hG.toOk.vok _) (hFun_nonneg hG.toOk.vok _)
    nlinarith [mul_nonneg (mul_nonneg hM0 h0) (sub_nonneg.mpr hN)]
  have t2 : |pd G i (Function.update Z j z') u * (N' - N) / N| ≤
      4 * M * aH G.v * pd G i (Function.update Z j z') u := by
    rw [abs_div, abs_of_pos hNp, div_le_iff₀ hNp, abs_mul, abs_of_nonneg hpd0, abs_sub_comm]
    have h3 : |N - N'| ≤ 2 * M * aH G.v := hd2
    have a1 : pd G i (Function.update Z j z') u * |N - N'| ≤
        pd G i (Function.update Z j z') u * (2 * M * aH G.v) :=
      mul_le_mul_of_nonneg_left h3 hpd0
    have hc : 0 ≤ M * aH G.v * pd G i (Function.update Z j z') u :=
      mul_nonneg (mul_nonneg hM0 ha0) hpd0
    have a2 := mul_nonneg hc (sub_nonneg.mpr hN)
    nlinarith [a1, a2]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

end

end UniformLSI.Lib.SmallStrength
