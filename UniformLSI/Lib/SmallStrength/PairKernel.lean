module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.PairQ

/-!
# The normalized pair kernel `K̂` and its bounds
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- smallness hypotheses on the constants -/
structure Sm (M D b : ℝ) : Prop where
  hM0 : 0 ≤ M
  hb0 : 0 ≤ b
  hMb : M * b ≤ 1 / 4
  hC0 : 2 * C0 M D * b ≤ 1
  ht : 16 * M * D * b ≤ 1
  hu : (16 * M * (1 + 4 * M) * b + 8 * M) * b ≤ 1 / 2

/-- the normalized pair kernel -/
def Kh (G : Data d ι) (i j : ι) (p : Torus d × Torus d) : ℝ :=
  Real.exp (-G.v (p.1 - p.2)) * (ff G i j p / (ee G i j p.1 * ee G i j p.2))

def B1 (G : Data d ι) (i j : ι) (u : Torus d) : ℝ := pw G i u * ee G i j u

def B2 (G : Data d ι) (i j : ι) (u : Torus d) : ℝ := pw G j u * ee G i j u

theorem rho_eq {G : Data d ι} {i j : ι} (he : ∀ u, 0 < ee G i j u) (p : Torus d × Torus d) :
    rho G i j p = ZN (G2 G i j) / ZN G * (Kh G i j p * (B1 G i j p.1 * B2 G i j p.2)) := by
  have h1 := (he p.1).ne'
  have h2 := (he p.2).ne'
  unfold rho Kh B1 B2
  field_simp

theorem measurable_Kh {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) : Measurable (Kh G i j) := by
  unfold Kh
  refine (Real.measurable_exp.comp (hG.vm.comp (measurable_fst.sub measurable_snd)).neg).mul
    ((measurable_ff hG i j).div (((measurable_ee hG i j).comp measurable_fst).mul
      ((measurable_ee hG i j).comp measurable_snd)))

theorem measurable_B1 {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) : Measurable (B1 G i j) :=
  (measurable_pw hG i).mul (measurable_ee hG i j)

theorem measurable_B2 {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) : Measurable (B2 G i j) :=
  (measurable_pw hG j).mul (measurable_ee hG i j)

theorem measurable_rho {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) : Measurable (rho G i j) := by
  unfold rho
  refine measurable_const.mul (((Real.measurable_exp.comp (hG.vm.comp
    (measurable_fst.sub measurable_snd)).neg).mul (((measurable_pw hG i).comp measurable_fst).mul
      ((measurable_pw hG j).comp measurable_snd))).mul (measurable_ff hG i j))

theorem rho_nonneg {G : Data d ι} {M b : ℝ} (hG : G.Good M b) (i j : ι) (p : Torus d × Torus d) :
    0 ≤ rho G i j p := by
  unfold rho
  have := ZN_pos hG.toOk
  have := ZN_pos (hG.toOk.G2 i j)
  exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
    (mul_nonneg (pw_nonneg hG.toOk _ _) (pw_nonneg hG.toOk _ _))) (ff_nonneg _ _ _ _))

theorem rho_le {G : Data d ι} {M b : ℝ} (hG : G.Good M b) (i j : ι) (p : Torus d × Torus d) :
    rho G i j p ≤ ZN (G2 G i j) / ZN G * (M * M) := by
  unfold rho
  have hZ := ZN_pos hG.toOk
  have hZ2 := ZN_pos (hG.toOk.G2 i j)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : Real.exp (-G.v (p.1 - p.2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; exact hG.v0 _
  have h2 := pw_le hG.toOk i p.1
  have h3 := pw_le hG.toOk j p.2
  have h4 := ff_le_one hG i j p
  have h5 := ff_nonneg G i j p
  have h6 := pw_nonneg hG.toOk i p.1
  have h7 := pw_nonneg hG.toOk j p.2
  have h8 := Real.exp_nonneg (-G.v (p.1 - p.2))
  calc Real.exp (-G.v (p.1 - p.2)) * (pw G i p.1 * pw G j p.2) * ff G i j p
      ≤ 1 * (M * M) * 1 := by
        refine mul_le_mul (mul_le_mul h1 (mul_le_mul h2 h3 h7 (h6.trans h2)) (mul_nonneg h6 h7)
          zero_le_one) h4 h5 (by have hM := h6.trans h2; positivity)
    _ = M * M := by ring

theorem Kh_nonneg {G : Data d ι} (i j : ι) (p : Torus d × Torus d) :
    0 ≤ Kh G i j p := by
  unfold Kh
  exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (ff_nonneg _ _ _ _)
    (mul_nonneg (ee_nonneg _ _ _ _) (ee_nonneg _ _ _ _)))

theorem Kh_le_four {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : Sm M D b) {i j : ι}
    (p : Torus d × Torus d) : Kh G i j p ≤ 4 := by
  have he1 := ee_ge hC hS.hM0 hS.hMb (i := i) (j := j) p.1
  have he2 := ee_ge hC hS.hM0 hS.hMb (i := i) (j := j) p.2
  have hE : 1 / 4 ≤ ee G i j p.1 * ee G i j p.2 := by nlinarith
  have hf := ff_le_one hC.good i j p
  unfold Kh
  have h1 : Real.exp (-G.v (p.1 - p.2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; exact hC.good.v0 _
  have h2 : ff G i j p / (ee G i j p.1 * ee G i j p.2) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h3 := div_nonneg (ff_nonneg G i j p) (mul_nonneg (ee_nonneg G i j p.1) (ee_nonneg G i j p.2))
  calc Real.exp (-G.v (p.1 - p.2)) * (ff G i j p / (ee G i j p.1 * ee G i j p.2)) ≤ 1 * 4 :=
        mul_le_mul h1 h2 h3 zero_le_one
    _ = 4 := one_mul 4

theorem exp_neg_v_eq {v : Torus d → ℝ} (x : Torus d) : Real.exp (-v x) = 1 - hFun v x := by
  unfold hFun; ring

theorem Kh_lower {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : Sm M D b) {i j : ι}
    (p : Torus d × Torus d) :
    1 - (1 + 16 * M * D * b) * hs G.v D (p.1 - p.2) - 16 * M * (1 + 4 * M) * b * aH G.v ≤
      Kh G i j p := by
  have hv := hC.good.toOk.vok
  have hr := r_bound hC hS.hM0 hS.hMb hS.hC0 hS.hb0 (i := i) (j := j) p
  have hD0 : 0 ≤ D := by linarith [hC.hD]
  have hhs0 := hs_nonneg hv D (p.1 - p.2)
  have ha0 := aH_nonneg hv
  have hX0 : 0 ≤ 16 * M * D * b * hs G.v D (p.1 - p.2) + 16 * M * (1 + 4 * M) * b * aH G.v := by
    have := hS.hM0; have := hS.hb0
    positivity
  have hr' := (abs_le.mp hr).1
  have hh0 := hFun_nonneg hv (p.1 - p.2)
  have hh1 := hFun_le_one G.v (p.1 - p.2)
  have hhs := hFun_le_hs (v := G.v) D (p.1 - p.2)
  unfold Kh
  rw [exp_neg_v_eq]
  have := mul_le_mul_of_nonneg_left
    (show 1 - (16 * M * D * b * hs G.v D (p.1 - p.2) + 16 * M * (1 + 4 * M) * b * aH G.v) ≤
      ff G i j p / (ee G i j p.1 * ee G i j p.2) by linarith)
    (show 0 ≤ 1 - hFun G.v (p.1 - p.2) by linarith)
  nlinarith [mul_nonneg hh0 hX0]

theorem Kh_upper {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : Sm M D b) {i j : ι}
    (p : Torus d × Torus d) (hy : hs G.v D (p.1 - p.2) = hFun G.v (p.1 - p.2)) :
    Kh G i j p ≤ 1 + 16 * M * (1 + 4 * M) * b * aH G.v := by
  have hv := hC.good.toOk.vok
  have hr := r_bound hC hS.hM0 hS.hMb hS.hC0 hS.hb0 (i := i) (j := j) p
  rw [hy] at hr
  have hr' := (abs_le.mp hr).2
  have hh0 := hFun_nonneg hv (p.1 - p.2)
  have hh1 := hFun_le_one G.v (p.1 - p.2)
  have ha0 := aH_nonneg hv
  have hM0 := hS.hM0
  have hb0 := hS.hb0
  have hD0 : 0 ≤ D := by linarith [hC.hD]
  have ht0 : 0 ≤ 16 * M * D * b := by positivity
  have ht1 := hS.ht
  have hε0 : 0 ≤ 16 * M * (1 + 4 * M) * b * aH G.v := by positivity
  unfold Kh
  rw [exp_neg_v_eq]
  have := mul_le_mul_of_nonneg_left
    (show ff G i j p / (ee G i j p.1 * ee G i j p.2) ≤
      1 + (16 * M * D * b * hFun G.v (p.1 - p.2) + 16 * M * (1 + 4 * M) * b * aH G.v) by linarith)
    (show 0 ≤ 1 - hFun G.v (p.1 - p.2) by linarith)
  nlinarith [mul_nonneg hh0 (sub_nonneg.2 ht1), mul_nonneg ht0 (mul_nonneg hh0 hh0),
    mul_nonneg hh0 hε0]

end

end UniformLSI.Lib.SmallStrength
