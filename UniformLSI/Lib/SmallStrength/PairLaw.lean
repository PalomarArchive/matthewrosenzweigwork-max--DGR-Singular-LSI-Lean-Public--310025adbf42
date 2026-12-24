module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.PairGibbs

/-!
# The pair density formula and the marginal bound
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integral_pair {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i j : ι} (hi : i ∈ G.S)
    (hj : j ∈ G.S) (hij : i ≠ j) {Hp : Torus d × Torus d → ℝ} (hHm : Measurable Hp) {B : ℝ}
    (hHB : ∀ p, |Hp p| ≤ B) :
    ∫ Z, Hp (Z i, Z j) ∂(Qm G) =
      ∫ p, Hp p * rho G i j p ∂((torusHaar d).prod (torusHaar d)) := by
  have hok := hG.toOk
  have hG2 : (G2 G i j).Ok M := hok.G2 i j
  have := Qm_isProb hG2
  have hZ := (ZN_pos hok).ne'
  have hZ2 := (ZN_pos hG2).ne'
  rw [integral_Qm hok]
  have hint : Integrable (fun Z => wt G Z * Hp (Z i, Z j)) (μι d ι) := by
    refine (integrable_wt hok).mul_bdd
      (hHm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).aestronglyMeasurable
      (c := B) (Filter.Eventually.of_forall fun Z => ?_)
    simpa [Real.norm_eq_abs] using hHB _
  rw [integral_eq_upd2 i j _ hint]
  have key : ∀ p : Torus d × Torus d,
      ∫ Z, wt G (upd2 i j Z p) * Hp (upd2 i j Z p i, upd2 i j Z p j) ∂(μι d ι) =
        ZN (G2 G i j) * (Hp p * (Real.exp (-G.v (p.1 - p.2)) * (pw G i p.1 * pw G j p.2) *
          ff G i j p)) := by
    intro p
    have hdep : ∀ Z : ι → Torus d, ∀ a ∈ (G2 G i j).S, upd2 i j Z p a = Z a := fun Z a ha =>
      upd2_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha) Z p
    have hiN : ∀ Z : ι → Torus d,
        wt G (upd2 i j Z p) * Hp (upd2 i j Z p i, upd2 i j Z p j) =
          (Hp p * (Real.exp (-G.v (p.1 - p.2)) * (pw G i p.1 * pw G j p.2))) *
            (wt (G2 G i j) Z * (Fs (G2 G i j) p.1 Z * Fs (G2 G i j) p.2 Z)) := by
      intro Z
      rw [wt_two hok.ve hi hj hij, upd2_fst hij, upd2_snd,
        Fs_depOn (G := G2 G i j) p.1 (hdep Z), Fs_depOn (G := G2 G i j) p.2 (hdep Z),
        wt_depOn (hdep Z)]
      ring
    simp only [hiN]
    rw [integral_const_mul]
    have h2 := integral_Qm hG2 (fun Z => Fs (G2 G i j) p.1 Z * Fs (G2 G i j) p.2 Z)
    have h3 : ∫ Z, wt (G2 G i j) Z * (Fs (G2 G i j) p.1 Z * Fs (G2 G i j) p.2 Z) ∂(μι d ι) =
        ZN (G2 G i j) * ff G i j p := by
      unfold ff
      rw [h2, ← mul_assoc, mul_inv_cancel₀ hZ2, one_mul]
    rw [h3]; ring
  simp only [key]
  have hpt : ∀ p : Torus d × Torus d, ZN (G2 G i j) * (Hp p * (Real.exp (-G.v (p.1 - p.2)) *
      (pw G i p.1 * pw G j p.2) * ff G i j p)) = ZN G * (Hp p * rho G i j p) := by
    intro p
    simp only [rho]
    field_simp
  simp only [hpt]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hZ, one_mul]

/-- the one-site marginal of `Qm G` has density at most `2M` with respect to `m` -/
theorem integral_site_le {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {c : ι} (hc : c ∈ G.S)
    {g : Torus d → ℝ} (hgm : Measurable g) (hg0 : ∀ u, 0 ≤ g u) {B : ℝ} (hgB : ∀ u, g u ≤ B) :
    ∫ Z, g (Z c) ∂(Qm G) ≤ 2 * M * ∫ u, g u ∂torusHaar d := by
  have hok := hG.toOk
  have hHm : Measurable fun Z : ι → Torus d => g (Z c) := hgm.comp (measurable_pi_apply c)
  have hgi : Integrable g (torusHaar d) :=
    integrable_of_bdd hgm B fun u => by rw [abs_of_nonneg (hg0 u)]; exact hgB u
  have hinv := integral_Esite hG hc hHm (B := B) fun Z => by
    rw [abs_of_nonneg (hg0 _)]; exact hgB _
  rw [← hinv]
  have hE : ∀ Z, Esite G c (fun Z => g (Z c)) Z = ∫ u, g u * pd G c Z u ∂torusHaar d := fun Z => by
    unfold Esite; simp
  have hM0 : 0 ≤ M := (hG.q0 c 0).trans (hG.qM c 0)
  have hpi : ∀ Z, Integrable (fun u => g u * pd G c Z u) (torusHaar d) := fun Z =>
    integrable_of_bdd (hgm.mul (measurable_pd hok c Z)) (B * (2 * M)) fun u => by
      rw [abs_mul, abs_of_nonneg (hg0 u), abs_of_nonneg (pd_nonneg hG hc Z u)]
      exact mul_le_mul (hgB u) (pd_le hG hc Z u) (pd_nonneg hG hc Z u) ((hg0 u).trans (hgB u))
  have hbd : ∀ Z, Esite G c (fun Z => g (Z c)) Z ≤ 2 * M * ∫ u, g u ∂torusHaar d := fun Z => by
    rw [hE Z, show 2 * M * ∫ u, g u ∂torusHaar d = ∫ u, 2 * M * g u ∂torusHaar d by
      rw [integral_const_mul]]
    refine integral_mono (hpi Z) (hgi.const_mul _) fun u => ?_
    calc g u * pd G c Z u ≤ g u * (2 * M) := mul_le_mul_of_nonneg_left (pd_le hG hc Z u) (hg0 u)
      _ = 2 * M * g u := by ring
  have := Qm_isProb hok
  calc ∫ Z, Esite G c (fun Z => g (Z c)) Z ∂(Qm G) ≤ ∫ _, 2 * M * ∫ u, g u ∂torusHaar d ∂(Qm G) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun Z => by
          rw [hE Z]; exact integral_nonneg fun u => mul_nonneg (hg0 u) (pd_nonneg hG hc Z u))
          (integrable_const _) (Filter.Eventually.of_forall hbd)
    _ = _ := by simp

end

end UniformLSI.Lib.SmallStrength
