module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Cov2
public import UniformLSI.Lib.SmallStrength.PairDens

/-!
# The law of two sites of a Gibbs measure

For `i ≠ j` in the active set `S`, the weight factors as
`wt G Z = e^{-v(Z i - Z j)} pw_i(Z i) pw_j(Z j) F_{Z i}(Z) F_{Z j}(Z) wt G₂ Z`, where `G₂` has the two
sites removed from the active set.  Consequently the pair `(Z i, Z j)` has density
`ρ(u,u') = (Z₂/Z) e^{-v(u-u')} pw_i(u) pw_j(u') Q₂(F_u F_{u'})` with respect to `m ⊗ m`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `G` with the sites `i`, `j` removed from the active set -/
def G2 (G : Data d ι) (i j : ι) : Data d ι := { G with S := (G.S.erase i).erase j }

omit [Fintype ι] in
theorem Data.Ok.G2 {G : Data d ι} {M : ℝ} (h : G.Ok M) (i j : ι) : (G2 G i j).Ok M :=
  ⟨h.vm, h.v0, h.ve, h.vi, h.φm, h.φ0, h.φi, h.qm, h.q0, h.qM, h.q1⟩

omit [Fintype ι] in
theorem Data.Good.G2 {G : Data d ι} {M b : ℝ} (h : G.Good M b) (i j : ι) : (G2 G i j).Good M b where
  toOk := h.toOk.G2 i j
  bud := by
    have hb := h.bud
    unfold Bud at hb ⊢
    have hc : (((G.S.erase i).erase j).card : ℝ) ≤ G.S.card := by
      exact_mod_cast (Finset.card_erase_le.trans Finset.card_erase_le)
    have := mul_le_mul_of_nonneg_right hc (a₁_nonneg h.toOk)
    show (∫ x, G.φ x ∂torusHaar d) + (((G.S.erase i).erase j).card : ℝ) * a₁ G.v ≤ b
    linarith
  Mb := h.Mb

/-- one-site factor `q_i(u) e^{-φ(u)}` -/
def pw (G : Data d ι) (i : ι) (u : Torus d) : ℝ := G.q i u * Real.exp (-G.φ u)

omit [Fintype ι] [DecidableEq ι] in
theorem pw_nonneg {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (u : Torus d) : 0 ≤ pw G i u :=
  mul_nonneg (hG.q0 i u) (Real.exp_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
theorem pw_le {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (u : Torus d) : pw G i u ≤ M := by
  unfold pw
  have h1 : Real.exp (-G.φ u) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; exact hG.φ0 u
  calc G.q i u * Real.exp (-G.φ u) ≤ G.q i u * 1 :=
        mul_le_mul_of_nonneg_left h1 (hG.q0 i u)
    _ ≤ M := by rw [mul_one]; exact hG.qM i u

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_pw {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) : Measurable (pw G i) :=
  (hG.qm i).mul (Real.measurable_exp.comp hG.φm.neg)

omit [Fintype ι] in
theorem wt_depOn {G : Data d ι} {Z Z' : ι → Torus d} (h : ∀ a ∈ G.S, Z a = Z' a) :
    wt G Z = wt G Z' := by
  have h1 : peS G.v G.S Z = peS G.v G.S Z' := by
    unfold peS
    congr 1
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [h a ha, h b (Finset.mem_of_mem_erase hb)]
  have h2 : ∑ a ∈ G.S, G.φ (Z a) = ∑ a ∈ G.S, G.φ (Z' a) :=
    Finset.sum_congr rfl fun a ha => by rw [h a ha]
  have h3 : ∏ a ∈ G.S, G.q a (Z a) = ∏ a ∈ G.S, G.q a (Z' a) :=
    Finset.prod_congr rfl fun a ha => by rw [h a ha]
  unfold wt
  rw [h1, h2, h3]

omit [Fintype ι] in
theorem wt_two {G : Data d ι} (hve : ∀ x, G.v (-x) = G.v x) {i j : ι} (hi : i ∈ G.S)
    (hj : j ∈ G.S) (hij : i ≠ j) (Z : ι → Torus d) :
    wt G Z = Real.exp (-G.v (Z i - Z j)) * (pw G i (Z i) * pw G j (Z j)) *
      (Fs (G2 G i j) (Z i) Z * Fs (G2 G i j) (Z j) Z) * wt (G2 G i j) Z := by
  have hj1 : j ∈ G.S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have e1 := peS_erase hve hi Z
  have e2 := peS_erase hve hj1 Z
  have e3 : ∑ b ∈ G.S.erase i, G.v (Z i - Z b) =
      G.v (Z i - Z j) + ∑ b ∈ (G.S.erase i).erase j, G.v (Z i - Z b) :=
    (Finset.add_sum_erase (G.S.erase i) _ hj1).symm
  have e4 : ∑ a ∈ G.S, G.φ (Z a) =
      G.φ (Z i) + (G.φ (Z j) + ∑ a ∈ (G.S.erase i).erase j, G.φ (Z a)) := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase (G.S.erase i) _ hj1]
  have e5 : ∏ a ∈ G.S, G.q a (Z a) =
      G.q i (Z i) * (G.q j (Z j) * ∏ a ∈ (G.S.erase i).erase j, G.q a (Z a)) := by
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase (G.S.erase i) _ hj1]
  simp only [wt, Fs, pw, G2]
  rw [e1, e2, e3, e4, e5]
  have hexp : Real.exp (-((G.v (Z i - Z j) + ∑ b ∈ (G.S.erase i).erase j, G.v (Z i - Z b)) +
        ((∑ b ∈ (G.S.erase i).erase j, G.v (Z j - Z b) +
          peS G.v ((G.S.erase i).erase j) Z)) +
      (G.φ (Z i) + (G.φ (Z j) + ∑ a ∈ (G.S.erase i).erase j, G.φ (Z a))))) =
      Real.exp (-G.v (Z i - Z j)) * (Real.exp (-G.φ (Z i)) * Real.exp (-G.φ (Z j))) *
        (Real.exp (-∑ a ∈ (G.S.erase i).erase j, G.v (Z i - Z a)) *
          Real.exp (-∑ a ∈ (G.S.erase i).erase j, G.v (Z j - Z a))) *
        Real.exp (-(peS G.v ((G.S.erase i).erase j) Z +
          ∑ a ∈ (G.S.erase i).erase j, G.φ (Z a))) := by
    simp only [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- the double update -/
def upd2 (i j : ι) (Z : ι → Torus d) (p : Torus d × Torus d) : ι → Torus d :=
  Function.update (Function.update Z i p.1) j p.2

theorem measurePreserving_upd2 (i j : ι) :
    MeasurePreserving (fun q : (ι → Torus d) × (Torus d × Torus d) => upd2 i j q.1 q.2)
      ((μι d ι).prod ((torusHaar d).prod (torusHaar d))) (μι d ι) := by
  have h1 := (measurePreserving_prodAssoc (μι d ι) (torusHaar d) (torusHaar d)).symm
  have h2 := (measurePreserving_update (torusHaar d) (ι := ι) i).prod
    (MeasurePreserving.id (torusHaar d))
  have h3 := measurePreserving_update (torusHaar d) (ι := ι) j
  exact h3.comp (h2.comp h1)

theorem integral_eq_upd2 (i j : ι) (f : (ι → Torus d) → ℝ) (hf : Integrable f (μι d ι)) :
    ∫ Z, f Z ∂(μι d ι) =
      ∫ p, ∫ Z, f (upd2 i j Z p) ∂(μι d ι) ∂((torusHaar d).prod (torusHaar d)) := by
  have hmp := measurePreserving_upd2 (d := d) i j
  have hint : Integrable (fun q : (ι → Torus d) × (Torus d × Torus d) => f (upd2 i j q.1 q.2))
      ((μι d ι).prod ((torusHaar d).prod (torusHaar d))) := hmp.integrable_comp_of_integrable hf
  calc ∫ Z, f Z ∂(μι d ι)
      = ∫ Z, f Z ∂(Measure.map (fun q : (ι → Torus d) × (Torus d × Torus d) => upd2 i j q.1 q.2)
          ((μι d ι).prod ((torusHaar d).prod (torusHaar d)))) := by rw [hmp.map_eq]
    _ = ∫ q, f (upd2 i j q.1 q.2) ∂((μι d ι).prod ((torusHaar d).prod (torusHaar d))) :=
        integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
    _ = _ := integral_prod_symm _ hint

omit [Fintype ι] in
theorem upd2_fst {i j : ι} (hij : i ≠ j) (Z : ι → Torus d) (p : Torus d × Torus d) :
    upd2 i j Z p i = p.1 := by
  simp [upd2, Function.update_of_ne hij]

omit [Fintype ι] in
theorem upd2_snd (i j : ι) (Z : ι → Torus d) (p : Torus d × Torus d) : upd2 i j Z p j = p.2 := by
  simp [upd2]

omit [Fintype ι] in
theorem upd2_of_ne {i j a : ι} (hai : a ≠ i) (haj : a ≠ j) (Z : ι → Torus d)
    (p : Torus d × Torus d) : upd2 i j Z p a = Z a := by
  simp [upd2, Function.update_of_ne hai, Function.update_of_ne haj]

theorem measurable_upd2 (i j : ι) :
    Measurable (fun q : (ι → Torus d) × (Torus d × Torus d) => upd2 i j q.1 q.2) :=
  (measurePreserving_upd2 i j).measurable

/-- the `G₂`-expectation of `F_u` -/
def ee (G : Data d ι) (i j : ι) (u : Torus d) : ℝ :=
  ∫ Z, Fs (G2 G i j) u Z ∂(Qm (G2 G i j))

/-- the `G₂`-expectation of `F_u F_{u'}` -/
def ff (G : Data d ι) (i j : ι) (p : Torus d × Torus d) : ℝ :=
  ∫ Z, Fs (G2 G i j) p.1 Z * Fs (G2 G i j) p.2 Z ∂(Qm (G2 G i j))

/-- the pair density with respect to `m ⊗ m` -/
def rho (G : Data d ι) (i j : ι) (p : Torus d × Torus d) : ℝ :=
  ZN (G2 G i j) / ZN G * (Real.exp (-G.v (p.1 - p.2)) * (pw G i p.1 * pw G j p.2) * ff G i j p)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_Fs_uncurry {G : Data d ι} {M : ℝ} (hG : G.Ok M) :
    Measurable (fun q : Torus d × (ι → Torus d) => Fs G q.1 q.2) := by
  unfold Fs
  refine Real.measurable_exp.comp (Finset.measurable_sum _ fun a _ => ?_).neg
  exact hG.vm.comp (measurable_fst.sub ((measurable_pi_apply a).comp measurable_snd))

theorem measurable_ff {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i j : ι) :
    Measurable (ff G i j) := by
  have hG2 : (G2 G i j).Ok M := hG.G2 i j
  have := Qm_isProb hG2
  have h1 : Measurable (fun q : (Torus d × Torus d) × (ι → Torus d) =>
      Fs (G2 G i j) q.1.1 q.2 * Fs (G2 G i j) q.1.2 q.2) :=
    ((measurable_Fs_uncurry hG2).comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)).mul
      ((measurable_Fs_uncurry hG2).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

theorem ff_nonneg (G : Data d ι) (i j : ι) (p : Torus d × Torus d) : 0 ≤ ff G i j p :=
  integral_nonneg fun _ => mul_nonneg (Fs_nonneg _ _ _) (Fs_nonneg _ _ _)

theorem ff_le_one {G : Data d ι} {M b : ℝ} (hG : G.Good M b) (i j : ι) (p : Torus d × Torus d) :
    ff G i j p ≤ 1 := by
  have hG2 : (G2 G i j).Ok M := hG.toOk.G2 i j
  have := Qm_isProb hG2
  calc ff G i j p ≤ ∫ _ : ι → Torus d, (1 : ℝ) ∂(Qm (G2 G i j)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
          mul_nonneg (Fs_nonneg _ _ _) (Fs_nonneg _ _ _)) (integrable_const _)
          (Filter.Eventually.of_forall fun Z => ?_)
        calc Fs (G2 G i j) p.1 Z * Fs (G2 G i j) p.2 Z ≤ 1 * 1 :=
              mul_le_mul (Fs_le_one hG2 _ _) (Fs_le_one hG2 _ _) (Fs_nonneg _ _ _) zero_le_one
          _ = 1 := one_mul 1
    _ = 1 := by simp

end

end UniformLSI.Lib.SmallStrength
