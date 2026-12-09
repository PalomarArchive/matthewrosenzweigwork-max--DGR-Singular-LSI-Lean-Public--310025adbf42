module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Defs
public import UniformLSI.Lib.SmallStrength.Update

/-!
# Gibbs weights on a general finite index set with an active set

`Data` bundles the pair energy `v`, the one-body potential `φ`, the densities `q` and the
active set `S`.  The weight is `exp[-(Σ_{a<b ∈ S} v + Σ_{a∈S} φ)] ∏_{a∈S} q_a`; the
normalized law is `Qm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the reference product measure on `ι → 𝕋^d` -/
abbrev μι (d : ℕ) (ι : Type*) [Fintype ι] : Measure (ι → Torus d) :=
  Measure.pi fun _ : ι => torusHaar d

structure Data (d : ℕ) (ι : Type*) where
  v : Torus d → ℝ
  φ : Torus d → ℝ
  q : ι → Torus d → ℝ
  S : Finset ι

structure Data.Ok (G : Data d ι) (M : ℝ) : Prop where
  vm : Measurable G.v
  v0 : ∀ x, 0 ≤ G.v x
  ve : ∀ x, G.v (-x) = G.v x
  vi : Integrable G.v (torusHaar d)
  φm : Measurable G.φ
  φ0 : ∀ x, 0 ≤ G.φ x
  φi : Integrable G.φ (torusHaar d)
  qm : ∀ a, Measurable (G.q a)
  q0 : ∀ a x, 0 ≤ G.q a x
  qM : ∀ a x, G.q a x ≤ M
  q1 : ∀ a, ∫ x, G.q a x ∂torusHaar d = 1

/-- symmetrized pair energy over the active set -/
def peS (v : Torus d → ℝ) (S : Finset ι) (Z : ι → Torus d) : ℝ :=
  (1 / 2) * ∑ a ∈ S, ∑ b ∈ S.erase a, v (Z a - Z b)

def wt (G : Data d ι) (Z : ι → Torus d) : ℝ :=
  Real.exp (-(peS G.v G.S Z + ∑ a ∈ G.S, G.φ (Z a))) * ∏ a ∈ G.S, G.q a (Z a)

omit [Fintype ι] in
theorem measurable_peS {v : Torus d → ℝ} (hv : Measurable v) (S : Finset ι) :
    Measurable (peS v S : (ι → Torus d) → ℝ) := by
  unfold peS
  refine Measurable.const_mul (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_) _
  exact hv.comp ((measurable_pi_apply a).sub (measurable_pi_apply b))

omit [Fintype ι] in
theorem peS_nonneg {v : Torus d → ℝ} (hv : ∀ x, 0 ≤ v x) (S : Finset ι) (Z : ι → Torus d) :
    0 ≤ peS v S Z :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hv _)

omit [Fintype ι] in
theorem peS_erase {v : Torus d → ℝ} (hve : ∀ x, v (-x) = v x) {S : Finset ι} {i : ι}
    (hi : i ∈ S) (Z : ι → Torus d) :
    peS v S Z = ∑ b ∈ S.erase i, v (Z i - Z b) + peS v (S.erase i) Z := by
  unfold peS
  rw [← Finset.add_sum_erase S _ hi]
  have h1 : ∀ a ∈ S.erase i, ∑ b ∈ S.erase a, v (Z a - Z b) =
      v (Z a - Z i) + ∑ b ∈ (S.erase i).erase a, v (Z a - Z b) := by
    intro a ha
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    have hi' : i ∈ S.erase a := Finset.mem_erase.mpr ⟨hai.symm, hi⟩
    rw [← Finset.add_sum_erase _ _ hi', Finset.erase_right_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ a ∈ S.erase i, v (Z a - Z i) = ∑ b ∈ S.erase i, v (Z i - Z b) :=
    Finset.sum_congr rfl fun a _ => by rw [← hve, neg_sub]
  rw [h2]
  ring

omit [Fintype ι] in
theorem peS_update_of_notMem {v : Torus d → ℝ} {T : Finset ι} {i : ι} (hi : i ∉ T)
    (Z : ι → Torus d) (u : Torus d) : peS v T (Function.update Z i u) = peS v T Z := by
  unfold peS
  congr 1
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hai : a ≠ i := fun h => hi (h ▸ ha)
  have hbi : b ≠ i := fun h => hi (h ▸ Finset.mem_of_mem_erase hb)
  simp [Function.update_of_ne hai, Function.update_of_ne hbi]

omit [Fintype ι] in
theorem measurable_wt {G : Data d ι} {M : ℝ} (hG : G.Ok M) : Measurable (wt G) := by
  unfold wt
  refine Measurable.mul (Real.measurable_exp.comp (Measurable.neg ?_)) ?_
  · exact (measurable_peS hG.vm _).add
      (Finset.measurable_sum _ fun a _ => hG.φm.comp (measurable_pi_apply a))
  · exact Finset.measurable_prod _ fun a _ => (hG.qm a).comp (measurable_pi_apply a)

omit [Fintype ι] [DecidableEq ι] in
theorem prodq_nonneg {G : Data d ι} {M : ℝ} (hG : G.Ok M) (Z : ι → Torus d) :
    0 ≤ ∏ a ∈ G.S, G.q a (Z a) := Finset.prod_nonneg fun a _ => hG.q0 a _

omit [Fintype ι] in
theorem wt_nonneg {G : Data d ι} {M : ℝ} (hG : G.Ok M) (Z : ι → Torus d) : 0 ≤ wt G Z :=
  mul_nonneg (Real.exp_nonneg _) (prodq_nonneg hG Z)

omit [Fintype ι] in
theorem wt_le_prodq {G : Data d ι} {M : ℝ} (hG : G.Ok M) (Z : ι → Torus d) :
    wt G Z ≤ ∏ a ∈ G.S, G.q a (Z a) := by
  unfold wt
  refine mul_le_of_le_one_left (prodq_nonneg hG Z) ?_
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact add_nonneg (peS_nonneg hG.v0 _ _) (Finset.sum_nonneg fun a _ => hG.φ0 _)

omit [DecidableEq ι] in
theorem integrable_prodq {G : Data d ι} {M : ℝ} (hG : G.Ok M) :
    Integrable (fun Z : ι → Torus d => ∏ a ∈ G.S, G.q a (Z a)) (μι d ι) := by
  refine Integrable.of_bound (C := M ^ G.S.card) ?_ ?_
  · exact (Finset.measurable_prod _ fun a _ => (hG.qm a).comp (measurable_pi_apply a)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun Z => ?_
    rw [Real.norm_of_nonneg (prodq_nonneg hG Z), ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun a _ => hG.q0 a _) fun a _ => hG.qM a _

theorem integral_prodq {G : Data d ι} {M : ℝ} (hG : G.Ok M) :
    ∫ Z, ∏ a ∈ G.S, G.q a (Z a) ∂(μι d ι) = 1 := by
  have := integral_fintype_prod_eq_prod (μ := fun _ : ι => torusHaar d)
    (fun a : ι => if a ∈ G.S then G.q a else fun _ => (1 : ℝ))
  have h2 : ∀ Z : ι → Torus d, ∏ a, (if a ∈ G.S then G.q a else fun _ => (1 : ℝ)) (Z a) =
      ∏ a ∈ G.S, G.q a (Z a) := fun Z => by
    have : ∀ a, (if a ∈ G.S then G.q a else fun _ => (1 : ℝ)) (Z a) =
        if a ∈ G.S then G.q a (Z a) else 1 := fun a => by by_cases h : a ∈ G.S <;> simp [h]
    rw [Finset.prod_congr rfl fun a _ => this a, Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h2] at this
  rw [this]
  refine Finset.prod_eq_one fun a _ => ?_
  by_cases h : a ∈ G.S
  · simp [h, hG.q1 a]
  · simp [h]

theorem integrable_wt {G : Data d ι} {M : ℝ} (hG : G.Ok M) : Integrable (wt G) (μι d ι) := by
  refine (integrable_prodq hG).mono' (measurable_wt hG).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun Z => ?_
  rw [Real.norm_of_nonneg (wt_nonneg hG Z)]
  exact wt_le_prodq hG Z

/-- the normalizer -/
def ZN (G : Data d ι) : ℝ := ∫ Z, wt G Z ∂(μι d ι)

theorem ZN_pos {G : Data d ι} {M : ℝ} (hG : G.Ok M) : 0 < ZN G := by
  unfold ZN
  have h1 : 0 < ∫ Z, ∏ a ∈ G.S, G.q a (Z a) ∂(μι d ι) := by rw [integral_prodq hG]; exact one_pos
  rw [integral_pos_iff_support_of_nonneg (prodq_nonneg hG) (integrable_prodq hG)] at h1
  rw [integral_pos_iff_support_of_nonneg (wt_nonneg hG) (integrable_wt hG)]
  have : Function.support (wt G) = Function.support fun Z : ι → Torus d => ∏ a ∈ G.S, G.q a (Z a) := by
    ext Z
    simp [wt, Function.mem_support, (Real.exp_pos _).ne']
  rw [this]
  exact h1

theorem ZN_le_one {G : Data d ι} {M : ℝ} (hG : G.Ok M) : ZN G ≤ 1 := by
  unfold ZN
  exact (integral_mono (integrable_wt hG) (integrable_prodq hG) (wt_le_prodq hG)).trans_eq
    (integral_prodq hG)

/-- the normalized Gibbs law (same shape as `pinnedLaw`) -/
def Qm (G : Data d ι) : Measure (ι → Torus d) :=
  ((μι d ι).withDensity (fun Z => ENNReal.ofReal (wt G Z)) Set.univ)⁻¹ •
    (μι d ι).withDensity (fun Z => ENNReal.ofReal (wt G Z))

theorem withDensity_wt_univ {G : Data d ι} {M : ℝ} (hG : G.Ok M) :
    (μι d ι).withDensity (fun Z => ENNReal.ofReal (wt G Z)) Set.univ = ENNReal.ofReal (ZN G) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_wt hG)
    (Filter.Eventually.of_forall (wt_nonneg hG))).symm

theorem Qm_isProb {G : Data d ι} {M : ℝ} (hG : G.Ok M) : IsProbabilityMeasure (Qm G) := by
  refine ⟨?_⟩
  simp only [Qm, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_wt_univ hG]
  exact ENNReal.inv_mul_cancel (by simpa using ZN_pos hG) ENNReal.ofReal_ne_top

theorem integral_Qm {G : Data d ι} {M : ℝ} (hG : G.Ok M) (H : (ι → Torus d) → ℝ) :
    ∫ Z, H Z ∂(Qm G) = (ZN G)⁻¹ * ∫ Z, wt G Z * H Z ∂(μι d ι) := by
  unfold Qm
  rw [integral_smul_measure, withDensity_wt_univ hG, integral_withDensity_eq_integral_toReal_smul
    (measurable_wt hG).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (ZN_pos hG).le, smul_eq_mul,
    ENNReal.toReal_ofReal (wt_nonneg hG _)]

theorem Qm_eq_pinnedLaw_form {G : Data d ι} :
    Qm G = ((μι d ι).withDensity (fun Z => ENNReal.ofReal (wt G Z)) Set.univ)⁻¹ •
      (μι d ι).withDensity (fun Z => ENNReal.ofReal (wt G Z)) := rfl

end

end UniformLSI.Lib.SmallStrength
