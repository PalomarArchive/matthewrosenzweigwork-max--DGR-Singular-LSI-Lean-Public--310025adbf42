module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.CondData
public import UniformLSI.Lib.SmallStrength.Gibbs
public import UniformLSI.Lib.Reveal.Defs

/-!
# The conditional kernel of a Gibbs measure given a set `A` of particles

`condKer G A` is the kernel `xA ↦ Qm (GB G A xA)`; we show that `split (Qm G) A` is the composition
product of its first marginal with `condKer G A`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI UniformLSI.Lib.Reveal

noncomputable section

variable {d k : ℕ}

theorem GA_ok {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k)) : (GA G A).Ok M :=
  ⟨hG.vm, hG.v0, hG.ve, hG.vi, hG.φm, hG.φ0, hG.φi, fun a => hG.qm a.1, fun a => hG.q0 a.1,
    fun a => hG.qM a.1, fun a => hG.q1 a.1⟩

theorem GB_ok {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k))
    (xA : {i // i ∈ A} → Torus d) : (GB G A xA).Ok M where
  vm := hG.vm
  v0 := hG.v0
  ve := hG.ve
  vi := hG.vi
  φm := by
    show Measurable fun u => G.φ u + ∑ a, G.v (u - xA a)
    exact hG.φm.add (Finset.measurable_sum _ fun a _ => hG.vm.comp (measurable_id.sub measurable_const))
  φ0 := fun u => by
    show 0 ≤ G.φ u + ∑ a, G.v (u - xA a)
    exact add_nonneg (hG.φ0 u) (Finset.sum_nonneg fun a _ => hG.v0 _)
  φi := by
    show Integrable (fun u => G.φ u + ∑ a, G.v (u - xA a)) (torusHaar d)
    exact hG.φi.add (integrable_finsetSum _ fun a _ => hG.vi.comp_sub_right (xA a))
  qm := fun b => hG.qm b.1
  q0 := fun b => hG.q0 b.1
  qM := fun b => hG.qM b.1
  q1 := fun b => hG.q1 b.1

theorem integral_GB_φ {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k))
    (xA : {i // i ∈ A} → Torus d) :
    ∫ u, (GB G A xA).φ u ∂torusHaar d =
      (∫ u, G.φ u ∂torusHaar d) + (Fintype.card {i // i ∈ A} : ℝ) * a₁ G.v := by
  show ∫ u, (G.φ u + ∑ a, G.v (u - xA a)) ∂torusHaar d = _
  rw [integral_add hG.φi (integrable_finsetSum _ fun a _ => hG.vi.comp_sub_right (xA a)),
    integral_finsetSum _ fun a _ => hG.vi.comp_sub_right (xA a)]
  congr 1
  rw [Finset.sum_congr rfl fun a _ => integral_sub_right_eq_self G.v (xA a)]
  simp [a₁]

theorem Bud_GB {G : Data d (Fin k)} {M b : ℝ} (hG : G.Ok M) (A : Finset (Fin k))
    (xA : {i // i ∈ A} → Torus d) (hb : (∫ u, G.φ u ∂torusHaar d) + k * a₁ G.v ≤ b) :
    Bud (GB G A xA) b := by
  unfold Bud
  rw [integral_GB_φ hG A xA]
  have hc : (Fintype.card {i // i ∈ A} : ℝ) + ((Finset.univ : Finset {i // i ∉ A}).card : ℝ) = k := by
    have h1 : Fintype.card {i // i ∉ A} = k - Fintype.card {i // i ∈ A} := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h2 : Fintype.card {i // i ∈ A} ≤ k := by
      simpa using Fintype.card_subtype_le (fun i : Fin k => i ∈ A)
    have h3 : (Finset.univ : Finset {i // i ∉ A}).card = Fintype.card {i // i ∉ A} := Finset.card_univ
    rw [h3, h1]
    exact_mod_cast (by omega : Fintype.card {i // i ∈ A} + (k - Fintype.card {i // i ∈ A}) = k)
  show (∫ u, G.φ u ∂torusHaar d) + (Fintype.card {i // i ∈ A} : ℝ) * a₁ G.v +
    ((Finset.univ : Finset {i // i ∉ A}).card : ℝ) * a₁ G.v ≤ b
  rw [← hc] at hb
  linarith

theorem measurable_wtGB {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k)) :
    Measurable (fun p : ({i // i ∈ A} → Torus d) × ({i // i ∉ A} → Torus d) =>
      wt (GB G A p.1) p.2) := by
  show Measurable fun p : ({i // i ∈ A} → Torus d) × ({i // i ∉ A} → Torus d) =>
    Real.exp (-(peS G.v Finset.univ p.2 + ∑ b ∈ (Finset.univ : Finset {i // i ∉ A}),
      (G.φ (p.2 b) + ∑ a : {i // i ∈ A}, G.v (p.2 b - p.1 a)))) *
      ∏ b ∈ (Finset.univ : Finset {i // i ∉ A}), G.q b.1 (p.2 b)
  refine Measurable.mul (Real.measurable_exp.comp (Measurable.neg ?_)) ?_
  · refine ((measurable_peS hG.vm _).comp measurable_snd).add
      (Finset.measurable_sum _ fun b _ => ?_)
    exact (hG.φm.comp ((measurable_pi_apply b).comp measurable_snd)).add
      (Finset.measurable_sum _ fun a _ => hG.vm.comp
        (((measurable_pi_apply b).comp measurable_snd).sub ((measurable_pi_apply a).comp measurable_fst)))
  · exact Finset.measurable_prod _ fun b _ => (hG.qm b.1).comp ((measurable_pi_apply b).comp measurable_snd)

theorem measurable_ZNGB {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k)) :
    Measurable fun xA : {i // i ∈ A} → Torus d => ZN (GB G A xA) :=
  (measurable_wtGB hG A).stronglyMeasurable.integral_prod_right'.measurable

/-- density of the conditional kernel -/
def condDens (G : Data d (Fin k)) (A : Finset (Fin k)) (xA : {i // i ∈ A} → Torus d)
    (y : {i // i ∉ A} → Torus d) : ℝ≥0∞ :=
  ENNReal.ofReal (ZN (GB G A xA))⁻¹ * ENNReal.ofReal (wt (GB G A xA) y)

theorem measurable_condDens {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k)) :
    Measurable (Function.uncurry (condDens G A)) := by
  unfold condDens
  exact (((measurable_ZNGB hG A).inv.comp measurable_fst).ennreal_ofReal).mul
    ((measurable_wtGB hG A).ennreal_ofReal)

/-- the conditional kernel -/
def condKer (G : Data d (Fin k)) (A : Finset (Fin k)) :
    Kernel ({i // i ∈ A} → Torus d) ({i // i ∉ A} → Torus d) :=
  Kernel.withDensity (Kernel.const _ (μι d {i // i ∉ A})) (condDens G A)

theorem condKer_apply {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k))
    (xA : {i // i ∈ A} → Torus d) {t : Set ({i // i ∉ A} → Torus d)} (_ht : MeasurableSet t) :
    condKer G A xA t = ENNReal.ofReal (ZN (GB G A xA))⁻¹ *
      ∫⁻ y in t, ENNReal.ofReal (wt (GB G A xA) y) ∂(μι d {i // i ∉ A}) := by
  unfold condKer
  rw [Kernel.withDensity_apply' _ (measurable_condDens hG A), Kernel.const_apply]
  unfold condDens
  exact lintegral_const_mul _ (measurable_wt (GB_ok hG A xA)).ennreal_ofReal

theorem condKer_eq_Qm {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k))
    (xA : {i // i ∈ A} → Torus d) : condKer G A xA = Qm (GB G A xA) := by
  have hB := GB_ok hG A xA
  ext t ht
  rw [condKer_apply hG A xA ht]
  unfold Qm
  rw [Measure.smul_apply, smul_eq_mul, withDensity_wt_univ hB, withDensity_apply _ ht,
    ENNReal.ofReal_inv_of_pos (ZN_pos hB)]

theorem condKer_isMarkov {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k)) :
    IsMarkovKernel (condKer G A) :=
  ⟨fun xA => by
    rw [condKer_eq_Qm hG A xA]
    exact Qm_isProb (GB_ok hG A xA)⟩

end

end UniformLSI.Lib.SmallStrength
