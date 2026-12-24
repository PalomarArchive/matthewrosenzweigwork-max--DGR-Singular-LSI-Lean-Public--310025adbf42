module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.CondKernel

/-!
# `split (Qm G) A` is the composition product of its first marginal with `condKer G A`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI UniformLSI.Lib.Reveal

noncomputable section

variable {d k : ℕ}

theorem split_rect {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (hS : G.S = Finset.univ)
    (A : Finset (Fin k)) {s : Set ({i // i ∈ A} → Torus d)} {t : Set ({i // i ∉ A} → Torus d)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (Qm G).map (splitEquiv (X := fun _ : Fin k => Torus d) A) (s ×ˢ t) =
      (ENNReal.ofReal (ZN G))⁻¹ * ∫⁻ xA in s, ENNReal.ofReal (wt (GA G A) xA) *
        ∫⁻ y in t, ENNReal.ofReal (wt (GB G A xA) y) ∂(μι d {i // i ∉ A}) ∂(μι d {i // i ∈ A}) := by
  set e := splitEquiv (X := fun _ : Fin k => Torus d) A with he
  have hmp : MeasurePreserving e (μι d (Fin k))
      ((μι d {i // i ∈ A}).prod (μι d {i // i ∉ A})) :=
    by convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin k => torusHaar d) (fun i => i ∈ A)
  have hmeas : MeasurableSet (e ⁻¹' (s ×ˢ t)) := e.measurable (hs.prod ht)
  rw [Measure.map_apply e.measurable (hs.prod ht)]
  have hq : Qm G (e ⁻¹' (s ×ˢ t)) = (ENNReal.ofReal (ZN G))⁻¹ *
      ∫⁻ Z in e ⁻¹' (s ×ˢ t), ENNReal.ofReal (wt G Z) ∂(μι d (Fin k)) := by
    unfold Qm
    rw [Measure.smul_apply, smul_eq_mul, withDensity_wt_univ hG, withDensity_apply _ hmeas]
  rw [hq]
  congr 1
  have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun p => ENNReal.ofReal (wt G (e.symm p))) (s ×ˢ t)
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  have hf : Measurable (fun p => ENNReal.ofReal (wt G (e.symm p))) :=
    ((measurable_wt hG).comp e.symm.measurable).ennreal_ofReal
  rw [h1, ← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun xA => ?_
  have h2 : ∀ y : {i // i ∉ A} → Torus d, ENNReal.ofReal (wt G (e.symm (xA, y))) =
      ENNReal.ofReal (wt (GA G A) xA) * ENNReal.ofReal (wt (GB G A xA) y) := fun y => by
    rw [he, wt_split G hG.ve hS A xA y, ENNReal.ofReal_mul (wt_nonneg (GA_ok hG A) xA)]
  simp only [h2]
  exact lintegral_const_mul _ (measurable_wt (GB_ok hG A xA)).ennreal_ofReal

/-- density of the first marginal -/
def margDens (G : Data d (Fin k)) (A : Finset (Fin k)) (xA : {i // i ∈ A} → Torus d) : ℝ≥0∞ :=
  (ENNReal.ofReal (ZN G))⁻¹ * (ENNReal.ofReal (wt (GA G A) xA) * ENNReal.ofReal (ZN (GB G A xA)))

theorem measurable_margDens {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k)) :
    Measurable (margDens G A) := by
  unfold margDens
  exact measurable_const.mul ((measurable_wt (GA_ok hG A)).ennreal_ofReal.mul
    (measurable_ZNGB hG A).ennreal_ofReal)

theorem lintegral_wtGB {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (A : Finset (Fin k))
    (xA : {i // i ∈ A} → Torus d) :
    ∫⁻ y, ENNReal.ofReal (wt (GB G A xA) y) ∂(μι d {i // i ∉ A}) =
      ENNReal.ofReal (ZN (GB G A xA)) := by
  have hB := GB_ok hG A xA
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_wt hB)
    (Filter.Eventually.of_forall (wt_nonneg hB))).symm

theorem split_fst {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (hS : G.S = Finset.univ)
    (A : Finset (Fin k)) :
    ((Qm G).map (splitEquiv (X := fun _ : Fin k => Torus d) A)).fst =
      (μι d {i // i ∈ A}).withDensity (margDens G A) := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ hs]
  have : (Prod.fst ⁻¹' s : Set (({i // i ∈ A} → Torus d) × ({i // i ∉ A} → Torus d))) =
      s ×ˢ Set.univ := by ext p; simp
  have hZNne : (ENNReal.ofReal (ZN G))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (ZN_pos hG)).ne'
  rw [this, split_rect hG hS A hs MeasurableSet.univ, ← lintegral_const_mul' _ _ hZNne]
  refine setLIntegral_congr_fun hs fun xA _ => ?_
  rw [Measure.restrict_univ, lintegral_wtGB hG A xA]
  rfl

theorem split_rect_eq {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (hS : G.S = Finset.univ)
    (A : Finset (Fin k)) {s : Set ({i // i ∈ A} → Torus d)} {t : Set ({i // i ∉ A} → Torus d)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (Qm G).map (splitEquiv (X := fun _ : Fin k => Torus d) A) (s ×ˢ t) =
      (((Qm G).map (splitEquiv (X := fun _ : Fin k => Torus d) A)).fst ⊗ₘ condKer G A)
        (s ×ˢ t) := by
  have := Qm_isProb hG
  have := condKer_isMarkov hG A
  have hZNne : (ENNReal.ofReal (ZN G))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (ZN_pos hG)).ne'
  rw [Measure.compProd_apply_prod hs ht, split_fst hG hS A,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_margDens hG A)
      (Kernel.measurable_coe _ ht) hs, split_rect hG hS A hs ht,
    ← lintegral_const_mul' _ _ hZNne]
  refine setLIntegral_congr_fun hs fun xA _ => ?_
  have hZ := ZN_pos (GB_ok hG A xA)
  simp only [Pi.mul_apply, margDens, condKer_apply hG A xA ht]
  have h1 : ENNReal.ofReal (ZN (GB G A xA)) * ENNReal.ofReal (ZN (GB G A xA))⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hZ.le, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]
  symm
  calc (ENNReal.ofReal (ZN G))⁻¹ * (ENNReal.ofReal (wt (GA G A) xA) *
        ENNReal.ofReal (ZN (GB G A xA))) * (ENNReal.ofReal (ZN (GB G A xA))⁻¹ *
        ∫⁻ y in t, ENNReal.ofReal (wt (GB G A xA) y) ∂(μι d {i // i ∉ A}))
      = (ENNReal.ofReal (ZN G))⁻¹ * (ENNReal.ofReal (wt (GA G A) xA) *
        ((ENNReal.ofReal (ZN (GB G A xA)) * ENNReal.ofReal (ZN (GB G A xA))⁻¹) *
        ∫⁻ y in t, ENNReal.ofReal (wt (GB G A xA) y) ∂(μι d {i // i ∉ A}))) := by ring
    _ = _ := by rw [h1, one_mul]

theorem split_eq_compProd {G : Data d (Fin k)} {M : ℝ} (hG : G.Ok M) (hS : G.S = Finset.univ)
    (A : Finset (Fin k)) :
    (Qm G).map (splitEquiv (X := fun _ : Fin k => Torus d) A) =
      ((Qm G).map (splitEquiv (X := fun _ : Fin k => Torus d) A)).fst ⊗ₘ condKer G A := by
  have := Qm_isProb hG
  have := condKer_isMarkov hG A
  refine ext_of_generate_finite
    (Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t}) generateFrom_prod.symm
    isPiSystem_prod ?_ ?_
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact split_rect_eq hG hS A hs ht
  · simp

end

end UniformLSI.Lib.SmallStrength
