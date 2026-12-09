module

public import Mathlib
public import UniformLSI.Frozen.GradientGraphClosure
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Frozen.Cover
public import UniformLSI.Lib.Ext.EntropyDualitySup

/-!
# The entropy inequality passes to the gradient-graph closure

For a probability measure `P`, the set `{(f, v) | Ent_P(f²) ≤ C ‖v‖²}` is closed in
`L²(P) × L²(P; ℝ^{Nd})`: if `f_n → f` in `L²` then `f_n² → f²` in `L¹`, and the entropy is lower
semicontinuous under `L¹` convergence (`Lib.Ext.entropyExt_le_liminf`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.ZeroHeat

open UniformLSI

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy-Schwarz for absolute values of `L²` functions. -/
theorem integral_norm_mul_norm_le {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ (eLpNorm u 2 μ).toReal * (eLpNorm v 2 μ).toReal := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => ‖u x‖) (g := fun x => ‖v x‖) (Filter.Eventually.of_forall fun x => norm_nonneg _)
    (Filter.Eventually.of_forall fun x => norm_nonneg _)
    (by simpa using hu.norm) (by simpa using hv.norm)
  have e1 : eLpNorm u 2 μ = ENNReal.ofReal ((∫ a, ‖u a‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) := by
    have := hu.eLpNorm_eq_integral_rpow_norm (p := 2) (by norm_num) (by norm_num)
    simpa [one_div] using this
  have e2 : eLpNorm v 2 μ = ENNReal.ofReal ((∫ a, ‖v a‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) := by
    have := hv.eLpNorm_eq_integral_rpow_norm (p := 2) (by norm_num) (by norm_num)
    simpa [one_div] using this
  rw [e1, e2, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  exact h

theorem integral_abs_sq_sub_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x ^ 2 - g x ^ 2| ∂μ ≤
      (eLpNorm (fun x => f x - g x) 2 μ).toReal * (eLpNorm (fun x => f x + g x) 2 μ).toReal := by
  have h := integral_norm_mul_norm_le (hf.sub hg) (hf.add hg)
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
  simp only [Real.norm_eq_abs, ← abs_mul, Pi.sub_apply, Pi.add_apply]
  congr 1
  ring

theorem tendsto_integral_abs_sq_sub {P : Measure Ω} [IsFiniteMeasure P] {fn : ℕ → Lp ℝ 2 P}
    {f : Lp ℝ 2 P} (h : Tendsto fn atTop (𝓝 f)) :
    Tendsto (fun n => ∫ x, |(fn n x) ^ 2 - (f x) ^ 2| ∂P) atTop (𝓝 0) := by
  have hb : ∀ n, ∫ x, |(fn n x) ^ 2 - (f x) ^ 2| ∂P ≤ ‖fn n - f‖ * ‖fn n + f‖ := by
    intro n
    refine (integral_abs_sq_sub_le (Lp.memLp (fn n)) (Lp.memLp f)).trans (le_of_eq ?_)
    rw [Lp.norm_def, Lp.norm_def]
    congr 2
    · exact eLpNorm_congr_ae (Lp.coeFn_sub (fn n) f).symm
    · exact eLpNorm_congr_ae (Lp.coeFn_add (fn n) f).symm
  have h1 : Tendsto (fun n => ‖fn n - f‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h)
  have h2 : Tendsto (fun n => ‖fn n + f‖) atTop (𝓝 ‖f + f‖) :=
    (h.add_const f).norm
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  exact squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) hb h3

section Closure

variable {d N : ℕ}

theorem integrable_nnnorm_sq {P : Measure (Config d N)} [IsFiniteMeasure P] (f : Lp ℝ 2 P) :
    Integrable (fun X => ((‖f X‖₊ ^ 2 : ℝ≥0) : ℝ)) P := by
  have := (Lp.memLp f).integrable_sq
  refine this.congr (Filter.Eventually.of_forall fun X => ?_)
  simp [sq_abs]

/-- The set `{(f, v) | Ent_P(f²) ≤ C ‖v‖²}` is closed. -/
theorem isClosed_entropy_le {d N : ℕ} (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (C : ℝ) :
    IsClosed {p : Lp ℝ 2 P × Lp (Cover d N) 2 P |
      entropyExt P (fun X => ‖p.1 X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable p.1).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal (C * ‖p.2‖ ^ 2)} := by
  refine IsSeqClosed.isClosed fun pn p hpn hlim => ?_
  have hf : Tendsto (fun n => (pn n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hv : Tendsto (fun n => (pn n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hconv : Tendsto (fun n => ∫ X, |((‖(pn n).1 X‖₊ ^ 2 : ℝ≥0) : ℝ) -
      ((‖p.1 X‖₊ ^ 2 : ℝ≥0) : ℝ)| ∂P) atTop (𝓝 0) := by
    refine (tendsto_integral_abs_sq_sub hf).congr fun n => ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp [sq_abs]
  have hlsc := Lib.Ext.entropyExt_le_liminf P (fun n X => ‖(pn n).1 X‖₊ ^ 2)
    (fun n => (Lp.aestronglyMeasurable (pn n).1).aemeasurable.nnnorm.pow_const 2)
    (fun X => ‖p.1 X‖₊ ^ 2) ((Lp.aestronglyMeasurable p.1).aemeasurable.nnnorm.pow_const 2)
    (integrable_nnnorm_sq p.1) (fun n => integrable_nnnorm_sq (pn n).1) hconv
  have hlim2 : Tendsto (fun n => ENNReal.ofReal (C * ‖(pn n).2‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (C * ‖p.2‖ ^ 2))) :=
    ENNReal.tendsto_ofReal (((hv.norm).pow 2).const_mul C)
  have hle : ∀ n, entropyExt P (fun X => ‖(pn n).1 X‖₊ ^ 2)
      ((Lp.aestronglyMeasurable (pn n).1).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal (C * ‖(pn n).2‖ ^ 2) := fun n => hpn n
  refine hlsc.trans ?_
  rw [← hlim2.liminf_eq]
  exact liminf_le_liminf (Filter.Eventually.of_forall hle)

/-- From smooth tests to the gradient-graph closure. -/
theorem entropy_le_of_mem_closure {d N : ℕ} (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (C : ℝ)
    (h : ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ smoothGraph P →
      entropyExt P (fun X => ‖f X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal (C * ‖v‖ ^ 2)) :
    ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ gradientGraphClosure P →
      entropyExt P (fun X => ‖f X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  intro f v hfv
  have hsub : smoothGraph P ⊆ {p : Lp ℝ 2 P × Lp (Cover d N) 2 P |
      entropyExt P (fun X => ‖p.1 X‖₊ ^ 2)
          ((Lp.aestronglyMeasurable p.1).aemeasurable.nnnorm.pow_const 2) ≤
        ENNReal.ofReal (C * ‖p.2‖ ^ 2)} := by
    rintro ⟨f', v'⟩ hp
    exact h f' v' hp
  have hfv' : (f, v) ∈ closure (smoothGraph P) := hfv
  have key := closure_minimal hsub (isClosed_entropy_le P C) hfv'
  rw [Set.mem_ofPred_eq] at key
  exact key

end Closure

end

end UniformLSI.Lib.ZeroHeat

end
