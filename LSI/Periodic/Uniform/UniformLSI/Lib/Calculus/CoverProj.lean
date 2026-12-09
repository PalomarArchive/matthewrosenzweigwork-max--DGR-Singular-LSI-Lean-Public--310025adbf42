module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Frozen.SmoothGraph

/-!
# Calculus on the cover: lift independence of the labeled gradient and `L²` membership

Public Lib lemmas (namespace `UniformLSI.Lib.Calculus`): `coverProj_coverRep`,
`gradient_comp_coverProj_eq`, `memLp_comp_coverRep`, `labeledGradient_coverProj'`,
`smooth_mem_smoothGraph'`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Calculus

open UniformLSI

variable {d N : ℕ}

theorem coverProj_coverRep (X : Config d N) : coverProj (coverRep X) = X := by
  funext i j
  simp only [coverProj, coverRep]
  exact AddCircle.coe_equivIco

theorem coverProj_add_int (z v : Cover d N) (hv : ∀ c, ∃ n : ℤ, v c = n) :
    coverProj (z + v) = coverProj z := by
  funext i j
  simp only [coverProj, PiLp.add_apply, AddCircle.coe_add]
  obtain ⟨n, hn⟩ := hv (i, j)
  rw [hn]
  have : (((n : ℝ) : UnitAddCircle)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩
  rw [this, add_zero]

theorem exists_int_of_coverProj_eq {y y' : Cover d N} (h : coverProj y = coverProj y') (c : Fin N × Fin d) :
    ∃ n : ℤ, y' c - y c = n := by
  have h1 : ((y c : ℝ) : UnitAddCircle) = ((y' c : ℝ) : UnitAddCircle) := by
    have := congrFun (congrFun h c.1) c.2
    exact this
  have h2 : (((y' c - y c : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, h1, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨n, hn⟩ := h2
  exact ⟨n, by simpa using hn.symm⟩

/-- A function of the form `F ∘ coverProj` has the same gradient at points with equal projection. -/
theorem gradient_comp_coverProj_eq (F : Config d N → ℝ) {y y' : Cover d N}
    (h : coverProj y = coverProj y') :
    gradient (F ∘ coverProj) y' = gradient (F ∘ coverProj) y := by
  choose n hn using exists_int_of_coverProj_eq h
  set v : Cover d N := y' - y with hv
  have hvint : ∀ c, ∃ m : ℤ, v c = m := fun c => ⟨n c, by simp [hv, hn c]⟩
  have hper : (fun z => (F ∘ coverProj) (z + v)) = F ∘ coverProj := by
    funext z
    simp only [Function.comp_apply, coverProj_add_int z v hvint]
  have hy' : y' = y + v := by simp [hv]
  have hfd : fderiv ℝ (F ∘ coverProj) y' = fderiv ℝ (F ∘ coverProj) y := by
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := F ∘ coverProj) (x := y) v
    rw [hper] at this
    rw [hy']
    exact this.symm
  unfold gradient
  rw [hfd]

theorem labeledGradient_coverProj' (f : Config d N → ℝ) (hf : IsSmoothTest f) (y : Cover d N) :
    labeledGradient f hf (coverProj y) = gradient (f ∘ coverProj) y := by
  unfold labeledGradient
  exact gradient_comp_coverProj_eq f (by rw [coverProj_coverRep])

theorem measurable_coverRep : Measurable (coverRep : Config d N → Cover d N) := by
  have hm : Measurable fun X : Config d N => fun ij : Fin N × Fin d =>
      ((AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) := by
    refine Measurable.of_eval fun ij => ?_
    exact measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
        ((measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin d => ℝ)).measurable.comp hm

theorem coverRep_mem_Icc (X : Config d N) :
    coverRep X ∈ (WithLp.toLp 2 : (Fin N × Fin d → ℝ) → Cover d N) ''
      Set.Icc (0 : Fin N × Fin d → ℝ) 1 := by
  refine ⟨fun ij => ((AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ),
    ?_, rfl⟩
  constructor
  · intro ij; exact (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2)).2.1
  · intro ij; exact (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2)).2.2.le.trans (by simp)

/-- A continuous function on the cover, composed with the representative map, is in every `L^p`
of a finite measure. -/
theorem memLp_comp_coverRep {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (h : Cover d N → E) (hc : Continuous h)
    (P : Measure (Config d N)) [IsFiniteMeasure P] (p : ENNReal) :
    MemLp (h ∘ coverRep) p P := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin N × Fin d → ℝ) → Cover d N) ''
      Set.Icc (0 : Fin N × Fin d → ℝ) 1) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin d => ℝ))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound (hc.measurable.comp measurable_coverRep).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun X => hC _ (coverRep_mem_Icc X))

theorem smooth_mem_smoothGraph' (P : Measure (Config d N)) [IsFiniteMeasure P]
    (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    ∃ (h1 : MemLp f 2 P) (h2 : MemLp (labeledGradient f hf) 2 P),
      (h1.toLp f, h2.toLp (labeledGradient f hf)) ∈ smoothGraph P := by
  have hfe : f = (f ∘ coverProj) ∘ coverRep := by
    funext X; simp [Function.comp_apply, coverProj_coverRep]
  have h1 : MemLp f 2 P := by
    rw [hfe]; exact memLp_comp_coverRep _ hf.continuous P 2
  have h2 : MemLp (labeledGradient f hf) 2 P := by
    have : labeledGradient f hf = gradient (f ∘ coverProj) ∘ coverRep := rfl
    rw [this]
    refine memLp_comp_coverRep _ ?_ P 2
    have hd : ContDiff ℝ 1 (f ∘ coverProj) := hf.of_le (by exact_mod_cast le_top)
    exact (LinearIsometryEquiv.continuous _).comp (hd.continuous_fderiv one_ne_zero)
  exact ⟨h1, h2, f, hf, h1, h2, rfl⟩

end UniformLSI.Lib.Calculus
