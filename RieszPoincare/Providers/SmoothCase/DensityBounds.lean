module

public import RieszPoincare.Providers.SmoothCase.Defs

@[expose] public section

set_option autoImplicit false

/-!
# `sec:reduction#smooth-density-bounds` (source L278–L281)

For a reference in the smooth class, `b̃ = b ∘ torusProj` is `3L`-Lipschitz (`L_b = 3L`), and the
normalization `∫ e^b = 1` gives `e^{-D} ≤ q = e^b ≤ e^{D}` with
`D = densBound d L = 3 L · diam([0,1]^d)`.

Route deviation (constant only): the source bound uses `diam(𝕋^d) = √d/2`; we use the diameter
`√d` of the fundamental box `[0,1]^d`, i.e. a larger constant depending only on `d, L`.  Only the
existence of common positive density bounds depending on `d, L` is consumed (by `eq:bulk` and
`sec:reduction#fixed-N-gap`).
-/

open MeasureTheory Filter Topology
open RieszPoincareDraft

namespace RieszPoincare.Providers.SmoothCase

/-- `D = L_b · diam([0,1]^d)` with `L_b = 3L`. -/
noncomputable def densBound (d : ℕ) (L : ℝ) : ℝ := 3 * L * Metric.diam (TorusKernel.unitBox d)

theorem densBound_nonneg (d : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ densBound d L :=
  mul_nonneg (by linarith) Metric.diam_nonneg

/-- **`sec:reduction#smooth-density-bounds`**: `b` is measurable and `|b| ≤ D`, so
`e^{-D} ≤ q ≤ e^{D}`. -/
theorem smoothRef_bounds {d : ℕ} {s L κ α : ℝ} (hL : 0 ≤ L)
    {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ}
    (h : SmoothRef d s L κ α b b₁ b₂ b₃ c₀) :
    Measurable b ∧ ∀ x, -densBound d L ≤ b x ∧ b x ≤ densBound d L := by
  obtain ⟨hnorm, hsum, -, -, -, hL₁, hL₂, hL₃, -⟩ := h
  have hLc : ((L.toNNReal : NNReal) : ℝ) = L := Real.coe_toNNReal L hL
  set F := b ∘ torusProj d with hF
  have hFe : F = fun y => (b₁ ∘ torusProj d) y + (b₂ ∘ torusProj d) y +
      (b₃ ∘ torusProj d) y + c₀ := funext fun y => hsum _
  have hLip : ∀ y z, |F y - F z| ≤ 3 * L * dist y z := by
    intro y z
    have h1 := hL₁.dist_le_mul y z
    have h2 := hL₂.dist_le_mul y z
    have h3 := hL₃.dist_le_mul y z
    rw [hLc, Real.dist_eq] at h1 h2 h3
    rw [hFe]
    simp only
    calc |(b₁ ∘ torusProj d) y + (b₂ ∘ torusProj d) y + (b₃ ∘ torusProj d) y + c₀ -
          ((b₁ ∘ torusProj d) z + (b₂ ∘ torusProj d) z + (b₃ ∘ torusProj d) z + c₀)|
        = |((b₁ ∘ torusProj d) y - (b₁ ∘ torusProj d) z) +
            ((b₂ ∘ torusProj d) y - (b₂ ∘ torusProj d) z) +
            ((b₃ ∘ torusProj d) y - (b₃ ∘ torusProj d) z)| := by ring_nf
      _ ≤ _ := abs_add_three _ _ _
      _ ≤ 3 * L * dist y z := by linarith
  have hFc : Continuous F := by
    rw [hFe]
    exact ((hL₁.continuous.add hL₂.continuous).add hL₃.continuous).add continuous_const
  have hbm : Measurable b := Mollify.measurable_of_continuous_lift hFc
  have hK := TorusKernel.unitBox_compact d
  have hne : (TorusKernel.unitBox d).Nonempty :=
    ⟨_, TorusKernel.torusRep_mem_unitBox d 0⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hFc.continuousOn
  obtain ⟨y₁, hy₁, hmax⟩ := hK.exists_isMaxOn hne hFc.continuousOn
  have hb : ∀ x, F y₀ ≤ b x ∧ b x ≤ F y₁ := by
    intro x
    have hx := TorusKernel.torusRep_mem_unitBox d x
    have e : F (torusRep d x) = b x := Mollify.comp_torusRep b x
    exact ⟨e ▸ hmin hx, e ▸ hmax hx⟩
  have := TorusKernel.torus_volume_isProbability d
  have hint : Integrable (fun x => Real.exp (b x)) (volume : Measure (UnitAddTorus (Fin d))) := by
    refine Integrable.of_bound hbm.exp.aestronglyMeasurable (Real.exp (F y₁))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hb x).2
  have h0 : F y₀ ≤ 0 := by
    have : Real.exp (F y₀) ≤ 1 := by
      rw [← hnorm]
      calc Real.exp (F y₀) = ∫ _x : UnitAddTorus (Fin d), Real.exp (F y₀) := by simp
        _ ≤ _ := integral_mono (integrable_const _) hint fun x => Real.exp_le_exp.mpr (hb x).1
    exact Real.exp_le_one_iff.mp this
  have h1 : 0 ≤ F y₁ := by
    have : 1 ≤ Real.exp (F y₁) := by
      rw [← hnorm]
      calc ∫ x, Real.exp (b x) ≤ ∫ _x : UnitAddTorus (Fin d), Real.exp (F y₁) :=
            integral_mono hint (integrable_const _) fun x => Real.exp_le_exp.mpr (hb x).2
        _ = Real.exp (F y₁) := by simp
    exact Real.one_le_exp_iff.mp this
  have hosc : F y₁ - F y₀ ≤ densBound d L := by
    have hd := Metric.dist_le_diam_of_mem hK.isBounded hy₁ hy₀
    have := (le_abs_self _).trans (hLip y₁ y₀)
    unfold densBound
    calc F y₁ - F y₀ ≤ 3 * L * dist y₁ y₀ := this
      _ ≤ 3 * L * Metric.diam (TorusKernel.unitBox d) :=
          mul_le_mul_of_nonneg_left hd (by linarith)
  refine ⟨hbm, fun x => ⟨?_, ?_⟩⟩
  · linarith [(hb x).1]
  · linarith [(hb x).2]

end RieszPoincare.Providers.SmoothCase
