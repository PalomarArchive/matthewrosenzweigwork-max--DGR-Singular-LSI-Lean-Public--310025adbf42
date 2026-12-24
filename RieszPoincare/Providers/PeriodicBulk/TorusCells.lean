module

/-
Dyadic cells of the torus `𝕋^d = UnitAddTorus (Fin d)` (App. A, L4339–L4341: "the dyadic grid
down to `h_N`").

INTERNAL PROVIDER DEFINITION (no frozen counterpart): the level-`j` cell of `x` is indexed by
`torusIdx d j x = (⌈2^j x̃_k⌉)_k ∈ ℤ^d`, `x̃_k ∈ (0,1]` the representative of the `k`-th
coordinate (`AddCircle.equivIoc 1 0`); the cell is the half-open cube
`∏_k ((n_k - 1) 2^{-j}, n_k 2^{-j}]` of side `2^{-j}`, and cells of consecutive levels are nested.

Proved: `torusIdx d j` is measurable; every level-`j` cell has Haar volume `≤ 2^{-jd}`; for
`σ = q·m` with `q ≤ Q`, `σ(cell) ≤ Q 2^{-jd}` — the cell-mass input `hcell` of
`occ_diagonal` with `m_j = Q 2^{-jd}`.
-/
public import RieszPoincare.Providers.PeriodicBulk.OccupationDiagonal
public import RieszPoincare.Providers.TorusKernel.KernelRegularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set

/-- Representative in `(0, 1]` of a point of the unit circle. -/
noncomputable def circRep (θ : UnitAddCircle) : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)

lemma measurable_circRep : Measurable circRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable

/-- Level-`j` dyadic cell index on the circle: `⌈2^j θ̃⌉`. -/
noncomputable def circIdx (j : ℕ) (θ : UnitAddCircle) : ℤ := ⌈(2 : ℝ) ^ j * circRep θ⌉

lemma measurable_circIdx (j : ℕ) : Measurable (circIdx j) :=
  (measurable_const.mul measurable_circRep).ceil

/-- Level-`j` dyadic cell index on `𝕋^d`. -/
noncomputable def torusIdx (d : ℕ) (j : ℕ) (x : UnitAddTorus (Fin d)) : Fin d → ℤ :=
  fun k => circIdx j (x k)

lemma measurable_torusIdx (d j : ℕ) : Measurable (torusIdx d j) :=
  measurable_pi_lambda _ fun k => (measurable_circIdx j).comp (measurable_pi_apply k)

/-- A level-`j` arc has length `≤ 2^{-j}`. -/
lemma volume_circIdx_le (j : ℕ) (n : ℤ) :
    volume (circIdx j ⁻¹' {n}) ≤ ENNReal.ofReal ((2 : ℝ) ^ j)⁻¹ := by
  have hm : MeasurableSet (circIdx j ⁻¹' {n}) := measurable_circIdx j (measurableSet_singleton n)
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hm]
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' (circIdx j ⁻¹' {n}) ∩ Ioc 0 (0 + 1) ⊆
      Ioc (((n : ℝ) - 1) / 2 ^ j) ((n : ℝ) / 2 ^ j) := by
    rintro y ⟨hy, hyI⟩
    simp only [mem_preimage, mem_singleton_iff, circIdx, circRep] at hy
    rw [AddCircle.equivIoc_coe_eq hyI] at hy
    simp only at hy
    rw [Int.ceil_eq_iff] at hy
    constructor
    · rw [div_lt_iff₀ h2]; linarith [hy.1]
    · rw [le_div_iff₀ h2]; linarith [hy.2]
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Ioc]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_div]; simp

/-- A level-`j` cell of `𝕋^d` has volume `≤ 2^{-jd}`. -/
lemma volume_torusIdx_le (d j : ℕ) (κ : Fin d → ℤ) :
    volume (torusIdx d j ⁻¹' {κ}) ≤ ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) := by
  have hset : torusIdx d j ⁻¹' {κ} = Set.pi univ fun k => circIdx j ⁻¹' {κ k} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, true_implies, torusIdx,
      funext_iff]
  rw [hset, volume_pi_pi]
  calc ∏ k, volume (circIdx j ⁻¹' {κ k}) ≤ ∏ _k : Fin d, ENNReal.ofReal ((2 : ℝ) ^ j)⁻¹ :=
        Finset.prod_le_prod' fun k _ => volume_circIdx_le j (κ k)
    _ = ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]

/-- **Cell mass** for `σ = q·m`, `0 ≤ q ≤ Q`: `σ(cell) ≤ Q 2^{-jd}`. -/
lemma sigma_torusIdx_le (d : ℕ) (q : UnitAddTorus (Fin d) → ℝ) (Q : ℝ) (hQ : 0 ≤ Q) (hqQ : ∀ x, q x ≤ Q)
    (j : ℕ) (κ : Fin d → ℤ) :
    ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)).real
        (torusIdx d j ⁻¹' {κ}) ≤ Q * ((2 : ℝ) ^ j)⁻¹ ^ d := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hm : MeasurableSet (torusIdx d j ⁻¹' {κ}) :=
    measurable_torusIdx d j (measurableSet_singleton κ)
  have hle : ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) (torusIdx d j ⁻¹' {κ}) ≤
      ENNReal.ofReal Q * ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) := by
    rw [withDensity_apply _ hm]
    calc ∫⁻ x in torusIdx d j ⁻¹' {κ}, ENNReal.ofReal (q x)
        ≤ ∫⁻ _x in torusIdx d j ⁻¹' {κ}, ENNReal.ofReal Q :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hqQ x)
      _ = ENNReal.ofReal Q * volume (torusIdx d j ⁻¹' {κ}) := by
          rw [setLIntegral_const]
      _ ≤ _ := by gcongr; exact volume_torusIdx_le d j κ
  rw [← ENNReal.ofReal_mul hQ] at hle
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

end RieszPoincare.Providers.PeriodicBulk
