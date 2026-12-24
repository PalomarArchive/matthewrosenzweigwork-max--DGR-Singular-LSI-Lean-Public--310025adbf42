module

/-
The tag-in-cube step of `prop:periodic-bulk#local-block-gradient` (App. A, L4843–L4847):

> Conditionally on the other positions of `S`, tag `i` has law `μ_i = ν_Y(·|Q)`. The second
> endpoint integral over `Q` uses `ν_Y(Q) μ_i`, where `ν_Y(Q) ≤ D₀|Q|` ... The double integral
> in the normalized block is consequently bounded by `2 D₀ |Q| E_μ[Var_{μ_i} f] ≤ 2 D₀ |Q| Var_μ f`.

INTERNAL PROVIDER STATEMENT (no frozen counterpart). Route: instead of conditioning on the tag
inside the block, the endpoint difference is split around a comparison function `m` that does
not depend on `x_i` (`(a-b)² ≤ 2(a-m)² + 2(b-m)²`), and the two halves are identified by
`slot_symm`; with `m` the block mean this is the source's `E_μ[Var_{μ_i} f] ≤ Var_μ f` step (with
constant `4` instead of `2`).

* `cube_step`: for `A'` measurable and not depending on `x_i`, `Q` measurable, `ν_Y(Q) ≤ D_Q`,
  `∫_{A' ∩ {x_i ∈ Q}} ∫_Q |f(X) - f(X^{i→z})|² dν_Y(z) dP ≤ 4 D_Q ∫_{A' ∩ {x_i ∈ Q}} (f - m)² dP`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.BlockStep

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2

variable {d N : ℕ}

lemma ofReal_sq_sub_le (a b m : ℝ) :
    ENNReal.ofReal ((a - b) ^ 2) ≤
      2 * ENNReal.ofReal ((a - m) ^ 2) + 2 * ENNReal.ofReal ((b - m) ^ 2) := by
  have h : (a - b) ^ 2 ≤ 2 * (a - m) ^ 2 + 2 * (b - m) ^ 2 := by
    nlinarith [sq_nonneg (a + b - 2 * m)]
  calc ENNReal.ofReal ((a - b) ^ 2) ≤ ENNReal.ofReal (2 * (a - m) ^ 2 + 2 * (b - m) ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

lemma indicator_inter_eq {α : Type*} (A B : Set α) (F : α → ℝ≥0∞) (X : α) :
    (A ∩ B).indicator F X = B.indicator (fun X => A.indicator 1 X * F X) X := by
  by_cases hA : X ∈ A <;> by_cases hB : X ∈ B <;> simp [Set.indicator, hA, hB]

/-- **Tag-in-cube step** (L4843–L4847). -/
theorem cube_step (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (hg : ∀ x, g (-x) = g x)
    (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d)))) (hq1 : 0 < ∫ x, q x)
    (β : ℝ) (hβ : 0 ≤ β) (i : Fin N) {Q : Set (UnitAddTorus (Fin d))} (hQ : MeasurableSet Q)
    {A' : Set (Configuration d N)} (hA' : MeasurableSet A')
    (hA'i : ∀ X y, Function.update X i y ∈ A' ↔ X ∈ A') {DQ : ℝ}
    (hνQ : ∀ X, tagLaw g q β i X Q ≤ ENNReal.ofReal DQ) {f : Configuration d N → ℝ}
    (hfm : Measurable f) {m : Configuration d N → ℝ} (hmm : Measurable m)
    (hmi : ∀ X y, m (Function.update X i y) = m X) :
    ∫⁻ X, (A' ∩ {X | X i ∈ Q}).indicator
        (fun X => ∫⁻ z in Q, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2)
          ∂(tagLaw g q β i X)) X ∂(CanonicalLaw g q β) ≤
      4 * ENNReal.ofReal DQ * ∫⁻ X, (A' ∩ {X | X i ∈ Q}).indicator
        (fun X => ENNReal.ofReal ((f X - m X) ^ 2)) X ∂(CanonicalLaw g q β) := by
  set P := CanonicalLaw (N := N) g q β
  set h : Configuration d N → ℝ≥0∞ := fun X => ENNReal.ofReal ((f X - m X) ^ 2) with hh
  have hhm : Measurable h := ((hfm.sub hmm).pow_const 2).ennreal_ofReal
  set R : Configuration d N → ℝ≥0∞ := A'.indicator 1 with hR
  have hRm : Measurable R := measurable_const.indicator hA'
  have hRi : ∀ X y, R (Function.update X i y) = R X := by
    intro X y
    by_cases hX : X ∈ A'
    · rw [hR, Set.indicator_of_mem hX, Set.indicator_of_mem ((hA'i X y).2 hX)]; rfl
    · rw [hR, Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt (hA'i X y).1 hX)]
  set B : Set (Configuration d N) := {X | X i ∈ Q}
  have hBm : MeasurableSet B := (measurable_pi_apply i) hQ
  set Φ : Configuration d N → ℝ≥0∞ := fun X => ∫⁻ z in Q, h (Function.update X i z)
    ∂(tagLaw g q β i X) with hΦ
  have hνm : Measurable fun X : Configuration d N => tagLaw g q β i X Q := by
    have hm := measurable_lintegral_tagLaw g q hgm hqm β i
      (G := fun p : Configuration d N × UnitAddTorus (Fin d) => Q.indicator (fun _ => 1) p.2)
      (measurable_const.indicator (hQ.preimage measurable_snd))
    convert hm using 1
    funext X
    simp only
    rw [lintegral_indicator hQ, setLIntegral_one]
  have hΦm : Measurable Φ := by
    have hm := measurable_lintegral_tagLaw g q hgm hqm β i
      (G := fun p : Configuration d N × UnitAddTorus (Fin d) =>
        Q.indicator (fun z => h (Function.update p.1 i z)) p.2)
      ((hhm.comp measurable_update').indicator (hQ.preimage measurable_snd))
    convert hm using 1
    funext X
    simp only [hΦ]
    rw [lintegral_indicator hQ]
  -- pointwise splitting
  have hpt : ∀ X, ∫⁻ z in Q, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2)
      ∂(tagLaw g q β i X) ≤ 2 * (tagLaw g q β i X Q * h X) + 2 * Φ X := by
    intro X
    calc ∫⁻ z in Q, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2) ∂(tagLaw g q β i X)
        ≤ ∫⁻ z in Q, (2 * h X + 2 * h (Function.update X i z)) ∂(tagLaw g q β i X) := by
          refine lintegral_mono fun z => ?_
          have := ofReal_sq_sub_le (f X) (f (Function.update X i z)) (m X)
          simpa [hh, hmi] using this
      _ = 2 * (tagLaw g q β i X Q * h X) + 2 * Φ X := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul 2
            (f := fun a => h (Function.update X i a)) (hhm.comp (measurable_update X)),
            setLIntegral_const, hΦ]
          ring
  have hsplit : ∀ X, (A' ∩ B).indicator (fun X => 2 * (tagLaw g q β i X Q * h X) + 2 * Φ X) X =
      2 * B.indicator (fun X => R X * tagLaw g q β i X Q * h X) X +
        2 * B.indicator (fun X => R X * Φ X) X := by
    intro X
    rw [indicator_inter_eq]
    by_cases hB : X ∈ B
    · simp only [Set.indicator_of_mem hB, hR]
      ring
    · simp [Set.indicator_of_notMem hB]
  have hsym := slot_symm g q hgm hg c hc hgl hqm hq0 hqi hq1 β hβ i hRm hRi hQ hhm
  calc ∫⁻ X, (A' ∩ B).indicator (fun X => ∫⁻ z in Q,
          ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2) ∂(tagLaw g q β i X)) X ∂P
      ≤ ∫⁻ X, (A' ∩ B).indicator
          (fun X => 2 * (tagLaw g q β i X Q * h X) + 2 * Φ X) X ∂P :=
        lintegral_mono fun X => Set.indicator_le_indicator (hpt X)
    _ = 2 * ∫⁻ X, B.indicator (fun X => R X * tagLaw g q β i X Q * h X) X ∂P +
          2 * ∫⁻ X, B.indicator (fun X => R X * Φ X) X ∂P := by
        rw [lintegral_congr hsplit, lintegral_add_left (f := fun X =>
            2 * B.indicator (fun X => R X * tagLaw g q β i X Q * h X) X)
          ((((hRm.mul hνm).mul hhm).indicator hBm).const_mul 2),
          lintegral_const_mul 2 (f := fun X => B.indicator (fun X => R X * tagLaw g q β i X Q * h X) X)
            (((hRm.mul hνm).mul hhm).indicator hBm),
          lintegral_const_mul 2 (f := fun X => B.indicator (fun X => R X * Φ X) X)
            ((hRm.mul hΦm).indicator hBm)]
    _ = 4 * ∫⁻ X, B.indicator (fun X => R X * tagLaw g q β i X Q * h X) X ∂P := by
        rw [hsym]; ring
    _ ≤ 4 * ∫⁻ X, B.indicator (fun X => ENNReal.ofReal DQ * (R X * h X)) X ∂P := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun X => Set.indicator_le_indicator ?_) zero_le
        calc R X * tagLaw g q β i X Q * h X = tagLaw g q β i X Q * (R X * h X) := by ring
          _ ≤ ENNReal.ofReal DQ * (R X * h X) := by gcongr; exact hνQ X
    _ = 4 * ENNReal.ofReal DQ * ∫⁻ X, (A' ∩ B).indicator h X ∂P := by
        rw [mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 2
        funext X
        rw [indicator_inter_eq]
        by_cases hB : X ∈ B
        · simp [Set.indicator_of_mem hB, hR]
        · simp [Set.indicator_of_notMem hB]

end RieszPoincare.Providers.PeriodicBulk.Assembly5
