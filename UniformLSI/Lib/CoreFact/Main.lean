module

public import Mathlib
public import UniformLSI.Lib.CoreFact.Bridge
public import UniformLSI.Lib.PosSplit.Main
public import UniformLSI.Lib.SmallStrength.Main
public import UniformLSI.Lib.Reveal.Defs

/-!
# Core factorization (`prop:common-completion#core-factorization`)

For the short kernel `S_{R,ε}` with `R` small (depending only on `d, s, a, p, B, Qp`), the Gibbs
law `repLaw S_{R,ε} β q` satisfies the entropy factorization (3.6) with a constant `Cat`
depending only on the same data.  The proof clamps the references to `[0, max Qp 0]`, identifies
the law with a pinned law with no pins, and applies `small_strength`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.CoreFact

open UniformLSI UniformLSI.Lib.Reveal UniformLSI.Lib.SmallStrength UniformLSI.Lib.PosSplit
  UniformLSI.Lib.ReplGap

noncomputable section

theorem core_factorization (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) (B Qp : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 16 ∧ ∃ Cat : ℝ, 1 ≤ Cat ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ Qp) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
        P = repLaw (shortKernel d s a p R ε) β q →
      ∀ (F : Config d N → ℝ≥0) (hFm : Measurable F),
        Integrable (fun X => (F X : ℝ)) P →
        entropyExt P F hFm.aemeasurable ≤
          ENNReal.ofReal Cat *
            ∑ i : Fin N, ∫⁻ xA, condEnt (X := fun _ : Fin N => Torus d) P F hFm {i}ᶜ xA
              ∂(splitMeasure (X := fun _ : Fin N => Torus d) P {i}ᶜ).fst := by
  obtain ⟨D, hD0, hDconv⟩ := short_convolution d s a hd hs hsd ha p hp
  obtain ⟨b₀, hb₀, A, hA, hss⟩ := small_strength (max Qp 0) D
  set e : ℝ := (d : ℝ) - s with he
  have he0 : 0 < e := by rw [he]; linarith
  set c : ℝ := max B 0 * |Mp d s a p| with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set x₀ : ℝ := (b₀ / (c + 1)) ^ e⁻¹ with hx₀
  have hx₀pos : 0 < x₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min (1 / 16) x₀, lt_min (by norm_num) hx₀pos, min_le_left _ _,
    Real.exp (4 * A * b₀), Real.one_le_exp (by positivity), ?_⟩
  intro N β hβ0 hβB ε hε q hqm hqb hq1 P _ hP F hFm hFi
  set R : ℝ := min (1 / 16) x₀ with hR
  have hRpos : 0 < R := lt_min (by norm_num) hx₀pos
  have hR16 : R ≤ 1 / 16 := min_le_left _ _
  -- the mass bound (3.7)
  have hRe : R ^ e ≤ b₀ / (c + 1) := by
    calc R ^ e ≤ x₀ ^ e := Real.rpow_le_rpow hRpos.le (min_le_right _ _) he0.le
      _ = b₀ / (c + 1) := Real.rpow_inv_rpow (by positivity) he0.ne'
  obtain ⟨hKm, hK0, hKe, hKi, hKint⟩ :=
    shortKernel_regular d s a hd hs hsd ha p hp hRpos ε
  have hmass : shortMass d s a p R = Mp d s a p * R ^ e := (short_mass d s a hd hs hsd ha p hp hRpos).2
  have hmass0 : 0 ≤ shortMass d s a p R := by
    rw [← hKint]; exact integral_nonneg hK0
  have hβM : β * shortMass d s a p R ≤ b₀ := by
    have h1 : β * shortMass d s a p R ≤ max B 0 * (|Mp d s a p| * R ^ e) := by
      rw [hmass]
      have hRe0 : 0 ≤ R ^ e := by positivity
      exact mul_le_mul (hβB.trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_abs_self _) hRe0) (by rw [← hmass]; exact hmass0)
        (le_max_right _ _)
    have h2 : max B 0 * (|Mp d s a p| * R ^ e) ≤ b₀ := by
      have h3 : max B 0 * (|Mp d s a p| * R ^ e) = c * R ^ e := by rw [hc]; ring
      have h4 : c * R ^ e ≤ c * (b₀ / (c + 1)) := mul_le_mul_of_nonneg_left hRe hc0
      have h5 : c * (b₀ / (c + 1)) ≤ b₀ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      rw [h3]
      exact h4.trans h5
    exact h1.trans h2
  -- the clamp
  obtain ⟨q', hq'm, hq'0, hq'M, hq'ae, hq'1⟩ := clamp_facts q hqm Qp hqb hq1
  have hP' : P = pinnedLaw (k := N) (J := 0) (fun y => β / N * shortKernel d s a p R ε y)
      (fun l => l.elim0) (fun l => l.elim0) q' := by
    rw [hP, GlobalPI.repLaw_congr_ae _ _ hq'ae]
    exact repLaw_eq_pinnedLaw _ hKm hK0 β hβ0 q' hq'm hq'0 (max Qp 0) hq'M hq'1 _ _
  have hb : 0 ≤ β / N := div_nonneg hβ0 (Nat.cast_nonneg _)
  have ha1 : a₁ (fun y => β / N * shortKernel d s a p R ε y) =
      β / N * shortMass d s a p R := by
    unfold a₁
    rw [integral_const_mul, hKint]
  have hNa : (N : ℝ) * a₁ (fun y => β / N * shortKernel d s a p R ε y) ≤ b₀ := by
    rw [ha1]
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0; simpa using hb₀.le
    · have : (N : ℝ) * (β / N * shortMass d s a p R) = β * shortMass d s a p R := by
        field_simp
      rw [this]; exact hβM
  have hNa0 : 0 ≤ (N : ℝ) * a₁ (fun y => β / N * shortKernel d s a p R ε y) := by
    rw [ha1]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hb hmass0)
  obtain ⟨-, hmain⟩ := hss d N N 0 le_rfl (fun y => β / N * shortKernel d s a p R ε y)
    (measurable_const.mul hKm) (fun y => mul_nonneg hb (hK0 y))
    (fun y => by simp [hKe y]) (hKi.const_mul _)
    (by simpa using hDconv R hRpos hR16 ε hε (β / N) hb)
    q' hq'm hq'0 hq'M hq'1 (fun l => l.elim0) (fun l => l.elim0) (fun l => l.elim0)
    (by simp) hNa P hP'
  refine (hmain F hFm hFi).trans ?_
  refine mul_le_mul_left ?_ _
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : 4 * A * (N : ℝ) * a₁ (fun y => β / N * shortKernel d s a p R ε y) =
      4 * A * ((N : ℝ) * a₁ (fun y => β / N * shortKernel d s a p R ε y)) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hNa (by positivity)

end

end UniformLSI.Lib.CoreFact

end
