module

public import Mathlib
public import UniformLSI.Lib.Mobile.BlockEst
public import UniformLSI.Lib.Mobile.Newton

/-!
# Uniform bound and curvature of the pair block
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem abs_pd_le {d : ℕ} (f : Eucl d → ℝ) (p : Fin d) (z : Eucl d) :
    |pd f p z| ≤ ‖fderiv ℝ f z‖ := by
  have := (fderiv ℝ f z).le_opNorm (EuclideanSpace.single p (1 : ℝ))
  simpa [pd, PiLp.norm_single] using this

theorem pd_Fe_bound {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (p q : Fin d) (z : Eucl d) :
    |pd (Fe d ℓ) q z| ≤ 10 * ℓ ∧ |pd (pd (Fe d ℓ) q) p z| ≤ 90 := by
  by_cases hfar : ℓ ≤ torusDist (liftE d z)
  · obtain ⟨h1, h2⟩ := pd_Fe_far hℓ hℓ1 p q hfar
    rw [h1, h2]
    simp only [abs_zero]
    exact ⟨by positivity, by norm_num⟩
  · have hfar := not_le.mp hfar
    set w := torusRep d (liftE d z) with hw
    have hwn : ‖w‖ = torusDist (liftE d z) := (torusRep_spec d (liftE d z)).2
    have hwl : ‖w‖ < ℓ := by rw [hwn]; exact hfar
    have hw2 : ‖w‖ < 1 / 2 := by linarith
    have hs0 : 0 ≤ ‖w‖ ^ 2 / ℓ ^ 2 := by positivity
    have hwq : ∀ i, |w i| ≤ ‖w‖ := fun i => by
      have := PiLp.norm_apply_le w i
      rwa [Real.norm_eq_abs] at this
    obtain ⟨h1, h2⟩ := pd_Fe_rep d ℓ p q z
    rw [h1, h2, pd_Fe_eq_pd_Gr d ℓ q hw2, pd_pd_Fe_eq_pd_pd_Gr d ℓ p q hw2, pd_Gr hℓ,
      pd_pd_Gr hℓ]
    have hf1 := abs_deriv_fprof_le hs0
    have hf2 := abs_fprof2_le hs0
    constructor
    · rw [abs_mul, abs_mul, abs_two]
      have : |w q| ≤ ℓ := (hwq q).trans hwl.le
      nlinarith [abs_nonneg (deriv fprof (‖w‖ ^ 2 / ℓ ^ 2)), abs_nonneg (w q)]
    · have hpq : |w p| * |w q| ≤ ℓ ^ 2 := by
        have h1 : |w p| ≤ ℓ := (hwq p).trans hwl.le
        have h2 : |w q| ≤ ℓ := (hwq q).trans hwl.le
        nlinarith [abs_nonneg (w p), abs_nonneg (w q)]
      have hite : |(if q = p then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have e1 : |4 / ℓ ^ 2 * fprof2 (‖w‖ ^ 2 / ℓ ^ 2) * w p * w q| ≤ 80 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / ℓ ^ 2)]
        have : 4 / ℓ ^ 2 * |fprof2 (‖w‖ ^ 2 / ℓ ^ 2)| * |w p| * |w q|
            = 4 / ℓ ^ 2 * |fprof2 (‖w‖ ^ 2 / ℓ ^ 2)| * (|w p| * |w q|) := by ring
        rw [this]
        calc 4 / ℓ ^ 2 * |fprof2 (‖w‖ ^ 2 / ℓ ^ 2)| * (|w p| * |w q|)
            ≤ 4 / ℓ ^ 2 * 20 * ℓ ^ 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hf2 (by positivity)) hpq
                (by positivity) (by positivity)
          _ = 80 := by field_simp; norm_num
      have e2 : |2 * deriv fprof (‖w‖ ^ 2 / ℓ ^ 2) * (if q = p then (1 : ℝ) else 0)| ≤ 10 := by
        rw [abs_mul, abs_mul, abs_two]
        nlinarith [abs_nonneg (deriv fprof (‖w‖ ^ 2 / ℓ ^ 2))]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 80 + 10 := add_le_add e1 e2
        _ = 90 := by norm_num

theorem WeightBound.pos {d : ℕ} {A : Torus d → ℝ} {A0 ℓ L : ℝ} (h : WeightBound d A A0 ℓ L)
    (z : Eucl d) : 0 < Ae A z := h.2.1 _

theorem Cx_bound {d : ℕ} {ℓ L A0 : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hL : 1 ≤ L)
    {A : Torus d → ℝ} (hW : WeightBound d A A0 ℓ L) (u v : Eucl d) (p q : Fin d) :
    |Cx (Fe d ℓ) (Ae A) u v p q| ≤ (90 + 20 * |A0|) * ((Ae A u + Ae A v) / 2) := by
  have hLl : 0 < L * ℓ := by positivity
  have hu := hW.pos u
  have hv := hW.pos v
  have ga : ∀ (x : Eucl d) (r : Fin d), |pd (Ae A) r x| ≤ |A0| * Ae A x / (L * ℓ) := by
    intro x r
    refine (abs_pd_le _ r x).trans ?_
    have := hW.2.2.1 x
    refine this.trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self A0) (hW.pos x).le) hLl.le
  obtain ⟨b1, b2⟩ := pd_Fe_bound hℓ hℓ1 p q (u - v)
  obtain ⟨b3, _⟩ := pd_Fe_bound hℓ hℓ1 q p (u - v)
  have key : ∀ (c : ℝ) (x : Eucl d) (r : Fin d), |c| ≤ 10 * ℓ →
      |c * pd (Ae A) r x / 2| ≤ 5 * |A0| * Ae A x := by
    intro c x r hc
    rw [abs_div, abs_mul, abs_two]
    have h1 := ga x r
    have h2 : |A0| * Ae A x / (L * ℓ) * (10 * ℓ) = 10 * |A0| * Ae A x / L := by
      field_simp
    have h3 : |c| * |pd (Ae A) r x| ≤ 10 * ℓ * (|A0| * Ae A x / (L * ℓ)) :=
      mul_le_mul hc h1 (abs_nonneg _) (by positivity)
    have h4 : 10 * |A0| * Ae A x / L ≤ 10 * |A0| * Ae A x := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg A0) (hW.pos x).le) (sub_nonneg.mpr hL)]
    nlinarith [abs_nonneg (pd (Ae A) r x), abs_nonneg c]
  have k1 := key _ u p b3
  have k2 := key _ v q b3
  have hH : |-(pd (pd (Fe d ℓ) q) p (u - v)) * ((Ae A u + Ae A v) / 2)| ≤
      90 * ((Ae A u + Ae A v) / 2) := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (Ae A u + Ae A v) / 2)]
    exact mul_le_mul_of_nonneg_right b2 (by positivity)
  have e1 : |pd (Fe d ℓ) q (u - v) * pd (Ae A) p u / 2| ≤ 5 * |A0| * Ae A u := key _ u p b1
  have e2 : |pd (Fe d ℓ) p (u - v) * pd (Ae A) q v / 2| ≤ 5 * |A0| * Ae A v :=
    key _ v q (pd_Fe_bound hℓ hℓ1 q p (u - v)).1
  unfold Cx
  have := abs_add_le (-(pd (pd (Fe d ℓ) q) p (u - v)) * ((Ae A u + Ae A v) / 2) -
    pd (Fe d ℓ) q (u - v) * pd (Ae A) p u / 2) (pd (Fe d ℓ) p (u - v) * pd (Ae A) q v / 2)
  have h5 := abs_sub (-(pd (pd (Fe d ℓ) q) p (u - v)) * ((Ae A u + Ae A v) / 2))
    (pd (Fe d ℓ) q (u - v) * pd (Ae A) p u / 2)
  have e2' : |pd (Fe d ℓ) p (u - v) * (pd (Ae A) q v) / 2| ≤ 5 * |A0| * Ae A v := e2
  nlinarith [abs_nonneg A0]

theorem Eblk_bound (d : ℕ) (A0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ L : ℝ) (A : Torus d → ℝ), 0 < ℓ → ℓ ≤ 1 / 4 → 1 ≤ L →
      WeightBound d A A0 ℓ L → ∀ (u v : Eucl d) (p q : Fin d),
        |Eblk d ℓ A u v p q| ≤ C * ((A (liftE d u) + A (liftE d v)) / 2) := by
  refine ⟨((d : ℝ) + 1) * (90 + 20 * |A0|), by positivity, ?_⟩
  intro ℓ L A hℓ hℓ1 hL hW u v p q
  have hA := hW.1
  have hu := hW.pos u
  have hv := hW.pos v
  have hbar : 0 ≤ (Ae A u + Ae A v) / 2 := by positivity
  have hK := fun c c' => Cx_bound hℓ hℓ1 hL hW u v c c'
  simp only [Eblk, Cmix_eq hℓ hℓ1 hA]
  have hs : |∑ c, Cx (Fe d ℓ) (Ae A) u v c c| ≤ d * ((90 + 20 * |A0|) * ((Ae A u + Ae A v) / 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c, |Cx (Fe d ℓ) (Ae A) u v c c|
        ≤ ∑ _c : Fin d, (90 + 20 * |A0|) * ((Ae A u + Ae A v) / 2) :=
          Finset.sum_le_sum fun c _ => hK c c
      _ = _ := by simp
  have hite : |(if p = q then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  calc |(∑ c, Cx (Fe d ℓ) (Ae A) u v c c) * (if p = q then 1 else 0) -
        Cx (Fe d ℓ) (Ae A) u v q p|
      ≤ |(∑ c, Cx (Fe d ℓ) (Ae A) u v c c) * (if p = q then 1 else 0)| +
        |Cx (Fe d ℓ) (Ae A) u v q p| := abs_sub _ _
    _ ≤ d * ((90 + 20 * |A0|) * ((Ae A u + Ae A v) / 2)) +
        (90 + 20 * |A0|) * ((Ae A u + Ae A v) / 2) := by
      refine add_le_add ?_ (hK q p)
      rw [abs_mul]
      calc _ ≤ |∑ c, Cx (Fe d ℓ) (Ae A) u v c c| * 1 :=
            mul_le_mul_of_nonneg_left hite (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact hs
    _ = _ := by unfold Ae; ring

end

end UniformLSI.Lib.Mobile
