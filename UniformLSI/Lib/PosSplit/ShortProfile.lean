module

public import Mathlib
public import UniformLSI.Lib.PosSplit.ProfileComp

/-!
# (2.5): two-sided profile bounds and the singular limit of the short kernel
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ} {s a : ℝ} {p : ℕ} {R : ℝ} {ε : ℝ≥0} {x : Torus d}

theorem kappa_pos (ha : 0 < a) (hsd : s < d) : 0 < kappa d s a := by
  have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
  exact div_pos ha (Real.Gamma_pos_of_pos hα)

theorem V_pos (hx : ε ≠ 0 ∨ x ≠ 0) : 0 < torusDist x ^ 2 + (ε : ℝ) := by
  rcases hx with h | h
  · have : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h)
    nlinarith [sq_nonneg (torusDist x)]
  · have := torusDist_pos h
    have : 0 < torusDist x ^ 2 := by positivity
    have : (0 : ℝ) ≤ ε := ε.2
    linarith

theorem short_profile_aux (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 / 16 → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      ∀ x : Torus d, (ε ≠ 0 ∨ x ≠ 0) →
        c * profile s p R (Real.sqrt (torusDist x ^ 2 + ε)) ≤ shortKernel d s a p R ε x ∧
          shortKernel d s a p R ε x ≤ C * profile s p R (Real.sqrt (torusDist x ^ 2 + ε)) := by
  have hp0 : (0 : ℝ) < p := lt_trans (by linarith) hp
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  obtain ⟨c', C', hc', hC', hJ⟩ := Jint_comp_profile (p := p) hs hp1
  obtain ⟨c₁, C₁, hc₁, hC₁, hI⟩ := integral_comp (d := d) (p := p) hs hsd hp
  have hκ := kappa_pos (d := d) (s := s) ha hsd
  refine ⟨kappa d s a * c₁ * c', max (kappa d s a * C₁ * C') (kappa d s a * c₁ * c'),
    by positivity, le_max_right _ _, ?_⟩
  intro R hR hR16 ε hεR x hx
  have hV := V_pos (ε := ε) (x := x) hx
  have hx' : ¬ (ε = 0 ∧ x = 0) := fun h => by
    rcases hx with h' | h'
    · exact h' h.1
    · exact h' h.2
  rw [shortKernel_eq hx']
  obtain ⟨hl, hu⟩ := hI R ε x hR hR16 hεR hV
  obtain ⟨hJl, hJu⟩ := hJ R _ hR hV
  constructor
  · calc kappa d s a * c₁ * c' * profile s p R (Real.sqrt (torusDist x ^ 2 + ε))
        = kappa d s a * (c₁ * (c' * profile s p R (Real.sqrt (torusDist x ^ 2 + ε)))) := by ring
      _ ≤ kappa d s a * (c₁ * Jint s p R (torusDist x ^ 2 + ε)) := by gcongr
      _ ≤ _ := by gcongr
  · calc kappa d s a * ∫ u in Set.Ioi 0, shortIntegrand d s p R ε x u
        ≤ kappa d s a * (C₁ * Jint s p R (torusDist x ^ 2 + ε)) := by gcongr
      _ ≤ kappa d s a * (C₁ * (C' * profile s p R (Real.sqrt (torusDist x ^ 2 + ε)))) := by gcongr
      _ = kappa d s a * C₁ * C' * profile s p R (Real.sqrt (torusDist x ^ 2 + ε)) := by ring
      _ ≤ _ := by
        have hΦ : 0 ≤ profile s p R (Real.sqrt (torusDist x ^ 2 + ε)) := by
          have h0 := Jint_nonneg (s := s) (p := p) hR hV
          exact (mul_nonneg_iff_of_pos_left hC').mp (h0.trans hJu)
        gcongr
        exact le_max_left _ _

theorem continuous_torusDist : Continuous (fun x : Torus d => torusDist x) := by
  unfold torusDist
  exact Continuous.sqrt (continuous_finsetSum _ fun j _ =>
    ((continuous_norm.comp (continuous_apply j)).pow 2))

theorem tendsto_profile_zero (hs : 0 ≤ s) (hp1 : 1 ≤ p) (hR : 0 < R) :
    Tendsto (fun V : ℝ => profile s p R (Real.sqrt V)) (𝓝[>] 0) atTop := by
  have hR2 : 0 < R ^ 2 := by positivity
  rcases hs.lt_or_eq with hs' | hs'
  · have h1 : Tendsto (fun V : ℝ => V ^ (-(s / 2))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR2] with V hV
    rw [profile_pos_eq hs' hR hV.1, wbar_eq_one_of_le hV.1 hV.2.le, mul_one]
    congr 1; ring
  · subst hs'
    have h1 : Tendsto (fun V : ℝ => R ^ 2 * V⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hR2
    have h2 : Tendsto (fun V : ℝ => (R ^ 2 * V⁻¹) ^ p) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by omega)).comp h1
    have h3 : Tendsto (fun V : ℝ => 1 + (R ^ 2 * V⁻¹) ^ p) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_left _ _ h2
    have h4 := Real.tendsto_log_atTop.comp h3
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with V hV
    rw [Function.comp_apply, profile_zero_eq (by norm_num) hV, div_eq_mul_inv]

theorem short_singular_aux (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (hp : ((d : ℝ) - s) / 2 < p) (hR : 0 < R) :
    Tendsto (shortKernel d s a p R 0) (𝓝[≠] (0 : Torus d)) atTop := by
  have hp0 : (0 : ℝ) < p := lt_trans (by linarith) hp
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  obtain ⟨c', C', hc', hC', hJ⟩ := Jint_comp_profile (p := p) hs hp1
  obtain ⟨c₁, hc₁, hlow⟩ := short_lower (d := d) (p := p) hs hsd hp
  have hκ := kappa_pos (d := d) (s := s) ha hsd
  have hC0 : 0 < kappa d s a * c₁ * c' := by positivity
  have hr : Tendsto (fun x : Torus d => torusDist x ^ 2) (𝓝[≠] (0 : Torus d)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : Torus d => torusDist x ^ 2) :=
        (continuous_torusDist (d := d)).pow 2
      have h := hc.tendsto (0 : Torus d)
      have h0 : torusDist (0 : Torus d) ^ 2 = 0 := by
        rw [(torusDist_eq_zero_iff _).mpr rfl]; norm_num
      rw [h0] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have := torusDist_pos hx
      show 0 < torusDist x ^ 2
      positivity
  have hg := (tendsto_profile_zero hs hp1 hR).comp hr
  refine tendsto_atTop_mono' _ ?_ (hg.const_mul_atTop hC0)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  have hx' : ¬ ((0 : ℝ≥0) = 0 ∧ x = 0) := fun h => hx0 h.2
  have hV : 0 < torusDist x ^ 2 + ((0 : ℝ≥0) : ℝ) := V_pos (Or.inr hx0)
  have e : torusDist x ^ 2 + ((0 : ℝ≥0) : ℝ) = torusDist x ^ 2 := by simp
  have hl := hlow R 0 x hR (by simp) (by simp; positivity) hV
  rw [e] at hl hV
  obtain ⟨hJl, -⟩ := hJ R _ hR hV
  rw [shortKernel_eq hx']
  show kappa d s a * c₁ * c' * profile s p R (Real.sqrt (torusDist x ^ 2)) ≤ _
  calc kappa d s a * c₁ * c' * profile s p R (Real.sqrt (torusDist x ^ 2))
      = kappa d s a * (c₁ * (c' * profile s p R (Real.sqrt (torusDist x ^ 2)))) := by ring
    _ ≤ kappa d s a * (c₁ * Jint s p R (torusDist x ^ 2)) := by gcongr
    _ ≤ _ := by gcongr

end

end UniformLSI.Lib.PosSplit
