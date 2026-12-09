module

public import Mathlib
public import UniformLSI.Lib.PosSplit.ShortUpper

/-!
# Lower bound for the short kernel

`S_{R,ε}(x) ≳ J(V)` with `V = r² + ε`: for `t ≥ V`, `p_{t+ε}(x) ≳ t^{-d/2}` and `w_R ≳ w̄_R`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ} {s : ℝ} {p : ℕ} {R V : ℝ} {ε : ℝ≥0} {x : Torus d}

/-- the Gaussian lower-bound constant. -/
def cLower (d : ℕ) : ℝ :=
  (4 * Real.pi) ^ (-((d : ℝ) / 2)) * 2 ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / 4))

theorem cLower_pos (d : ℕ) : 0 < cLower d := by
  unfold cLower
  positivity

theorem hk_lower_of_ge (hV : V = torusDist x ^ 2 + ε) (hVpos : 0 < V) {t : ℝ} (htV : V ≤ t) :
    cLower d * t ^ (-((d : ℝ) / 2)) ≤ hk d (t + ε) x := by
  have ht : 0 < t := lt_of_lt_of_le hVpos htV
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  have hεV : (ε : ℝ) ≤ V := by rw [hV]; nlinarith [sq_nonneg (torusDist x)]
  have hτ : 0 < t + ε := by positivity
  have hlow := hk_lower hτ x
  have hτ2 : t + ε ≤ 2 * t := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (2 * t) ^ (-((d : ℝ) / 2)) ≤ (t + ε) ^ (-((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos hτ hτ2 (by linarith)
  have h2 : Real.exp (-(1 / 4)) ≤ Real.exp (-(torusDist x ^ 2 / (4 * (t + ε)))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : torusDist x ^ 2 ≤ V := by rw [hV]; linarith
    nlinarith
  have h3 : (2 * t) ^ (-((d : ℝ) / 2)) = 2 ^ (-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2)) :=
    Real.mul_rpow (by norm_num) ht.le
  have hc1 : 0 < (4 * Real.pi) ^ (-((d : ℝ) / 2)) := by positivity
  have hc2 : 0 < (2 : ℝ) ^ (-((d : ℝ) / 2)) := by positivity
  have hc3 : 0 < t ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos ht _
  calc cLower d * t ^ (-((d : ℝ) / 2))
      = (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (2 * t) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / 4)) := by
        rw [cLower, h3]; ring
    _ ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (t + ε) ^ (-((d : ℝ) / 2)) *
          Real.exp (-(torusDist x ^ 2 / (4 * (t + ε)))) := by
        gcongr
    _ ≤ hk d (t + ε) x := hlow

theorem integrand_ge (hR : 0 < R) (hV : V = torusDist x ^ 2 + ε) (hVpos : 0 < V) {t : ℝ}
    (htV : V ≤ t) :
    (cLower d * (1 - Real.exp (-1)) ^ p) * (t ^ (-s / 2 - 1) * wbar p R t) ≤
      shortIntegrand d s p R ε x t := by
  have ht : 0 < t := lt_of_lt_of_le hVpos htV
  have hkb := hk_lower_of_ge (d := d) (ε := ε) hV hVpos htV
  have hw := wbar_le_wR (p := p) hR ht
  have hwb := wbar_nonneg (p := p) hR ht
  have htβ : 0 < t ^ (((d : ℝ) - s) / 2 - 1) := Real.rpow_pos_of_pos ht _
  have hexpo : t ^ (-s / 2 - 1) = t ^ (((d : ℝ) - s) / 2 - 1) * t ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hcp : 0 ≤ (1 - Real.exp (-1)) ^ p := pow_nonneg (one_sub_exp_nonneg (by norm_num)) _
  have hcL := cLower_pos d
  have hkn : 0 ≤ cLower d * t ^ (-((d : ℝ) / 2)) := by
    have := Real.rpow_pos_of_pos ht (-((d : ℝ) / 2)); positivity
  unfold shortIntegrand
  calc (cLower d * (1 - Real.exp (-1)) ^ p) * (t ^ (-s / 2 - 1) * wbar p R t)
      = t ^ (((d : ℝ) - s) / 2 - 1) * ((1 - Real.exp (-1)) ^ p * wbar p R t) *
          (cLower d * t ^ (-((d : ℝ) / 2))) := by rw [hexpo]; ring
    _ ≤ t ^ (((d : ℝ) - s) / 2 - 1) * wR p R t * hk d (t + ε) x :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw htβ.le) hkb hkn (mul_nonneg htβ.le (wR_nonneg ht))

/-- the lower bound for the time integral: `J(V) ≲ ∫ f`. -/
theorem short_lower (hs : 0 ≤ s) (hsd : s < d) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : ℝ) (ε : ℝ≥0) (x : Torus d), 0 < R → (ε : ℝ) ≤ 1 →
      (ε : ℝ) ≤ R ^ 2 → 0 < torusDist x ^ 2 + ε →
      c * Jint s p R (torusDist x ^ 2 + ε) ≤ ∫ t in Set.Ioi 0, shortIntegrand d s p R ε x t := by
  have hp0 : (0 : ℝ) < p := lt_trans (by linarith) hp
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  obtain ⟨C, hC, hup⟩ := short_upper (d := d) (p := p) hs hsd hp
  have hcL := cLower_pos d
  have hcp : 0 < (1 - Real.exp (-1)) ^ p :=
    pow_pos (by have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith) _
  refine ⟨cLower d * (1 - Real.exp (-1)) ^ p, by positivity, ?_⟩
  intro R ε x hR hε1 hεR hVpos
  set V : ℝ := torusDist x ^ 2 + ε with hV
  obtain ⟨hint, -⟩ := hup R ε x hR hε1 hεR hVpos
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ shortIntegrand d s p R ε x t :=
    fun t ht => shortIntegrand_nonneg ht
  have h1 : ∫ t in Set.Ioi V, shortIntegrand d s p R ε x t ≤
      ∫ t in Set.Ioi 0, shortIntegrand d s p R ε x t := by
    refine setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Set.Ioi_subset_Ioi hVpos.le).eventuallyLE
  refine le_trans ?_ h1
  unfold Jint
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_Jint hs hp1 hR hVpos).const_mul _)
    (hint.mono_set (Set.Ioi_subset_Ioi hVpos.le)) measurableSet_Ioi fun t ht => ?_
  exact integrand_ge hR hV hVpos (le_of_lt ht)

end

end UniformLSI.Lib.PosSplit
