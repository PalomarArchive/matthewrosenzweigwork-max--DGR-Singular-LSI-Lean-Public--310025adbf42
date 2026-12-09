module

public import Mathlib
public import UniformLSI.Lib.Core.Surrogate
public import UniformLSI.Lib.Port.FourierUniqueness

/-!
# Cutoff profiles in the surrogate variable `t = S ≈ |x|²`

`prof M a t = M⁻¹ ∑_{m<M} ψ(4^m t / a)` with `ψ(u) = smoothTransition (u - 1)` (`ψ = 0` on
`u ≤ 1`, `ψ = 1` on `u ≥ 2`).

* `M = 1` is the **radial cutoff** at scale `√a` (vanishes on `S ≤ a`, one on `S ≥ 2a`,
  derivative `O(1/√a)` in `x`), used for `d > 2`;
* `a = 1`, `M → ∞` is the smoothed **log cutoff** `≈ log_4(S/4^{-M})/M`
  (a smoothed staircase of `log(r/δ²)/log(1/δ)` with `δ = 2^{-M}`), used for `d = 2`.

The transition shells of the `M` summands are disjoint, which gives the energy density bound
`(prof')² t ≤ M⁻² ∑_m 2K² (4^m/a) 1[4^m t/a ≤ 2]`.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ContDiff

namespace UniformLSI.Lib.Core

open UniformLSI

/-- The derivative of the smooth transition. -/
noncomputable def sd (x : ℝ) : ℝ := deriv Real.smoothTransition x

theorem differentiable_smoothTransition : Differentiable ℝ Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)

theorem continuous_sd : Continuous sd :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)

theorem mem_Icc_of_sd_ne_zero {x : ℝ} (hx : sd x ≠ 0) : x ∈ Set.Icc (0 : ℝ) 1 := by
  by_contra hc
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
  apply hx
  rcases hc with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    simp [sd, this.deriv_eq]
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds h).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
    simp [sd, this.deriv_eq]

theorem exists_sd_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |sd x| ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_sd.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : sd x = 0
  · rw [hx, abs_zero]; exact le_max_right _ _
  · exact (hC x (mem_Icc_of_sd_ne_zero hx)).trans (le_max_left _ _)

/-- The single transition `ψ(u) = smoothTransition (u - 1)`. -/
noncomputable def psiS (u : ℝ) : ℝ := Real.smoothTransition (u - 1)

/-- The scales `A_m = 4^m / a`. -/
noncomputable def scl (a : ℝ) (m : ℕ) : ℝ := (4 : ℝ) ^ m / a

theorem scl_pos {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < scl a m := by unfold scl; positivity

/-- The cutoff profile. -/
noncomputable def prof (M : ℕ) (a t : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, psiS (scl a m * t)

/-- Its derivative. -/
noncomputable def profD (M : ℕ) (a t : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, scl a m * sd (scl a m * t - 1)

theorem contDiff_prof (M : ℕ) (a : ℝ) : ContDiff ℝ ∞ (prof M a) := by
  unfold prof psiS
  refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem hasDerivAt_prof (M : ℕ) (a t : ℝ) : HasDerivAt (prof M a) (profD M a t) t := by
  unfold prof profD psiS
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun m _ => ?_)
  have h1 : HasDerivAt (fun t => scl a m * t - 1) (scl a m) t := by
    simpa using ((hasDerivAt_id t).const_mul (scl a m)).sub_const 1
  have h2 := (differentiable_smoothTransition (scl a m * t - 1)).hasDerivAt.comp t h1
  rw [mul_comm] at h2
  exact h2

theorem prof_nonneg (M : ℕ) (a t : ℝ) : 0 ≤ prof M a t := by
  unfold prof psiS
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ => Real.smoothTransition.nonneg _)

theorem prof_le_one {M : ℕ} (hM : 1 ≤ M) (a t : ℝ) : prof M a t ≤ 1 := by
  unfold prof psiS
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : ∑ m ∈ Finset.range M, Real.smoothTransition (scl a m * t - 1) ≤ M := by
    calc ∑ m ∈ Finset.range M, Real.smoothTransition (scl a m * t - 1)
        ≤ ∑ m ∈ Finset.range M, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => Real.smoothTransition.le_one _
      _ = M := by simp
  calc (M : ℝ)⁻¹ * _ ≤ (M : ℝ)⁻¹ * M := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := inv_mul_cancel₀ hMpos.ne'

/-- The profile vanishes on `t ≤ a / 4^M`. -/
theorem prof_eq_zero {M : ℕ} {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ≤ a / 4 ^ M) :
    prof M a t = 0 := by
  unfold prof psiS
  rw [Finset.sum_eq_zero fun m hm => ?_, mul_zero]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hm' : m < M := Finset.mem_range.1 hm
  have h4 : (4 : ℝ) ^ m ≤ 4 ^ M := pow_le_pow_right₀ (by norm_num) hm'.le
  have hA := scl_pos ha m
  have : scl a m * t ≤ scl a m * (a / 4 ^ M) := mul_le_mul_of_nonneg_left ht hA.le
  have h5 : scl a m * (a / 4 ^ M) = 4 ^ m / 4 ^ M := by
    unfold scl; field_simp
  have h6 : (4 : ℝ) ^ m / 4 ^ M ≤ 1 := div_le_one_of_le₀ h4 (by positivity)
  linarith

/-- Square of a sum of pairwise-orthogonal terms. -/
theorem sq_sum_of_pairwise {s : Finset ℕ} {b : ℕ → ℝ}
    (h : ∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → b m * b m' = 0) :
    (∑ m ∈ s, b m) ^ 2 = ∑ m ∈ s, b m ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single m (fun m' hm' hne => h m hm m' hm' (Ne.symm hne))
    (fun h' => absurd hm h'), sq]

theorem scl_succ_le {a : ℝ} (ha : 0 < a) {m m' : ℕ} (hmm : m < m') :
    4 * scl a m ≤ scl a m' := by
  unfold scl
  have : (4 : ℝ) ^ (m + 1) ≤ 4 ^ m' := pow_le_pow_right₀ (by norm_num) hmm
  rw [pow_succ] at this
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

/-- The transition shells are disjoint. -/
theorem sd_mul_sd_eq_zero {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) {m m' : ℕ}
    (hne : m ≠ m') :
    (scl a m * sd (scl a m * t - 1)) * (scl a m' * sd (scl a m' * t - 1)) = 0 := by
  by_contra hc
  have h1 : sd (scl a m * t - 1) ≠ 0 := fun h => hc (by rw [h]; ring)
  have h2 : sd (scl a m' * t - 1) ≠ 0 := fun h => hc (by rw [h]; ring)
  have i1 := mem_Icc_of_sd_ne_zero h1
  have i2 := mem_Icc_of_sd_ne_zero h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := mul_le_mul_of_nonneg_right (scl_succ_le ha hlt) ht
    linarith [i1.1, i2.2]
  · have := mul_le_mul_of_nonneg_right (scl_succ_le ha hlt) ht
    linarith [i1.2, i2.1]

/-- **Energy density bound** for the profile. -/
theorem profD_sq_mul_le {K : ℝ} (hK : ∀ x, |sd x| ≤ K) (M : ℕ) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) :
    profD M a t ^ 2 * t ≤ ((M : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.range M, 2 * K ^ 2 * scl a m * (if scl a m * t ≤ 2 then 1 else 0) := by
  unfold profD
  rw [mul_pow, sq_sum_of_pairwise (fun m _ m' _ hne => sd_mul_sd_eq_zero ha ht hne),
    inv_pow, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
  have hA := scl_pos ha m
  by_cases h0 : sd (scl a m * t - 1) = 0
  · rw [h0, mul_zero, zero_pow two_ne_zero, zero_mul]
    split_ifs <;> positivity
  · have hI := mem_Icc_of_sd_ne_zero h0
    have hle : scl a m * t ≤ 2 := by linarith [hI.2]
    simp only [hle, ↓reduceIte, mul_one]
    have hsd : sd (scl a m * t - 1) ^ 2 ≤ K ^ 2 := by
      have := hK (scl a m * t - 1)
      exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    have hAt : 0 ≤ scl a m * t := mul_nonneg hA.le ht
    calc (scl a m * sd (scl a m * t - 1)) ^ 2 * t
        = scl a m * sd (scl a m * t - 1) ^ 2 * (scl a m * t) := by ring
      _ ≤ scl a m * K ^ 2 * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsd hA.le) hle hAt
          positivity
      _ = 2 * K ^ 2 * scl a m := by ring

/-- **Torus energy bound** for the profile composed with the surrogate. -/
theorem integral_profD_sTor_le {d : ℕ} {K : ℝ} (hK : ∀ x, |sd x| ≤ K) (M : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∫ x, profD M a (sTor x) ^ 2 * sTor x ∂torusHaar d ≤ ((M : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.range M, 2 * K ^ 2 * scl a m * √(2 / scl a m) ^ d := by
  have hmeas : ∀ m, MeasurableSet {x : Torus d | scl a m * sTor x ≤ 2} := fun m =>
    (isClosed_le (continuous_const.mul continuous_sTor) continuous_const).measurableSet
  have hint : ∀ m, Integrable (fun x : Torus d => 2 * K ^ 2 * scl a m *
      Set.indicator {x | scl a m * sTor x ≤ 2} (fun _ => (1 : ℝ)) x) (torusHaar d) := fun m =>
    ((integrable_const (1 : ℝ)).indicator (hmeas m)).const_mul _
  have hGi : Integrable (fun x : Torus d => ((M : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range M,
      2 * K ^ 2 * scl a m * Set.indicator {x | scl a m * sTor x ≤ 2} (fun _ => (1 : ℝ)) x)
      (torusHaar d) :=
    Integrable.const_mul (integrable_finsetSum _ fun m _ => hint m) _
  have h1 : ∫ x, profD M a (sTor x) ^ 2 * sTor x ∂torusHaar d ≤
      ∫ x, ((M : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range M,
        2 * K ^ 2 * scl a m * Set.indicator {x | scl a m * sTor x ≤ 2} (fun _ => (1 : ℝ)) x
        ∂torusHaar d := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hGi (ae_of_all _ fun x => ?_)
    · exact mul_nonneg (sq_nonneg _) (sTor_nonneg x)
    · refine (profD_sq_mul_le hK M ha (sTor_nonneg x)).trans (le_of_eq ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have h2 : ∫ x, ((M : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range M,
        2 * K ^ 2 * scl a m * Set.indicator {x | scl a m * sTor x ≤ 2} (fun _ => (1 : ℝ)) x
        ∂torusHaar d = ((M : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range M,
      2 * K ^ 2 * scl a m * (torusHaar d {x | scl a m * sTor x ≤ 2}).toReal := by
    rw [integral_const_mul, integral_finsetSum _ fun m _ => hint m]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_indicator_const _ (hmeas m), smul_eq_mul, mul_one,
      measureReal_def]
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity))
  have hA := scl_pos ha m
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hset : {x : Torus d | scl a m * sTor x ≤ 2} = {x | sTor x ≤ 2 / scl a m} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [le_div_iff₀ hA, mul_comm]
  rw [hset]
  exact torusHaar_sTor_le_real _

theorem term_eq {K A : ℝ} (hA : 0 < A) {d : ℕ} (hd : 2 ≤ d) :
    2 * K ^ 2 * A * √(2 / A) ^ d = 4 * K ^ 2 * √(2 / A) ^ (d - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left, pow_add, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Number of summands: `M = n + 1` for `d = 2`, `M = 1` otherwise. -/
def Mseq (d n : ℕ) : ℕ := if d = 2 then n + 1 else 1

/-- Base scale: `a = 1` for `d = 2`, `a = 1/(n+1)` otherwise. -/
noncomputable def aseq (d n : ℕ) : ℝ := if d = 2 then 1 else 1 / ((n : ℝ) + 1)

theorem one_le_Mseq (d n : ℕ) : 1 ≤ Mseq d n := by
  unfold Mseq; split_ifs <;> omega

theorem aseq_pos (d n : ℕ) : 0 < aseq d n := by
  unfold aseq; split_ifs <;> positivity

/-- The energy bound tends to zero (log cutoff for `d = 2`, radial cutoff for `d > 2`). -/
theorem tendsto_energyBound {d : ℕ} (hd : 2 ≤ d) (K : ℝ) :
    Tendsto (fun n : ℕ => ((Mseq d n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range (Mseq d n),
      2 * K ^ 2 * scl (aseq d n) m * √(2 / scl (aseq d n) m) ^ d) atTop (𝓝 0) := by
  have hrw : ∀ n : ℕ, ((Mseq d n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range (Mseq d n),
      2 * K ^ 2 * scl (aseq d n) m * √(2 / scl (aseq d n) m) ^ d =
      ((Mseq d n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range (Mseq d n),
      4 * K ^ 2 * √(2 / scl (aseq d n) m) ^ (d - 2) := fun n => by
    congr 1
    exact Finset.sum_congr rfl fun m _ => term_eq (scl_pos (aseq_pos d n) m) hd
  simp_rw [hrw]
  by_cases h2 : d = 2
  · subst h2
    simp only [Mseq, aseq, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ) * (4 * K ^ 2)) =
        4 * K ^ 2 * (1 / ((n : ℝ) + 1)) := fun n => by
      push_cast; field_simp
    simp_rw [this]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (4 * K ^ 2)
    rwa [mul_zero] at h
  · have hd3 : d - 2 ≠ 0 := by omega
    simp only [Mseq, aseq, h2, ↓reduceIte, Nat.cast_one, one_pow, inv_one, one_mul,
      Finset.range_one, Finset.sum_singleton]
    have hs : ∀ n : ℕ, scl (1 / ((n : ℝ) + 1)) 0 = (n : ℝ) + 1 := fun n => by
      unfold scl; field_simp
    simp_rw [hs]
    have ht : Tendsto (fun n : ℕ => √(2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 2).sqrt
      rw [mul_zero, Real.sqrt_zero] at h0
      refine h0.congr fun n => ?_
      rw [mul_one_div]
    have := (ht.pow (d - 2)).const_mul (4 * K ^ 2)
    rwa [zero_pow hd3, mul_zero] at this

/-- Pointwise convergence of the profiles to `1` on `t > 0`. -/
theorem tendsto_prof_one (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => prof (Mseq d n) (aseq d n) t) atTop (𝓝 1) := by
  by_cases h2 : d = 2
  · subst h2
    simp only [Mseq, aseq, ↓reduceIte]
    obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (2 / t) (by norm_num : (1 : ℝ) < 4)
    have hlow : ∀ n : ℕ, m0 ≤ n + 1 →
        1 - (m0 : ℝ) / ((n : ℝ) + 1) ≤ prof (n + 1) 1 t := by
      intro n hn
      unfold prof
      have hsub : Finset.Ico m0 (n + 1) ⊆ Finset.range (n + 1) := by
        intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
      have hge : ((n + 1 - m0 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.range (n + 1), psiS (scl 1 m * t) := by
        calc ((n + 1 - m0 : ℕ) : ℝ) = ∑ m ∈ Finset.Ico m0 (n + 1), (1 : ℝ) := by simp
          _ = ∑ m ∈ Finset.Ico m0 (n + 1), psiS (scl 1 m * t) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm' : m0 ≤ m := (Finset.mem_Ico.1 hm).1
            symm
            unfold psiS
            refine Real.smoothTransition.one_of_one_le ?_
            have h4 : (4 : ℝ) ^ m0 ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm'
            have : 2 / t < 4 ^ m := hm0.trans_le h4
            rw [div_lt_iff₀ ht] at this
            unfold scl
            rw [div_one]
            linarith
          _ ≤ ∑ m ∈ Finset.range (n + 1), psiS (scl 1 m * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
              Real.smoothTransition.nonneg _
      rw [Nat.cast_sub hn] at hge
      push_cast at hge ⊢
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc 1 - (m0 : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) - m0) := by
            field_simp
        _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ m ∈ Finset.range (n + 1), psiS (scl 1 m * t) :=
            mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hpos.le)
    have hlim : Tendsto (fun n : ℕ => 1 - (m0 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (m0 : ℝ)).const_sub 1
      rw [mul_zero, sub_zero] at h
      refine h.congr fun n => ?_
      rw [mul_one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop m0] with n hn
      exact hlow n (by omega)
    · exact Eventually.of_forall fun n => prof_le_one (by omega) 1 t
  · simp only [Mseq, aseq, h2, ↓reduceIte]
    have hev : ∀ᶠ n : ℕ in atTop, prof 1 (1 / ((n : ℝ) + 1)) t = 1 := by
      obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / t)
      filter_upwards [eventually_ge_atTop n0] with n hn
      unfold prof psiS scl
      simp only [Nat.cast_one, inv_one, one_mul, Finset.range_one, Finset.sum_singleton,
        pow_zero]
      refine Real.smoothTransition.one_of_one_le ?_
      have hn' : (2 / t : ℝ) < (n : ℝ) + 1 := by
        have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ ht] at hn'
      rw [one_div_one_div]
      linarith
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)

end UniformLSI.Lib.Core
