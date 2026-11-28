import RieszPoincare.Providers.EuclidIBP.GibbsDensity

/-!
# The flat pair factor is `C^n` for every `n`

`flatPow a q p u = u^p exp(-a u^{-q})` for `u > 0`, `0` for `u ≤ 0`, satisfies
`(flatPow p)' = p flatPow (p-1) + a q flatPow (p-q-1)`, so by induction every `flatPow p`
(in particular `flatProfile = flatPow 0`) is `C^n` for all `n : ℕ`.
-/

open Filter Topology Set

namespace RieszPoincare.EuclidIBP

/-- `u ↦ u^p exp(-a u^{-q})` on `u > 0`, extended by `0`. -/
noncomputable def flatPow (a q p : ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else u ^ p * Real.exp (-a * u ^ (-q))

lemma tendsto_flatPow_right {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (p : ℝ) :
    Tendsto (fun u : ℝ => u ^ p * Real.exp (-a * u ^ (-q))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ (-q)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p / q) a ha).comp h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hu.le]
  have : -q * (-p / q) = p := by field_simp
  rw [this]

lemma continuousAt_flatPow_zero {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (p : ℝ) :
    ContinuousAt (flatPow a q p) 0 := by
  rw [ContinuousAt, ← nhdsLE_sup_nhdsGT]
  have h0 : flatPow a q p 0 = 0 := by simp [flatPow]
  rw [h0]
  refine Tendsto.sup ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ 0)
    simp [flatPow, hu]
  · refine (tendsto_flatPow_right ha hq p).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp [flatPow, not_le.mpr hu]

lemma continuous_flatPow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (p : ℝ) :
    Continuous (flatPow a q p) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : flatPow a q p =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with u (hu : u < 0)
      simp [flatPow, hu.le]
    exact continuousAt_const.congr hev.symm
  · exact continuousAt_flatPow_zero ha hq p
  · have hev : flatPow a q p =ᶠ[𝓝 x] fun u => u ^ p * Real.exp (-a * u ^ (-q)) := by
      filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
      simp [flatPow, not_le.mpr hu]
    refine ContinuousAt.congr ?_ hev.symm
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).mul
      ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne'))).rexp)

lemma hasDerivAt_flatPow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (p x : ℝ) :
    HasDerivAt (flatPow a q p)
      (p * flatPow a q (p - 1) x + a * q * flatPow a q (p - q - 1) x) x := by
  have hne : ∀ y ≠ (0 : ℝ), HasDerivAt (flatPow a q p)
      (p * flatPow a q (p - 1) y + a * q * flatPow a q (p - q - 1) y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hev : flatPow a q p =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with u (hu : u < 0)
        simp [flatPow, hu.le]
      have : p * flatPow a q (p - 1) y + a * q * flatPow a q (p - q - 1) y = 0 := by
        simp [flatPow, hy.le]
      rw [this]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : flatPow a q p =ᶠ[𝓝 y] fun u => u ^ p * Real.exp (-a * u ^ (-q)) := by
        filter_upwards [Ioi_mem_nhds hy] with u (hu : 0 < u)
        simp [flatPow, not_le.mpr hu]
      have hpow : y ^ (p - q - 1) = y ^ p * y ^ (-q - 1) := by
        rw [← Real.rpow_add hy]; ring_nf
      have : p * flatPow a q (p - 1) y + a * q * flatPow a q (p - q - 1) y =
          p * y ^ (p - 1) * Real.exp (-a * y ^ (-q)) +
            y ^ p * (Real.exp (-a * y ^ (-q)) * (-a * (-q * y ^ (-q - 1)))) := by
        simp only [flatPow, not_le.mpr hy, if_false, hpow]
        ring
      rw [this]
      have h1 : HasDerivAt (fun u : ℝ => u ^ p) (p * y ^ (p - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy.ne')
      have h2 : HasDerivAt (fun u : ℝ => u ^ (-q)) (-q * y ^ (-q - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy.ne')
      exact (h1.mul ((h2.const_mul (-a)).exp)).congr_of_eventuallyEq hev
  rcases ne_or_eq x 0 with hx | rfl
  · exact hne x hx
  refine hasDerivAt_of_hasDerivAt_of_ne hne (continuousAt_flatPow_zero ha hq p) ?_
  exact (continuousAt_const.mul (continuousAt_flatPow_zero ha hq _)).add
    (continuousAt_const.mul (continuousAt_flatPow_zero ha hq _))

theorem contDiff_flatPow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∀ (n : ℕ) (p : ℝ), ContDiff ℝ n (flatPow a q p)
  | 0, p => contDiff_zero.mpr (continuous_flatPow ha hq p)
  | n + 1, p => by
    have hd : deriv (flatPow a q p) = fun x =>
        p * flatPow a q (p - 1) x + a * q * flatPow a q (p - q - 1) x :=
      funext fun x => (hasDerivAt_flatPow ha hq p x).deriv
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_flatPow ha hq p x).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact (contDiff_const.mul (contDiff_flatPow ha hq n _)).add
      (contDiff_const.mul (contDiff_flatPow ha hq n _))

lemma flatProfile_eq_flatPow (a q : ℝ) : flatProfile a q = flatPow a q 0 := by
  funext u; simp [flatProfile, flatPow]

theorem contDiff_flatProfile_nat {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (n : ℕ) :
    ContDiff ℝ n (flatProfile a q) := by
  rw [flatProfile_eq_flatPow]; exact contDiff_flatPow ha hq n 0

theorem contDiff_flatPairFactor_nat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℕ) :
    ContDiff ℝ n (flatPairFactor (E := E) a s) :=
  (contDiff_flatProfile_nat ha (by linarith) n).comp (contDiff_norm_sq ℝ)

variable {d N : ℕ}

lemma contDiff_flatWeight_nat {s coupling : ℝ} (hs : 0 < s) (hc : 0 < coupling) (hN : 0 < N)
    (n : ℕ) : ContDiff ℝ n (flatWeight d N s coupling) := by
  have ha : 0 < coupling / N / s := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  unfold flatWeight
  refine contDiff_prod fun i _ => contDiff_prod fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
    exact (contDiff_flatPairFactor_nat ha hs n).comp
      ((posCLM d N i).contDiff.sub (posCLM d N j).contDiff)
  · simp only [hij, if_false]
    exact contDiff_const

lemma interactionWeight_eq_cases_nat {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    (hN : 0 < N) (n : ℕ) :
    ∃ W : ParticleConfig d N → ℝ, ContDiff ℝ n W ∧
      ∀ X, InteractionWeight s coupling 0 X = W X := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    exact ⟨fun _ => 1, contDiff_const, fun X => by simp [InteractionWeight]⟩
  · exact ⟨_, contDiff_flatWeight_nat hs hpos hN n, interactionWeight_eq_flatWeight hpos⟩

end RieszPoincare.EuclidIBP
