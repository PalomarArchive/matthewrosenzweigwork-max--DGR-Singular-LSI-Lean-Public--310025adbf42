module

public import RieszPoincare.Providers.TorusCrs.PeriodicRieszLocalExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Flatness of the periodic Riesz pair factor at collisions (`sec:pair#collision-cutoff`)

`flatPow a q p u = u^p exp(-a u^{-q})` (`u > 0`), `0` (`u ≤ 0`) is `C^n` for all `n`
(`(flatPow p)' = p flatPow (p-1) + a q flatPow (p-q-1)`).

For the periodic Riesz kernel `g = RieszKernel d s a 0` and `θ ≥ 0`, the torus pair factor
`pairFactorT g θ z = exp(-θ g z)` for `z ≠ 0`, `= 0` at `z = 0` when `θ ≠ 0`, lifted to `ℝ^d`,
is `C^n` for every `n`: off the lattice `g ∘ lift` is smooth (`RieszZeroCutoffSmooth`); near a
lattice point, by periodicity and the local expansion `g ∘ lift = c‖y‖^{-s} + R`, it equals
`flatPow (θc) (s/2) 0 (‖y‖²) · exp(-θ R y)`.
-/

open Filter Topology Set
open scoped ContDiff

namespace RieszPoincare.Providers.TorusIBP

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

/-- The torus pair factor: `exp(-θ g z)`, except `0` at the collision `z = 0` when `θ ≠ 0`. -/
noncomputable def pairFactorT {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ) (θ : ℝ)
    (z : UnitAddTorus (Fin d)) : ℝ :=
  if θ ≠ 0 ∧ z = 0 then 0 else Real.exp (-θ * g z)

lemma pairFactorT_nonneg {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ) (θ : ℝ) (z) :
    0 ≤ pairFactorT g θ z := by
  unfold pairFactorT; split_ifs <;> positivity

lemma pairFactorT_of_ne {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ) (θ : ℝ) {z} (hz : z ≠ 0) :
    pairFactorT g θ z = Real.exp (-θ * g z) := by
  simp [pairFactorT, hz]

lemma pairFactorT_zero_coupling {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ) (z) :
    pairFactorT g 0 z = 1 := by
  simp [pairFactorT]

lemma pairFactorT_half_sq {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ) (θ : ℝ) (z) :
    pairFactorT g (θ / 2) z ^ 2 = pairFactorT g θ z := by
  unfold pairFactorT
  by_cases hθ : θ = 0
  · subst hθ; simp
  · have h2 : θ / 2 ≠ 0 := by positivity
    by_cases hz : z = 0
    · simp [hθ, h2, hz]
    · simp only [hz, and_false, if_false]
      rw [sq, ← Real.exp_add]; ring_nf

lemma torusLift_sub {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    TorusLift d (y - z) = TorusLift d y - TorusLift d z := by
  funext j
  simp [TorusLift, AddCircle.coe_sub]

lemma torusLift_add {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    TorusLift d (y + z) = TorusLift d y + TorusLift d z := by
  funext j
  simp [TorusLift, AddCircle.coe_add]

lemma torusLift_zero (d : ℕ) : TorusLift d 0 = 0 := by
  funext j; simp [TorusLift]

/-- **Flatness / collision cutoff** (`sec:pair#collision-cutoff`, proof-route deviation):
the lifted periodic Riesz pair factor is `C^n` on `ℝ^d` for every `n`, including across the
lattice (collision) points. -/
theorem contDiff_pairFactorT_lift {d : ℕ} (hd : 2 ≤ d) {s a θ : ℝ} (hs : 0 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) (hθ : 0 ≤ θ) (n : ℕ) :
    ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin d) =>
      pairFactorT (RieszKernel d s a 0) θ (TorusLift d y)) := by
  set F := fun y : EuclideanSpace ℝ (Fin d) =>
    pairFactorT (RieszKernel d s a 0) θ (TorusLift d y) with hFdef
  rcases hθ.eq_or_lt with h0 | hpos
  · subst h0
    simp only [hFdef, pairFactorT_zero_coupling]
    exact contDiff_const
  have hθ0 : θ ≠ 0 := hpos.ne'
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := RieszPoincare.Providers.TorusCrs.nat_le_inf n
  -- behaviour near the origin
  have h0 : ContDiffAt ℝ n F 0 := by
    obtain ⟨c, hc, R, hR, hEq⟩ :=
      RieszPoincare.Providers.TorusCrs.periodicRiesz_localExpansion_smooth d hd s a hs hsd ha
    have hRat : ContDiffAt ℝ n R 0 :=
      (hR.contDiffAt (Metric.ball_mem_nhds 0 (by norm_num))).of_le hn
    have hflat : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin d) =>
        flatPow (θ * c) (s / 2) 0 (‖y‖ ^ 2)) :=
      (contDiff_flatPow (by positivity) (by linarith) n 0).comp (contDiff_norm_sq ℝ)
    have hG : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) =>
        flatPow (θ * c) (s / 2) 0 (‖y‖ ^ 2) * Real.exp (-θ * R y)) 0 :=
      hflat.contDiffAt.mul ((contDiffAt_const.mul hRat).exp)
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rw [mem_ball_zero_iff] at hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [hFdef, pairFactorT, hθ0, torusLift_zero, flatPow]
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hlift : TorusLift d y ≠ 0 :=
        RieszPoincare.Providers.TorusCrs.torusLift_ne_zero_of_norm_lt_one y hpos (by linarith)
      have hk := hEq y hpos hy
      rw [RieszPoincare.Providers.TorusCrs.torusProj_eq_torusLift] at hk
      have h2 : ¬ (‖y‖ ^ 2 ≤ 0) := not_le.mpr (by positivity)
      simp only [hFdef, pairFactorT_of_ne _ _ hlift, hk, flatPow, h2, if_false,
        Real.rpow_zero, one_mul]
      rw [← Real.exp_add]
      congr 1
      have : (‖y‖ ^ 2) ^ (-(s / 2)) = ‖y‖ ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        congr 1; push_cast; ring
      rw [this]; ring
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : TorusLift d y = 0
  · -- translate to the origin
    have htr : F = fun z => F (z - y) := by
      funext z
      simp only [hFdef, torusLift_sub, hy, sub_zero]
    rw [htr]
    have hc : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin d) => z - y) y :=
      contDiffAt_id.sub contDiffAt_const
    have h0' : ContDiffAt ℝ n F (y - y) := by rw [sub_self]; exact h0
    exact h0'.comp (f := fun z : EuclideanSpace ℝ (Fin d) => z - y) y hc
  · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | TorusLift d z ≠ 0} :=
      isOpen_ne_fun (RieszPoincare.Providers.TorusCrs.lift_continuous d) continuous_const
    have hG : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin d) =>
        Real.exp (-θ * RieszKernel d s a 0 (TorusLift d z))) y :=
      (contDiffAt_const.mul (((RieszZeroCutoffSmooth d s a hsd).contDiffAt
        (hopen.mem_nhds hy)).of_le hn)).exp
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact pairFactorT_of_ne _ _ hz

end RieszPoincare.Providers.TorusIBP
