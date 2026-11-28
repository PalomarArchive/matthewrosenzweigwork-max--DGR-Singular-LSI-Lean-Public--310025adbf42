import RieszPoincare.Providers.EuclidBulkCore.GibbsForm
import RieszPoincare.Providers.EuclidBulkCore.JComparison
import RieszPoincare.Providers.EuclidKernelPSD.Riesz
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.OccupationDiagonal
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.PairFailCells

/-!
# Euclidean data for the replacement process (E-18)

Source: §4.3, proof of `pr:euclidean-bulk`, "The constrained replacement process" (L2361–L2381).
The torus replacement machinery (`Upstream/PeriodicBulk`, generic in `Ω`) is instantiated with
`Ω = ℝ^d`, `σ = bulkSigma` (`q dx / q(Ω_N)` on `Ω_N`), `G = euG s b`, and admissibility
`eadm` = occupation limits on the dyadic grid down to the finest retained level `J_N`.

This file: the dyadic index (measurability, nesting, cell diameter), `eadm ↔ euAdm`, the density
form `σ = ρ_σ dx` with `ρ_σ ≤ q₊/m`, the cell masses, and the pair energy.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidReplGap

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

variable {d : ℕ}

/-! ### The dyadic index -/

lemma measurable_dyadicIndex (j : ℕ) : Measurable fun x : OneParticle d => dyadicIndex j x := by
  refine measurable_pi_lambda _ fun k => ?_
  exact Int.measurable_floor.comp (measurable_const.mul
    ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable))

/-- Ceilings of reals in the same unit cell stay together after division by `m ≥ 1`. -/
lemma ceil_div_eq_of_ceil_eq' {x y : ℝ} (m : ℕ) (hm : 0 < m) (h : ⌈x⌉ = ⌈y⌉) :
    ⌈x / m⌉ = ⌈y / m⌉ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set n := ⌈x⌉
  set c := ⌈x / m⌉
  have hx := Int.ceil_eq_iff.1 (rfl : ⌈x⌉ = n)
  have hy := Int.ceil_eq_iff.1 h.symm
  have hc := Int.ceil_eq_iff.1 (rfl : ⌈x / m⌉ = c)
  have h1 : x ≤ c * m := by have := hc.2; rwa [div_le_iff₀ hmr] at this
  have h2 : (c - 1) * m < x := by have := hc.1; rwa [lt_div_iff₀ hmr] at this
  have i1 : n - 1 < c * (m : ℤ) := by
    have : ((n - 1 : ℤ) : ℝ) < ((c * (m : ℤ) : ℤ) : ℝ) := by push_cast; linarith [hx.1]
    exact_mod_cast this
  have i2 : (c - 1) * (m : ℤ) < n := by
    have : (((c - 1) * (m : ℤ) : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith [hx.2]
    exact_mod_cast this
  have i1' : (n : ℝ) ≤ c * m := by
    have : n ≤ c * (m : ℤ) := by omega
    exact_mod_cast this
  have i2' : ((c - 1 : ℤ) : ℝ) * m ≤ n - 1 := by
    have : (c - 1) * (m : ℤ) ≤ n - 1 := by omega
    exact_mod_cast this
  symm
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ hmr]; push_cast at i2'; linarith [hy.1]
  · rw [div_le_iff₀ hmr]; linarith [hy.2]

lemma floor_div_eq_of_floor_eq {x y : ℝ} (m : ℕ) (hm : 0 < m) (h : ⌊x⌋ = ⌊y⌋) :
    ⌊x / m⌋ = ⌊y / m⌋ := by
  have h' : ⌈-x⌉ = ⌈-y⌉ := by rw [Int.ceil_neg, Int.ceil_neg, h]
  have key := ceil_div_eq_of_ceil_eq' m hm h'
  rw [neg_div, neg_div, Int.ceil_neg, Int.ceil_neg] at key
  exact neg_inj.1 key

/-- **Nested dyadic cells** ("the dyadic cubes containing a prescribed point are nested"). -/
lemma dyadicIndex_nest (j j' : ℕ) (z v : OneParticle d) (hj : j' ≤ j)
    (h : dyadicIndex j z = dyadicIndex j v) : dyadicIndex j' z = dyadicIndex j' v := by
  funext k
  have hk := congrFun h k
  unfold dyadicIndex at hk ⊢
  have key := floor_div_eq_of_floor_eq (2 ^ (j - j')) (by positivity) hk
  have e : ∀ r : ℝ, (2 : ℝ) ^ j * r / ((2 ^ (j - j') : ℕ) : ℝ) = (2 : ℝ) ^ j' * r := by
    intro r
    have : (2 : ℝ) ^ j = 2 ^ j' * 2 ^ (j - j') := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp
  rwa [e, e] at key

/-- Points of a common level-`j` cell are at distance `< √d 2^{-j}`. -/
lemma dyadicIndex_norm_lt (hd : 1 ≤ d) (j : ℕ) (z v : OneParticle d)
    (h : dyadicIndex j z = dyadicIndex j v) : ‖z - v‖ < Real.sqrt d * ((2 : ℝ) ^ j)⁻¹ := by
  set t : ℝ := ((2 : ℝ) ^ j)⁻¹
  have ht : 0 < t := by positivity
  have hco : ∀ k, |z k - v k| < t := by
    intro k
    have hk := congrFun h k
    unfold dyadicIndex at hk
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hk
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)] at h1
    rw [show t = 1 / 2 ^ j by simp [t]]
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hsum : ∑ k, ‖(z - v) k‖ ^ 2 < ∑ _k : Fin d, t ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty hne fun k _ => ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have := hco k
    have h0 := abs_nonneg (z k - v k)
    nlinarith [sq_abs (z k - v k)]
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ k, ‖(z - v) k‖ ^ 2) < Real.sqrt (∑ _k : Fin d, t ^ 2) :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _) hsum
    _ = Real.sqrt d * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq ht.le]

/-! ### Admissibility -/

/-- Admissibility at the levels `j ≤ J_N` with caps `k_j = bulkCap K u M N j`, for
configurations of any size, as occupation-limit admissibility. -/
abbrev eadm (d : ℕ) (s K u : ℝ) (M N : ℕ) : ∀ n, (Fin n → OneParticle d) → Prop :=
  PeriodicBulk.occAdm (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
    (fun j => bulkCap K u M N j)

/-- The retained levels `N^{-1/s} ≤ 2^{-j}` are exactly `j ≤ J_N`. -/
lemma level_iff {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹ ↔ j ≤ gridLevel s N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hx : 0 ≤ Real.logb 2 N / s := div_nonneg (Real.logb_nonneg (by norm_num) hN1) hs.le
  rw [gridLevel, Nat.le_floor_iff hx, Real.rpow_neg hNpos.le,
    inv_le_inv₀ (Real.rpow_pos_of_pos hNpos _) (by positivity), le_div_iff₀ hs,
    Real.le_logb_iff_rpow_le (by norm_num) hNpos, one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) hNpos.le hs, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]

lemma eadm_iff {s : ℝ} (hs : 0 < s) (K u : ℝ) (M : ℕ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    (Y : Fin n → OneParticle d) : eadm d s K u M N n Y ↔ euAdm s K u M N Y := by
  unfold eadm PeriodicBulk.occAdm PeriodicBulk.cellCount euAdm
  refine ⟨fun h j hj κ => ?_, fun h j hj κ => ?_⟩
  · rw [Finset.card_filter]; exact h j ((level_iff hs hN j).1 hj) κ
  · rw [← Finset.card_filter]; exact h j ((level_iff hs hN j).2 hj) κ

lemma measurableSet_eadm (s K u : ℝ) (M N n : ℕ) :
    MeasurableSet {Y : Fin n → OneParticle d | eadm d s K u M N n Y} :=
  PeriodicBulk.measurableSet_occAdm _ (fun j => measurable_dyadicIndex j) _ _ n

/-- `K N 2^{-ju} ≤ k_j`. -/
lemma bulkCap_ge (K u : ℝ) (M N j : ℕ) :
    K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ bulkCap K u M N j := by
  unfold bulkCap
  calc K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ (⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast le_max_right _ _

/-- **Side bound**: if `k_j ≤ N + 1`, `N ≥ 1`, then `2^{-j} ≤ L₀ = (2/K)^{1/u}`. -/
lemma bulkCap_level_le (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N) (u : ℝ) (hu : 0 < u)
    (j : ℕ) (hj : bulkCap K u M N j ≤ N + 1) : ((2 : ℝ) ^ j)⁻¹ ≤ (2 / K) ^ (1 / u) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set y : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hy0 : 0 < y := by positivity
  have hk := bulkCap_ge K u M N j
  have h1 : K * N * y ^ u ≤ 2 * N := by
    have : (bulkCap K u M N j : ℝ) ≤ N + 1 := by exact_mod_cast hj
    linarith
  have h2 : y ^ u ≤ 2 / K := by
    rw [le_div_iff₀ hK]
    have hyu := Real.rpow_pos_of_pos hy0 u
    nlinarith
  have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hy0 u).le h2 (by positivity : 0 ≤ 1 / u)
  rwa [← Real.rpow_mul hy0.le, mul_one_div_cancel hu.ne', Real.rpow_one] at this

/-! ### The kernel -/

lemma euG_symm (s b : ℝ) (x y : OneParticle d) : euG s b x y = euG s b y x := by
  unfold euG; rw [norm_sub_rev]

lemma euG_nonneg {s b : ℝ} (hb : 0 ≤ b) (x y : OneParticle d) : 0 ≤ euG s b x y :=
  mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)

lemma measurable_euG (s b : ℝ) :
    Measurable fun p : OneParticle d × OneParticle d => euG s b p.1 p.2 := by
  unfold euG
  exact measurable_const.mul ((measurable_fst.sub measurable_snd).norm.pow_const _)

/-- `pairEnergy` (half the off-diagonal sum) is the ordered pair sum of the abstract gas. -/
lemma pairEnergy_eq_pairSum {Ω : Type*} {n : ℕ} (G : Ω → Ω → ℝ) (hG : ∀ x y, G x y = G y x)
    (Y : Fin n → Ω) : PeriodicBulk.pairEnergy G Y = TagEuclid.pairSum G Y := by
  unfold PeriodicBulk.pairEnergy TagEuclid.pairSum
  have hpt : ∀ j k : Fin n, (if j = k then (0 : ℝ) else G (Y j) (Y k)) =
      (if j < k then G (Y j) (Y k) else 0) + (if k < j then G (Y k) (Y j) else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | h | h
    · rw [if_neg h.ne, if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · subst h; simp
    · rw [if_neg h.ne', if_neg (not_lt.2 h.le), if_pos h, zero_add, hG]
  simp_rw [hpt, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => if k < j then G (Y k) (Y j) else 0)]
  ring

/-! ### The one-body law `σ` -/

/-- The density of `σ = q dx / q(Ω_N)` on `Ω_N`. -/
noncomputable def sigDens (d N : ℕ) (q : OneParticle d → ℝ) (x : OneParticle d) : ℝ :=
  (openCube d (bulkRadius N)).indicator q x / (refLaw q).real (openCube d (bulkRadius N))

lemma one_le_bulkRadius (N : ℕ) : (1 : ℝ) ≤ bulkRadius N := by
  unfold bulkRadius; push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.log ((N : ℝ) + 2) ^ 2⌉₊]

section Sigma

variable {q : OneParticle d → ℝ} {qh m : ℝ} (N : ℕ)

/-- `q(Ω_N) ≥ m`. -/
lemma refLaw_cube_ge (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hm1 : m ≤ (refLaw q).real (openCube d 1)) :
    m ≤ (refLaw q).real (openCube d (bulkRadius N)) := by
  have := TagEuclid.referenceLaw_isProbability q hq0 hq1
  exact hm1.trans (measureReal_mono (fun x hx k => (hx k).trans_le (one_le_bulkRadius N)))

lemma refLaw_cube_pos (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (hm : 0 < m)
    (hm1 : m ≤ (refLaw q).real (openCube d 1)) :
    0 < (refLaw q).real (openCube d (bulkRadius N)) :=
  hm.trans_le (refLaw_cube_ge N hq0 hq1 hm1)

lemma refLaw_cube_ne_zero (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (hm : 0 < m)
    (hm1 : m ≤ (refLaw q).real (openCube d 1)) : refLaw q (openCube d (bulkRadius N)) ≠ 0 := by
  intro h
  have := refLaw_cube_pos N hq0 hq1 hm hm1
  rw [measureReal_def, h, ENNReal.toReal_zero] at this
  exact lt_irrefl _ this

lemma bulkSigma_isProb (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (hm : 0 < m)
    (hm1 : m ≤ (refLaw q).real (openCube d 1)) : IsProbabilityMeasure (bulkSigma d N q) := by
  have := TagEuclid.referenceLaw_isProbability q hq0 hq1
  unfold bulkSigma; exact cond_isProbabilityMeasure (refLaw_cube_ne_zero N hq0 hq1 hm hm1)

lemma sigDens_nonneg (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (hm : 0 < m)
    (hm1 : m ≤ (refLaw q).real (openCube d 1)) (x : OneParticle d) : 0 ≤ sigDens d N q x :=
  div_nonneg (Set.indicator_nonneg (fun x _ => hq0 x) x) (refLaw_cube_pos N hq0 hq1 hm hm1).le

lemma sigDens_le (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (hqh : ∀ x, q x ≤ qh) (hm : 0 < m)
    (hm1 : m ≤ (refLaw q).real (openCube d 1)) (x : OneParticle d) : sigDens d N q x ≤ qh / m := by
  have hc := refLaw_cube_ge N hq0 hq1 hm1
  have hqh0 : 0 ≤ qh := (hq0 x).trans (hqh x)
  unfold sigDens
  have h1 : (openCube d (bulkRadius N)).indicator q x ≤ qh := by
    by_cases hx : x ∈ openCube d (bulkRadius N)
    · rw [Set.indicator_of_mem hx]; exact hqh x
    · rw [Set.indicator_of_notMem hx]; exact hqh0
  calc _ ≤ qh / (refLaw q).real (openCube d (bulkRadius N)) :=
        div_le_div_of_nonneg_right h1 (hm.trans_le hc).le
    _ ≤ qh / m := div_le_div_of_nonneg_left hqh0 hm hc

lemma measurable_sigDens (hqm : Measurable q) : Measurable (sigDens d N q) :=
  (hqm.indicator (measurableSet_openCube _)).div_const _

lemma integrable_sigDens (hq1 : ∫ x, q x = 1) : Integrable (sigDens d N q) := by
  have hqi : Integrable q := Integrable.of_integral_ne_zero (by rw [hq1]; norm_num)
  exact (hqi.indicator (measurableSet_openCube _)).div_const _

/-- `σ = ρ_σ dx`. -/
lemma bulkSigma_eq (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (hm : 0 < m)
    (hm1 : m ≤ (refLaw q).real (openCube d 1)) :
    bulkSigma d N q = volume.withDensity fun x => ENNReal.ofReal (sigDens d N q x) := by
  set Ω := openCube d (bulkRadius N)
  have hΩ : MeasurableSet Ω := measurableSet_openCube _
  have hpos := refLaw_cube_pos N hq0 hq1 hm hm1
  have hne := refLaw_cube_ne_zero N hq0 hq1 hm hm1
  have htop : refLaw q Ω ≠ ∞ := by
    have := TagEuclid.referenceLaw_isProbability q hq0 hq1; exact measure_ne_top _ _
  ext A hA
  have hrA : refLaw q (Ω ∩ A) = ∫⁻ x in Ω ∩ A, ENNReal.ofReal (q x) := by
    rw [refLaw, TagEuclid.referenceLaw_eq q hq1, withDensity_apply _ (hΩ.inter hA)]
  rw [bulkSigma, cond_apply hΩ, hrA, withDensity_apply _ hA,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hne), ← Measure.restrict_restrict hΩ,
    ← lintegral_indicator hΩ]
  refine lintegral_congr fun x => ?_
  by_cases hxΩ : x ∈ Ω
  · rw [Set.indicator_of_mem hxΩ, sigDens, Set.indicator_of_mem hxΩ, div_eq_mul_inv,
      ENNReal.ofReal_mul (hq0 x), ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
      ENNReal.ofReal_toReal htop, mul_comm]
  · rw [Set.indicator_of_notMem hxΩ, sigDens, Set.indicator_of_notMem hxΩ, zero_div,
      ENNReal.ofReal_zero]

end Sigma

/-! ### Measures with a bounded density -/

section Dens

variable (ρ : OneParticle d → ℝ) (hρm : Measurable ρ) (Q : ℝ) (hρQ : ∀ x, ρ x ≤ Q)

include hρm hρQ in
lemma lintegral_dens_le (g : OneParticle d → ℝ≥0∞) :
    ∫⁻ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x)) ≤
      ENNReal.ofReal Q * ∫⁻ x, g x := by
  calc ∫⁻ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x))
      ≤ ∫⁻ x, ENNReal.ofReal (ρ x) * g x := lintegral_withDensity_le_lintegral_mul _ hρm.ennreal_ofReal _
    _ ≤ ∫⁻ x, ENNReal.ofReal Q * g x :=
        lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hρQ x)) _
    _ = ENNReal.ofReal Q * ∫⁻ x, g x := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

include hρQ in
/-- Cell masses: `σ(cell_j) ≤ Q 2^{-jd}`. -/
lemma dens_cell_le (hQ : 0 ≤ Q) (j : ℕ) (κ : Fin d → ℤ) :
    (volume.withDensity fun x => ENNReal.ofReal (ρ x)) (dyadicCell d j κ) ≤
      ENNReal.ofReal (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) := by
  have hc := measurableSet_dyadicCell d j κ
  rw [withDensity_apply _ hc]
  calc ∫⁻ x in dyadicCell d j κ, ENNReal.ofReal (ρ x)
      ≤ ∫⁻ _x in dyadicCell d j κ, ENNReal.ofReal Q :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hρQ x)
    _ = ENNReal.ofReal Q * volume (dyadicCell d j κ) := by rw [setLIntegral_const]
    _ = _ := by rw [volume_dyadicCell, ← ENNReal.ofReal_mul hQ]

end Dens

end RieszPoincare.Providers.EuclidReplGap
