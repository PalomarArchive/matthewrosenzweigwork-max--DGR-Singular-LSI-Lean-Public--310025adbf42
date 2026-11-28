import RieszPoincare.Providers.EuclidBulk.Statement
import RieszPoincare.Providers.EuclidBulk.Occupation
import RieszPoincare.Providers.EuclidBulk.Upstream.OccupationTail
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `pr:euclidean-bulk#admissibility-probability`: `P(G_N^c) = o(1)`

Source L2337–L2359 (first assertion of `pr:euclidean-bulk`, L2260).

* cells: `dyadicCell j κ`, its volume `2^{-jd}`, and `q(C) ≤ qh |C|`;
* `bad_subset`: a non-admissible configuration in `Ω_N^N` overfills a retained cell whose index
  lies in the box `[-R_N 2^j, R_N 2^j)^d` (at most `(2 R_N 2^j)^d` cells per level);
* `level_bound`: `2^{jd} binom(N,k+1)(D₀ 2^{-jd})^{k+1} ≤ (KN)^{-1/2} 2^{-jγ}`,
  `γ = (d-u)(M+1) - d - u/2 > 0`, once `K ≥ 2eD₀`, `k ≥ M`, `k ≥ K N 2^{-ju}`;
* `radius_tendsto`: `(2R_N)^d (cN)^{-1/2} → 0`;
* `bulk_admissibility`: the first assertion, uniformly in `β ∈ [0,B]` and the family.

PROOF-ROUTE DEVIATION (bookkeeping, as in the torus `occupation_tail_rate`): instead of the split
of scales at `N^{-1/(2u)}` and the count `C R_N^d N^{d/s}` of retained cells, each level is bounded
by `(2R_N)^d (KN)^{-1/2} 2^{-jγ}` and the levels are summed geometrically.  The same inputs are
used (one-label domination, the binomial union bound, `k(r) ≥ max(M, KNr^u)`, `K ≥ 2eD₀`).  The
cell bound is applied to the unrestricted law with reference `q` (see `Occupation.lean`), and
`P(Ω_N^N fails) ≤ N e^{BK} q(Ω_N^c)` is the source's L2355–L2358.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidBulk

open RieszPoincare.Providers.TagEuclid

/-! ### Cells -/

/-- The level-`j` dyadic cell with index `κ`. -/
def dyadicCell (d j : ℕ) (κ : Fin d → ℤ) : Set (OneParticle d) := {x | dyadicIndex j x = κ}

noncomputable instance (d j : ℕ) (κ : Fin d → ℤ) : DecidablePred (· ∈ dyadicCell d j κ) :=
  fun x => inferInstanceAs (Decidable (dyadicIndex j x = κ))

lemma cellCount_eq {d n : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d n) :
    cellCount j κ X =
      (Finset.univ.filter fun i => ParticlePosition X i ∈ dyadicCell d j κ).card := rfl

lemma dyadicCell_eq_preimage (d j : ℕ) (κ : Fin d → ℤ) :
    (WithLp.toLp 2 : (Fin d → ℝ) → OneParticle d) ⁻¹' dyadicCell d j κ =
      Set.univ.pi fun k => Set.Ico ((κ k : ℝ) / 2 ^ j) (((κ k : ℝ) + 1) / 2 ^ j) := by
  ext y
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  simp only [Set.mem_preimage, dyadicCell, dyadicIndex, Set.mem_ofPred_eq, Set.mem_pi,
    Set.mem_univ, true_implies, Set.mem_Ico, funext_iff, Int.floor_eq_iff]
  refine forall_congr' fun k => ?_
  rw [div_le_iff₀ h2, lt_div_iff₀ h2, mul_comm (y k)]

lemma measurableSet_dyadicCell (d j : ℕ) (κ : Fin d → ℤ) : MeasurableSet (dyadicCell d j κ) := by
  have : dyadicCell d j κ = ⋂ k, (fun x : OneParticle d => ⌊(2 : ℝ) ^ j * x k⌋) ⁻¹' {κ k} := by
    ext x; simp [dyadicCell, dyadicIndex, funext_iff]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  have hm : Measurable fun x : OneParticle d => ⌊(2 : ℝ) ^ j * x k⌋ :=
    Int.measurable_floor.comp (measurable_const.mul
      ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable))
  exact hm (measurableSet_singleton _)

lemma volume_dyadicCell (d j : ℕ) (κ : Fin d → ℤ) :
    volume (dyadicCell d j κ) = ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ d) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_dyadicCell d j κ).nullMeasurableSet, dyadicCell_eq_preimage, volume_pi_pi]
  simp only [Real.volume_Ico]
  have h : ∀ k, ((κ k : ℝ) + 1) / 2 ^ j - (κ k : ℝ) / 2 ^ j = ((2 : ℝ) ^ j)⁻¹ := by
    intro k; field_simp; ring
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

lemma refLaw_le_volume {d : ℕ} (q : OneParticle d → ℝ) (hq1 : ∫ x, q x = 1) {qh : ℝ}
    (hqh : ∀ x, q x ≤ qh) (S : Set (OneParticle d)) (hS : MeasurableSet S) :
    refLaw q S ≤ ENNReal.ofReal qh * volume S := by
  rw [refLaw, referenceLaw_eq q hq1, withDensity_apply _ hS]
  calc ∫⁻ x in S, ENNReal.ofReal (q x) ≤ ∫⁻ _x in S, ENNReal.ofReal qh :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hqh x)
    _ = _ := by rw [setLIntegral_const]

/-! ### Cell boxes -/

/-- Indices of the level-`j` cells meeting `(-R,R)^d`. -/
noncomputable def cellBox (d : ℕ) (R : ℕ) (j : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (-((R : ℤ) * 2 ^ j)) ((R : ℤ) * 2 ^ j)

lemma card_cellBox (d R j : ℕ) : ((cellBox d R j).card : ℝ) = (2 * R : ℝ) ^ d * ((2 : ℝ) ^ j) ^ d := by
  rw [cellBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Ico]
  have : ((R : ℤ) * 2 ^ j - -((R : ℤ) * 2 ^ j)).toNat = 2 * R * 2 ^ j := by
    have : ((R : ℤ) * 2 ^ j - -((R : ℤ) * 2 ^ j)) = ((2 * R * 2 ^ j : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [this]
  push_cast
  ring

lemma dyadicIndex_mem_cellBox {d : ℕ} {R : ℕ} (j : ℕ) {x : OneParticle d}
    (hx : x ∈ openCube d R) : dyadicIndex j x ∈ cellBox d R j := by
  rw [cellBox, Fintype.mem_piFinset]
  intro k
  have hxk := hx k
  rw [abs_lt] at hxk
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [Finset.mem_Ico, dyadicIndex]
  constructor
  · rw [Int.le_floor]
    push_cast
    nlinarith
  · rw [Int.floor_lt]
    push_cast
    nlinarith

open Classical in
/-- A non-admissible configuration in `Ω_N^N` overfills a cell of the box at some level. -/
lemma bad_subset {d N : ℕ} (s K u : ℝ) (M : ℕ) :
    (bulkGood d s K u M N)ᶜ ⊆
      {X : ParticleConfig d N | 0 < (Finset.univ.filter fun l =>
          ParticlePosition X l ∈ (openCube d (bulkRadius N))ᶜ).card} ∪
        ⋃ j : ℕ, ⋃ κ ∈ cellBox d (bulkRadius N) j,
          {X : ParticleConfig d N | bulkCap K u M N j <
            (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card} := by
  intro X hX
  simp only [bulkGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hX
  by_cases hΩ : ∀ i, ParticlePosition X i ∈ openCube d (bulkRadius N)
  · right
    rcases hX with hA | hA
    · simp only [BulkAdmissible, not_forall, not_le] at hA
      obtain ⟨j, _, κ, hκ⟩ := hA
      have hpos : 0 < cellCount j κ X := lt_of_le_of_lt (Nat.zero_le _) hκ
      rw [cellCount] at hpos
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      have hlκ : dyadicIndex j (ParticlePosition X l) = κ := (Finset.mem_filter.mp hl).2
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨j, κ, ?_, ?_⟩
      · rw [← hlκ]; exact dyadicIndex_mem_cellBox j (hΩ l)
      · rwa [cellCount_eq] at hκ
    · exact absurd hΩ hA
  · left
    push Not at hΩ
    obtain ⟨i, hi⟩ := hΩ
    simp only [Set.mem_ofPred_eq]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-! ### Arithmetic -/

lemma two_pow_rpow' (n : ℕ) (s : ℝ) : ((2 : ℝ) ^ n) ^ s = ((2 : ℝ) ^ s) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

lemma inv_rpow_neg' {x : ℝ} (hx : 0 < x) (s : ℝ) : (x⁻¹) ^ (-s) = x ^ s := by
  rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]

/-- **Per-level bound** (pure arithmetic; same computation as the torus `level_bound`). -/
lemma level_bound (d : ℕ) {u K D₀ : ℝ} (hud : u < d) (hK : 0 < K) (hD₀ : 0 ≤ D₀)
    (hKD : 2 * Real.exp 1 * D₀ ≤ K) (M N k j : ℕ) (hN : 0 < N) (hkM : M ≤ k)
    (hkK : K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ k) :
    ((2 : ℝ) ^ j) ^ d * ((N.choose (k + 1) : ℝ) * (D₀ * (((2 : ℝ) ^ j)⁻¹) ^ d) ^ (k + 1)) ≤
      (K * N) ^ (-(1 / 2 : ℝ)) *
        ((2 : ℝ) ^ (-((d - u) * (M + 1) - d - u / 2))) ^ j := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hKN : 0 < K * N := mul_pos hK hNr
  have hdu : (0 : ℝ) ≤ d - u := by linarith
  set ρ : ℝ := r ^ ((d : ℝ) - u) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hr0.le hr1 hdu
  have h1 : (N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1) ≤
      (Real.exp 1 * D₀ * ρ / K) ^ (k + 1) := by
    have := RieszPoincare.Providers.Planar.occupation_tail_binomial N (k + 1) (Nat.succ_pos k) D₀ r
      d u K hD₀ hr0 hK (by push_cast; linarith)
    simpa [Real.rpow_natCast] using this
  have h2 : Real.exp 1 * D₀ * ρ / K ≤ ρ * (1 / 2) := by
    rw [div_le_iff₀ hK]
    nlinarith
  have h3 : (ρ * (1 / 2)) ^ (k + 1) ≤ ρ ^ (M + 1) * (1 / 2) ^ (k + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (by positivity)
  have hx1 : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx2 : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 / (K * N * r ^ u) := by
    have hpos : 0 < K * N * r ^ u := by positivity
    rw [le_div_iff₀ hpos]
    have hk2 : ((k : ℝ) + 1) ≤ 2 ^ (k + 1) := by
      have := Nat.lt_two_pow_self (n := k + 1); exact_mod_cast this.le
    calc ((1 : ℝ) / 2) ^ (k + 1) * (K * N * r ^ u) ≤ ((1 : ℝ) / 2) ^ (k + 1) * (k + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((1 : ℝ) / 2) ^ (k + 1) * 2 ^ (k + 1) := mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have h4 : ((1 : ℝ) / 2) ^ (k + 1) ≤ (K * N) ^ (-(1 / 2 : ℝ)) * r ^ (-(u / 2)) := by
    have hsq : (((1 : ℝ) / 2) ^ (k + 1)) ^ 2 ≤ 1 / (K * N * r ^ u) := by
      rw [sq]; exact (mul_le_of_le_one_right (by positivity) hx1).trans hx2
    have := Real.le_sqrt' (x := ((1 : ℝ) / 2) ^ (k + 1)) (y := 1 / (K * N * r ^ u))
      (by positivity)
    refine (this.2 hsq).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
      Real.mul_rpow hKN.le (by positivity), ← Real.rpow_mul hr0.le, Real.rpow_neg hKN.le,
      Real.rpow_neg hr0.le, mul_inv]
    ring_nf
  have h5 : ((2 : ℝ) ^ j) ^ d * ρ ^ (M + 1) * r ^ (-(u / 2)) =
      ((2 : ℝ) ^ (-((d - u) * (M + 1) - d - u / 2))) ^ j := by
    have e1 : ((2 : ℝ) ^ j) ^ d = r ^ (-(d : ℝ)) := by
      rw [hr, inv_rpow_neg' (by positivity), Real.rpow_natCast]
    have e2 : ρ ^ (M + 1) = r ^ (((d : ℝ) - u) * (M + 1)) := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; push_cast; ring_nf
    rw [e1, e2, ← Real.rpow_add hr0, ← Real.rpow_add hr0, hr, Real.inv_rpow (by positivity),
      two_pow_rpow', ← inv_pow, Real.rpow_neg (by norm_num)]
    ring_nf
  calc ((2 : ℝ) ^ j) ^ d * ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1))
      ≤ ((2 : ℝ) ^ j) ^ d * (ρ ^ (M + 1) * ((K * N) ^ (-(1 / 2 : ℝ)) * r ^ (-(u / 2)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 _).trans (h3.trans ?_))
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (K * N) ^ (-(1 / 2 : ℝ)) * (((2 : ℝ) ^ j) ^ d * ρ ^ (M + 1) * r ^ (-(u / 2))) := by ring
    _ = _ := by rw [h5]

/-- `R_N ≤ 2 + log²(N+2)`. -/
lemma bulkRadius_le (N : ℕ) : (bulkRadius N : ℝ) ≤ 2 + Real.log ((N : ℝ) + 2) ^ 2 := by
  unfold bulkRadius
  push_cast
  have := Nat.ceil_lt_add_one (sq_nonneg (Real.log ((N : ℝ) + 2)))
  linarith

/-- `(2R_N)^d (cN)^{-1/2} → 0`. -/
lemma radius_tendsto (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (2 * (bulkRadius N : ℝ)) ^ d * (c * N) ^ (-(1 / 2 : ℝ))) atTop
      (𝓝 0) := by
  set A : ℝ := 6 ^ d * c ^ (-(1 / 2 : ℝ)) * 3 ^ (1 / 2 : ℝ)
  have hlo := (isLittleO_log_rpow_rpow_atTop ((2 * d : ℕ) : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have hlim : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2) ^ (2 * d) / ((N : ℝ) + 2) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have hN2 : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine (hlo.comp hN2).congr fun N => ?_
    simp only [Function.comp_apply, Real.rpow_natCast]
  have hlimA := hlim.const_mul A
  rw [mul_zero] at hlimA
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hlimA
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set L := Real.log ((N : ℝ) + 2)
  have hL1 : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three
    linarith
  have hR : 2 * (bulkRadius N : ℝ) ≤ 6 * L ^ 2 := by
    have := bulkRadius_le N
    nlinarith
  have hR0 : 0 ≤ 2 * (bulkRadius N : ℝ) := by positivity
  have h1 : (2 * (bulkRadius N : ℝ)) ^ d ≤ 6 ^ d * L ^ (2 * d) := by
    calc (2 * (bulkRadius N : ℝ)) ^ d ≤ (6 * L ^ 2) ^ d := pow_le_pow_left₀ hR0 hR d
      _ = 6 ^ d * L ^ (2 * d) := by rw [mul_pow, ← pow_mul]
  have hNpos : (0 : ℝ) < N := by linarith
  have h2 : (c * N) ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) * 3 ^ (1 / 2 : ℝ) *
      (((N : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [Real.mul_rpow hc.le hNpos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : ((N : ℝ) + 2) ≤ 3 * N := by linarith
    have h4 : (3 * (N : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ ((N : ℝ) + 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
    rw [Real.mul_rpow (by norm_num) hNpos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] at h4
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)] at h4
    have h5 : (0 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    calc (N : ℝ) ^ (-(1 / 2 : ℝ)) = (3 : ℝ) ^ (1 / 2 : ℝ) *
          (((3 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 h5.le
  calc (2 * (bulkRadius N : ℝ)) ^ d * (c * N) ^ (-(1 / 2 : ℝ))
      ≤ (6 ^ d * L ^ (2 * d)) * (c ^ (-(1 / 2 : ℝ)) * 3 ^ (1 / 2 : ℝ) *
          (((N : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = A * (L ^ (2 * d) / ((N : ℝ) + 2) ^ (1 / 2 : ℝ)) := by
        simp only [A]; field_simp

end RieszPoincare.Providers.EuclidBulk
