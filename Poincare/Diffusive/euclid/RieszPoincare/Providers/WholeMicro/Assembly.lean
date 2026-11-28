import RieszPoincare.Providers.WholeMicro.Steps

set_option autoImplicit false

/-!
# Final summation of `sec:Rlocal#micro-exclusion` (source L3318–L3329)

`micro_of_steps : MicroLevelStep → MicroExclusionStmt`.

Route (source L3318–L3329): choose `z` in the window `D/((D+1)u−s) < z < η`, `α = z/η`, and
`M₁` with `(1−α)(d−u)M₁ > d`.  For each retained `r = 2^{-j} ≤ N^{-η}` the per-level display
gives `ν_N(F(r) ∩ {A ≤ T}) ≤ C ℓ² ℰ + C J^d r^{-d}[C(r/ℓ)^{d−u}]^M`; with `r^α ≤ ℓ ≤ 2r^α`
(`ell_bounds`) this is `≤ 4C r^{2α} ℰ + C^{M+1} J^d r^ε`, `ε = (1−α)(d−u)M − d > 0`.  The dyadic
sum of `r^{2α}` is bounded, and the levels with `r ≤ N^{-η}` have `j ≥ η log₂ N`, so the sum of
`J^d r^ε` is a tail of a convergent series; both terms tend to zero since `ℰ(f_N) → 0`.
(The source's `O(N^{-2αη})` and `O((1+log N)^d N^{-ηε})` rates are replaced by `O(1)·ℰ → 0`
and a convergent-series tail; route deviation in the bookkeeping only.)
-/

open MeasureTheory Real Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-! ### Scale bookkeeping -/

lemma side_rpow_eq (j : ℕ) (p : ℝ) : side j ^ p = (2 : ℝ) ^ (-(p * j)) := by
  unfold side
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- `ℓ = 2^{-⌊α j⌋}` lies in `[r^α, 2 r^α]`, `r = 2^{-j}` (L3222). -/
lemma ell_bounds {αm : ℝ} (hα0 : 0 ≤ αm) (j : ℕ) :
    side j ^ αm ≤ ell αm j ∧ ell αm j ≤ 2 * side j ^ αm := by
  have hx0 : 0 ≤ αm * j := by positivity
  have h1 : ((tileLevel αm j : ℕ) : ℝ) ≤ αm * j := Nat.floor_le hx0
  have h2 : αm * j < ((tileLevel αm j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have el : ell αm j = (2 : ℝ) ^ (-((tileLevel αm j : ℕ) : ℝ)) := by
    rw [ell, side, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [side_rpow_eq, el, mul_comm αm]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have : (2 : ℝ) * (2 : ℝ) ^ (-(αm * j)) = (2 : ℝ) ^ (1 - αm * j) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
      ring
    rw [mul_comm (j : ℝ) αm, this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma ell_pos (αm : ℝ) (j : ℕ) : 0 < ell αm j := side_pos _

/-- `C ℓ² ≤ 4 C r^{2α}`. -/
lemma ell_sq_le {αm C : ℝ} (hα0 : 0 ≤ αm) (hC : 0 ≤ C) (j : ℕ) :
    C * ell αm j ^ 2 ≤ 4 * C * side j ^ (2 * αm) := by
  have hb := (ell_bounds hα0 j).2
  have h0 := (ell_pos αm j).le
  have h1 : ell αm j ^ 2 ≤ (2 * side j ^ αm) ^ 2 := pow_le_pow_left₀ h0 hb 2
  have h2 : (2 * side j ^ αm) ^ 2 = 4 * side j ^ (2 * αm) := by
    rw [mul_pow, ← Real.rpow_natCast (side j ^ αm), ← Real.rpow_mul (side_pos j).le]
    norm_num [mul_comm]
  rw [h2] at h1
  nlinarith

/-- The second-moment coefficient (L3318–L3324):
`r^{-d} [C (r/ℓ)^e]^M ≤ C^M r^{(1−α) e M − d}` for `r^α ≤ ℓ`, `e ≥ 0`. -/
lemma scale_arith {r ℓ αm e C : ℝ} (M d : ℕ) (hr0 : 0 < r) (hlo : r ^ αm ≤ ℓ) (he : 0 ≤ e)
    (hC : 0 ≤ C) :
    r⁻¹ ^ d * (C * (r / ℓ) ^ e) ^ M ≤ C ^ M * r ^ ((1 - αm) * e * M - d) := by
  have hrα : 0 < r ^ αm := Real.rpow_pos_of_pos hr0 _
  have hℓ0 : 0 < ℓ := hrα.trans_le hlo
  have hq : r / ℓ ≤ r ^ (1 - αm) := by
    rw [Real.rpow_sub hr0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hr0.le hrα hlo
  have h3 : (r / ℓ) ^ e ≤ r ^ ((1 - αm) * e) := by
    rw [Real.rpow_mul hr0.le]
    exact Real.rpow_le_rpow (by positivity) hq he
  have h2 : (C * (r / ℓ) ^ e) ^ M ≤ C ^ M * r ^ ((1 - αm) * e * M) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC M)
    calc ((r / ℓ) ^ e) ^ M ≤ (r ^ ((1 - αm) * e)) ^ M :=
          pow_le_pow_left₀ (by positivity) h3 M
      _ = r ^ ((1 - αm) * e * M) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
  have h1 : r⁻¹ ^ d = r ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, inv_pow]
  calc r⁻¹ ^ d * (C * (r / ℓ) ^ e) ^ M ≤ r⁻¹ ^ d * (C ^ M * r ^ ((1 - αm) * e * M)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C ^ M * (r ^ (-(d : ℝ)) * r ^ ((1 - αm) * e * M)) := by rw [h1]; ring
    _ = C ^ M * r ^ ((1 - αm) * e * M - d) := by
        rw [← Real.rpow_add hr0]; ring_nf

/-- `∑_j J^d r^ε < ∞` for `ε > 0`. -/
lemma summable_JJ_side {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    Summable fun j : ℕ => JJ j ^ d * side j ^ ε := by
  refine (summable_JJ_pow_mul_geom d (by positivity) (inv_two_rpow_lt_one hε)).congr fun j => ?_
  rw [side_rpow]

/-- `∑_j r^{2α} < ∞` for `α > 0`. -/
lemma summable_side_rpow {p : ℝ} (hp : 0 < p) : Summable fun j : ℕ => side j ^ p := by
  refine (summable_geometric_of_lt_one (by positivity) (inv_two_rpow_lt_one hp)).congr
    fun j => ?_
  rw [side_rpow]

/-- Levels with `r = 2^{-j} ≤ N^{-η}` satisfy `j ≥ η log N / log 2`. -/
lemma le_level_of_side_le {N : ℕ} (hN : 1 ≤ N) {η : ℝ} {j : ℕ}
    (hr : side j ≤ (N : ℝ) ^ (-η)) : η * Real.log N / Real.log 2 ≤ j := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Real.log_le_log (side_pos j) hr
  rw [Real.log_rpow hN0, log_side] at h
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith

/-- Retained levels satisfy `j ≤ log N / (s log 2)`. -/
lemma level_le_of_retained {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) {j : ℕ}
    (hr : Retained s N j) : (j : ℝ) ≤ Real.log N / (s * Real.log 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hr
  rw [Real.log_rpow hN0, show ((2 : ℝ) ^ j)⁻¹ = side j from rfl, log_side] at h
  rw [le_div_iff₀ (mul_pos hs (Real.log_pos (by norm_num)))]
  have : (1 / s) * Real.log N ≥ j * Real.log 2 := by linarith
  rw [div_mul_eq_mul_div, one_mul, ge_iff_le, le_div_iff₀ hs] at this
  linarith

/-! ### The test measure of one level -/

lemma testMeasure_eq_ofReal {N : ℕ} (P : Measure (ParticleConfig d N)) [IsFiniteMeasure P]
    {g : ParticleConfig d N → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g)
    (E : Set (ParticleConfig d N)) :
    testMeasure P g E = ENNReal.ofReal (∫ X in E, g X ^ 2 ∂P) := by
  obtain ⟨Cg, hCg⟩ := hgs.exists_bound_of_continuous hgc
  have hg2 : Integrable (fun X => g X ^ 2) P := by
    refine (integrable_const (Cg ^ 2)).mono' (hgc.measurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hCg X) 2
  rw [testMeasure, withDensity_apply' _ E,
    ofReal_integral_eq_lintegral_ofReal hg2.integrableOn
      (Eventually.of_forall fun X => sq_nonneg _)]

/-! ### `sec:Rlocal#micro-exclusion` -/

theorem micro_of_steps (hL : MicroLevelStep) : MicroExclusionStmt := by
  classical
  intro d s b B Lam hd hs1 hs2 hb hLam η hη1 hη2
  set u := wholeU d s with hu_def
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by simp only [u, wholeU]; linarith
  have hus : s < u := by simp only [u, wholeU]; linarith
  have he0 : 0 < (d : ℝ) - u := by simp only [u, wholeU]; linarith
  have hden : 0 < (2 * s + 4) * u - s := by nlinarith
  set z₀ := (2 * s + 3) / ((2 * s + 4) * u - s) with hz₀
  have hz₀0 : 0 < z₀ := div_pos (by linarith) hden
  set z := (z₀ + η) / 2 with hz
  have hz1 : z₀ < z := by simp only [z]; linarith
  have hz2 : z < η := by simp only [z]; linarith
  have hz0 : 0 < z := hz₀0.trans hz1
  have hη0 : 0 < η := hz0.trans hz2
  set αm := z / η with hαm
  have hα0 : 0 < αm := div_pos hz0 hη0
  have hα1 : αm < 1 := (div_lt_one hη0).2 hz2
  set e := (d : ℝ) - u with he
  have hκ : 0 < (1 - αm) * e := mul_pos (by linarith) he0
  set M₁ : ℕ := ⌈(d : ℝ) / ((1 - αm) * e)⌉₊ + 1 with hM₁
  refine ⟨M₁, fun M hM K hK a ha T N βs Vs g hseq hwell hsym => ?_⟩
  -- the exponent `ε`
  set ε := (1 - αm) * e * M - d with hε
  have hε0 : 0 < ε := by
    have h1 : (d : ℝ) / ((1 - αm) * e) < M := by
      have := Nat.le_ceil ((d : ℝ) / ((1 - αm) * e))
      have h2 : ((M₁ : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
      rw [hM₁] at h2; push_cast at h2; linarith
    rw [div_lt_iff₀ hκ] at h1
    simp only [ε]; nlinarith
  obtain ⟨C, hC, N₀, hlev⟩ := hL d s b B Lam hd hs1 hs2 hb hLam z η hz1 hz2 hη2 M K hK a ha T
  obtain ⟨hNmono, hN2, hβ, hgsm, hnorm, hE⟩ := hseq
  -- the two series
  set t : ℕ → ℝ := fun j => JJ j ^ d * side j ^ ε with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => mul_nonneg (pow_nonneg (JJ_pos j).le _)
    (Real.rpow_nonneg (side_pos j).le _)
  have hts : Summable t := summable_JJ_side hε0 d
  have hq : Summable fun j : ℕ => side j ^ (2 * αm) := summable_side_rpow (by positivity)
  set S₁ := ∑' j, side j ^ (2 * αm) with hS₁
  set jmin : ℕ → ℕ := fun n => ⌈η * Real.log n / Real.log 2⌉₊ with hjmin
  set tail : ℕ → ℝ := fun m => ∑' i, t (i + m) with htail
  -- the bound
  set bnd : ℕ → ℝ := fun k =>
    4 * C * S₁ * PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k) +
      C * C ^ M * tail (jmin (N k)) with hbnd
  have hNt : Tendsto (fun k => N k) atTop atTop := hNmono.tendsto_atTop
  have hlim : Tendsto bnd atTop (𝓝 0) := by
    have h1 : Tendsto tail atTop (𝓝 0) := by
      simpa [tail] using tendsto_sum_nat_add t
    have h2 : Tendsto (fun k => jmin (N k)) atTop atTop := by
      refine tendsto_atTop.2 fun m => ?_
      have hl : Tendsto (fun k => η * Real.log (N k) / Real.log 2) atTop atTop := by
        refine Tendsto.atTop_div_const (Real.log_pos (by norm_num)) ?_
        exact (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp hNt)).const_mul_atTop hη0
      filter_upwards [hl.eventually_ge_atTop (m : ℝ)] with k hk
      exact_mod_cast hk.trans (Nat.le_ceil _)
    have := ((hE.const_mul (4 * C * S₁)).add ((h1.comp h2).const_mul (C * C ^ M)))
    simpa [bnd] using this
  have hle : ∀ᶠ k in atTop,
      testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
        (microEvent s K u M (N k) a T η) ≤ ENNReal.ofReal (bnd k) := by
    filter_upwards [hNt.eventually_ge_atTop N₀] with k hk
    set n := N k
    have hn2 : 2 ≤ n := hN2 k
    have hn1 : 1 ≤ n := by omega
    set P := wholeLaw d n s b (βs k) (Vs k)
    have : IsProbabilityMeasure P :=
      isProbability_of_norm (by omega) hn1 hs0 hb.le (hβ k).1 (hnorm k)
    have hgc : Continuous (g k) := (hgsm k).1.continuous
    set E := PhysicalEnergy P (g k)
    have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
    -- the finite set of levels
    set L := ⌊Real.log n / (s * Real.log 2)⌋₊
    set S := (Finset.range (L + 1)).filter
      fun j => Retained s n j ∧ side j ≤ (n : ℝ) ^ (-η)
    have hSmem : ∀ j ∈ S, Retained s n j ∧ side j ≤ (n : ℝ) ^ (-η) := fun j hj =>
      (Finset.mem_filter.1 hj).2
    have hsub : microEvent s K u M n a T η ⊆
        ⋃ j ∈ S, microLevelEvent (d := d) K u M n a T j := by
      rintro X ⟨hA, j, hret, hr, hF⟩
      refine Set.mem_biUnion (x := j) (Finset.mem_filter.2 ⟨?_, hret, hr⟩) ⟨hA, hF⟩
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (level_le_of_retained hn1 hs0 hret)
    -- per-level bound
    have hlevel : ∀ j ∈ S, testMeasure P (g k) (microLevelEvent K u M n a T j) ≤
        ENNReal.ofReal (4 * C * side j ^ (2 * αm) * E + C * C ^ M * t j) := by
      intro j hj
      rw [testMeasure_eq_ofReal P hgc (hgsm k).2]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := hlev n hk hn2 (βs k) (hβ k).1 (hβ k).2 (Vs k) (hwell k) (g k) (hgsm k).1
        (hgsm k).2 (hsym k) j (hSmem j hj).1 (hSmem j hj).2
      rw [hnorm k, mul_one] at h
      have h1 := ell_sq_le hα0.le hC j
      have h2 := scale_arith (C := C) M d (side_pos j) (ell_bounds hα0.le j).1 he0.le hC
      have h3 : C * JJ j ^ d * (side j)⁻¹ ^ d * (C * (side j / ell αm j) ^ e) ^ M ≤
          C * C ^ M * t j := by
        have hJ : 0 ≤ C * JJ j ^ d := mul_nonneg hC (pow_nonneg (JJ_pos j).le _)
        calc C * JJ j ^ d * (side j)⁻¹ ^ d * (C * (side j / ell αm j) ^ e) ^ M
            = C * JJ j ^ d * ((side j)⁻¹ ^ d * (C * (side j / ell αm j) ^ e) ^ M) := by ring
          _ ≤ C * JJ j ^ d * (C ^ M * side j ^ ((1 - αm) * e * M - d)) :=
              mul_le_mul_of_nonneg_left h2 hJ
          _ = C * C ^ M * t j := by simp only [t, ε]; ring
      have h4 : C * ell αm j ^ 2 * E ≤ 4 * C * side j ^ (2 * αm) * E :=
        mul_le_mul_of_nonneg_right h1 hE0
      exact h.trans (add_le_add h4 h3)
    calc testMeasure P (g k) (microEvent s K u M n a T η)
        ≤ testMeasure P (g k) (⋃ j ∈ S, microLevelEvent (d := d) K u M n a T j) :=
          measure_mono hsub
      _ ≤ ∑ j ∈ S, testMeasure P (g k) (microLevelEvent K u M n a T j) :=
          measure_biUnion_finset_le S _
      _ ≤ ∑ j ∈ S, ENNReal.ofReal (4 * C * side j ^ (2 * αm) * E + C * C ^ M * t j) :=
          Finset.sum_le_sum hlevel
      _ = ENNReal.ofReal (∑ j ∈ S, (4 * C * side j ^ (2 * αm) * E + C * C ^ M * t j)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by
            have := ht0 j
            have : 0 ≤ side j ^ (2 * αm) := Real.rpow_nonneg (side_pos j).le _
            positivity]
      _ ≤ ENNReal.ofReal (bnd k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_add_distrib]
          have hA : ∑ j ∈ S, 4 * C * side j ^ (2 * αm) * E ≤ 4 * C * S₁ * E := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hE0
            exact hq.sum_le_tsum S fun j _ => Real.rpow_nonneg (side_pos j).le _
          have hB : ∑ j ∈ S, C * C ^ M * t j ≤ C * C ^ M * tail (jmin n) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine sum_le_tail ht0 hts S (jmin n) fun j hj => ?_
            exact Nat.ceil_le.2 (le_level_of_side_le hn1 (hSmem j hj).2)
          simp only [bnd]
          linarith
  -- conclude
  have hlim' : Tendsto (fun k => ENNReal.ofReal (bnd k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) hle

end RieszPoincare.Providers.WholeMicro
