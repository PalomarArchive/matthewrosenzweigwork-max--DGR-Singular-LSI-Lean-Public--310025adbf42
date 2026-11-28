import RieszPoincare.Providers.BPExclusion.Micro

set_option autoImplicit false

/-!
# `thm:boundedprofile#microscopic-exclusion` — final summation (source L4140–L4161)

PROVIDER THEOREM `bpMicroExclusion : BoundedProfile.BPMicroExclusionStmt`.

Summation adapted from the audited `WholeMicro.micro_of_steps`
(`RieszPoincare/Providers/WholeMicro/Assembly.lean`, imported lemmas `ell_bounds`, `ell_sq_le`,
`scale_arith`, `summable_side_rpow`, `le_level_of_side_le`, `level_le_of_retained`,
`testMeasure_eq_ofReal`; the theorem itself is re-proved here, not copied verbatim).  Differences:
the per-level input is `bpMicroLevel` (no `{A ≤ T}` window, coefficient `C r^{-2d}` instead of
`C J^d r^{-d}`), `M₁ = ⌈2d/((1−α)(d−u))⌉ + 1`, `ε = (1−α)(d−u)M − 2d`, the second series is
`∑ r^ε` (no `J^d`), and `0 ≤ L` is read off the class of the test sequence.  Source rates
`C_M N^{-ηε}`, `C N^{-2γη}` (L4155–L4157) are replaced by `O(1)·ℰ → 0` and a convergent-series
tail (bookkeeping deviation, as in `micro_of_steps`).
-/

open MeasureTheory Real Filter Topology
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.BPExclusion

open RieszPoincare.Providers.WholeMicroLevel
open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.BoundedProfile (bpLaw bpRef)

/-- **`thm:boundedprofile#microscopic-exclusion`** (L4130–L4161). -/
theorem bpMicroExclusion : BoundedProfile.BPMicroExclusionStmt := by
  classical
  intro d s bds hP B L C₁ κ αH η hη1 hη2
  obtain ⟨hd, hs1, hs2, hb⟩ := hP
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
  set M₁ : ℕ := ⌈((2 * d : ℕ) : ℝ) / ((1 - αm) * e)⌉₊ + 1 with hM₁
  refine ⟨M₁, fun M hM K hK N βs bs g hseq => ?_⟩
  have hM1 : 1 ≤ M := le_trans (Nat.le_add_left 1 _) hM
  set ε := (1 - αm) * e * M - ((2 * d : ℕ) : ℝ) with hε
  have hε0 : 0 < ε := by
    have h1 : ((2 * d : ℕ) : ℝ) / ((1 - αm) * e) < M := by
      have := Nat.le_ceil (((2 * d : ℕ) : ℝ) / ((1 - αm) * e))
      have h2 : ((M₁ : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
      rw [hM₁] at h2; push_cast at h2 this ⊢; linarith
    rw [div_lt_iff₀ hκ] at h1
    simp only [ε]; nlinarith
  obtain ⟨hNmono, hN2, hβ, hcls, hgsm, hsym, hnorm, hE⟩ := hseq
  have hL : 0 ≤ L := (hcls 0).2.1.1
  obtain ⟨C, hC, N₀, hlev⟩ := bpMicroLevel (B := B) hd hs1 hs2 hb hL hz1 hz2 hη2 hM1 hK
  -- the two series
  set t : ℕ → ℝ := fun j => side j ^ ε with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => Real.rpow_nonneg (side_pos j).le _
  have hts : Summable t := summable_side_rpow hε0
  have hq : Summable fun j : ℕ => side j ^ (2 * αm) := summable_side_rpow (by positivity)
  set S₁ := ∑' j, side j ^ (2 * αm) with hS₁
  set jmin : ℕ → ℕ := fun n => ⌈η * Real.log n / Real.log 2⌉₊ with hjmin
  set tail : ℕ → ℝ := fun m => ∑' i, t (i + m) with htail
  set bnd : ℕ → ℝ := fun k =>
    4 * C * S₁ * PhysicalEnergy (bpLaw d (N k) s bds (βs k) (bs k)) (g k) +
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
      testMeasure (bpLaw d (N k) s bds (βs k) (bs k)) (g k)
        (BoundedProfile.microLevelEvent s K u M (N k) η) ≤ ENNReal.ofReal (bnd k) := by
    filter_upwards [hNt.eventually_ge_atTop N₀] with k hk
    set n := N k
    have hn2 : 2 ≤ n := hN2 k
    have hn1 : 1 ≤ n := by omega
    set P := bpLaw d n s bds (βs k) (bs k)
    have : IsProbabilityMeasure P :=
      isProbability_of_norm (d := d) (V := fun x => -bs k x) (by omega) hn1 hs0 hb.le (hβ k).1
        (hnorm k)
    have hgc : Continuous (g k) := (hgsm k).1.continuous
    set E := PhysicalEnergy P (g k)
    have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
    set Lv := ⌊Real.log n / (s * Real.log 2)⌋₊
    set S := (Finset.range (Lv + 1)).filter
      fun j => Retained s n j ∧ side j ≤ (n : ℝ) ^ (-η)
    have hSmem : ∀ j ∈ S, Retained s n j ∧ side j ≤ (n : ℝ) ^ (-η) := fun j hj =>
      (Finset.mem_filter.1 hj).2
    have hsub : BoundedProfile.microLevelEvent s K u M n η ⊆
        ⋃ j ∈ S, bpLevelEvent (d := d) (N := n) K u M j := by
      rintro X ⟨j, hret, hr, hF⟩
      refine Set.mem_biUnion (x := j) (Finset.mem_filter.2 ⟨?_, hret, hr⟩) hF
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (level_le_of_retained hn1 hs0 hret)
    have hlevel : ∀ j ∈ S, testMeasure P (g k) (bpLevelEvent K u M j) ≤
        ENNReal.ofReal (4 * C * side j ^ (2 * αm) * E + C * C ^ M * t j) := by
      intro j hj
      rw [testMeasure_eq_ofReal P hgc (hgsm k).2]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := hlev n hk hn2 (βs k) (hβ k).1 (hβ k).2 (bs k) (hcls k).1.continuous
        (hcls k).2.1.2.1 (g k) (hgsm k).1 (hgsm k).2 (hsym k) j (hSmem j hj).1 (hSmem j hj).2
      rw [hnorm k, mul_one] at h
      have h1 := ell_sq_le hα0.le hC j
      have h2 := scale_arith (C := C) M (2 * d) (side_pos j) (ell_bounds hα0.le j).1 he0.le hC
      have h3 : C * (side j)⁻¹ ^ (2 * d) * (C * (side j / ell αm j) ^ e) ^ M ≤
          C * C ^ M * t j := by
        calc C * (side j)⁻¹ ^ (2 * d) * (C * (side j / ell αm j) ^ e) ^ M
            = C * ((side j)⁻¹ ^ (2 * d) * (C * (side j / ell αm j) ^ e) ^ M) := by ring
          _ ≤ C * (C ^ M * side j ^ ((1 - αm) * e * M - ((2 * d : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 hC
          _ = C * C ^ M * t j := by simp only [t, ε]; ring
      have h4 : C * ell αm j ^ 2 * E ≤ 4 * C * side j ^ (2 * αm) * E :=
        mul_le_mul_of_nonneg_right h1 hE0
      exact h.trans (add_le_add h4 h3)
    calc testMeasure P (g k) (BoundedProfile.microLevelEvent s K u M n η)
        ≤ testMeasure P (g k) (⋃ j ∈ S, bpLevelEvent (d := d) (N := n) K u M j) :=
          measure_mono hsub
      _ ≤ ∑ j ∈ S, testMeasure P (g k) (bpLevelEvent K u M j) :=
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
  have hlim' : Tendsto (fun k => ENNReal.ofReal (bnd k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) hle

end RieszPoincare.Providers.BPExclusion
