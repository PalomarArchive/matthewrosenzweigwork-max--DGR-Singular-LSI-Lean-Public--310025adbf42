import RieszPoincare.Providers.BPFixed.Basic
import RieszPoincare.Providers.WholeFTR.Relabel

set_option autoImplicit false

/-!
# Tag reduction (source L4005–L4017): `bpTagReduction : BPTagReductionStep` (E-46)

Route (as the source).  Let `I_i` indicate that label `i` lies in a cell of side `r = 2^{-j}`
carrying more than `k(r) ≥ K N r^u` labels.  On `F(r)` some cell violates, all of its labels
have `I_i = 1`, so `∑ᵢ I_i > K N r^u`; Markov gives `N·K r^u·ν(F(r)) ≤ ∑ᵢ ν(I_i = 1)`.  The law
`ν = g² P` is invariant under relabelling (`P` is, `g` is symmetric), so `ν(I_i = 1) = ν(I₁ = 1)`.
When `I₁ = 1` every label of the cell of `x₁` lies within `√d r` of `x₁`, so
`μ̃_N(B̄(0,√d r)) ≥ #cell/N > K r^u`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszPoincare.Providers.BPFixed

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain (testMeasure FirstViolation wholeU relabel SymmetricTest)

variable {d : ℕ}

/-- Two points of one dyadic cell of side `2^{-j}` are within `√d 2^{-j}`. -/
theorem norm_sub_le_of_dyadicIndex_eq {j : ℕ} {x y : OneParticle d}
    (h : dyadicIndex j x = dyadicIndex j y) : ‖x - y‖ ≤ Real.sqrt d * ((2 : ℝ) ^ j)⁻¹ := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hcoord : ∀ k, |x k - y k| ≤ r := by
    intro k
    have hk : ⌊(2 : ℝ) ^ j * x k⌋ = ⌊(2 : ℝ) ^ j * y k⌋ := congrFun h k
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hk
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)] at h1
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    calc |x k - y k| = ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j * |x k - y k|) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * 1 := by gcongr
      _ = r := mul_one _
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k, ‖(x - y) k‖ ^ 2 ≤ (Real.sqrt d * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ k, ‖(x - y) k‖ ^ 2 ≤ ∑ _k : Fin d, r ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
      _ = d * r ^ 2 := by simp
  calc Real.sqrt (∑ k, ‖(x - y) k‖ ^ 2) ≤ Real.sqrt ((Real.sqrt d * r) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * r := Real.sqrt_sq (by positivity)

/-- `I_i = 1`: label `i` lies in a level-`j` cell carrying more than `k(2^{-j})` labels. -/
def violSet (K u : ℝ) (M N j : ℕ) (i : Fin N) : Set (ParticleConfig d N) :=
  {X | bulkCap K u M N j < cellCount j (dyadicIndex j (ParticlePosition X i)) X}

theorem measurableSet_violSet (K u : ℝ) (M N j : ℕ) (i : Fin N) :
    MeasurableSet (violSet (d := d) K u M N j i) := by
  have e : violSet (d := d) K u M N j i = ⋃ κ : Fin d → ℤ,
      ((fun X : ParticleConfig d N => ParticlePosition X i) ⁻¹' dyadicCell d j κ) ∩
        {X : ParticleConfig d N | cellCount j κ X ≤ bulkCap K u M N j}ᶜ := by
    ext X
    simp only [violSet, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, dyadicCell,
      mem_compl_iff, not_le]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨κ, hκ, h⟩ => hκ ▸ h⟩
  rw [e]
  refine MeasurableSet.iUnion fun κ => MeasurableSet.inter ?_ ?_
  · exact (measurableSet_dyadicCell d j κ).preimage
      (RieszPoincare.WholeTail.contDiff_particlePosition i).continuous.measurable
  · exact (measurableSet_count_le (n := N) (measurableSet_dyadicCell d j κ)
      (bulkCap K u M N j)).compl

/-- The real cap bound `K N r^u ≤ k(r)`. -/
theorem le_bulkCap (K u : ℝ) (M N j : ℕ) :
    K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ (bulkCap K u M N j : ℝ) := by
  unfold bulkCap
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

/-- `I₁ = 1` forces `μ̃_N(B̄(0,√d r)) ≥ K r^u`. -/
theorem violSet_tag_subset {K u : ℝ} {M N j : ℕ} (hN : 0 < N) :
    violSet (d := d) K u M N j ⟨0, hN⟩ ⊆
      {X | ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u) ≤
        tagMeasure X (Metric.closedBall 0 (Real.sqrt d * ((2 : ℝ) ^ j)⁻¹))} := by
  intro X hX
  simp only [violSet, mem_ofPred_eq] at hX ⊢
  set i₀ : Fin N := ⟨0, hN⟩
  set B := Metric.closedBall (0 : OneParticle d) (Real.sqrt d * ((2 : ℝ) ^ j)⁻¹)
  set κ₀ := dyadicIndex j (ParticlePosition X i₀)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- the count bound
  have hcnt : K * (((2 : ℝ) ^ j)⁻¹) ^ u * N ≤ (cellCount j κ₀ X : ℝ) := by
    have h1 := le_bulkCap K u M N j
    have h2 : (bulkCap K u M N j : ℝ) ≤ cellCount j κ₀ X := by exact_mod_cast hX.le
    linarith
  -- `μ̃(B) ≥ #cell/N`
  have hge : (cellCount j κ₀ X : ℝ≥0∞) ≤
      ∑ l : Fin N, B.indicator 1 (ParticlePosition X l - ParticlePosition X i₀) := by
    unfold cellCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with hl
    · have hmem : ParticlePosition X l - ParticlePosition X i₀ ∈ B := by
        simp only [B, Metric.mem_closedBall, dist_zero_right]
        exact norm_sub_le_of_dyadicIndex_eq hl
      rw [indicator_of_mem hmem]; simp
    · exact zero_le
  have htag : tagMeasure X B = (N : ℝ≥0∞)⁻¹ *
      ∑ l : Fin N, B.indicator 1 (ParticlePosition X l - ParticlePosition X i₀) := by
    rw [← lintegral_indicator_one measurableSet_closedBall, lintegral_tagMeasure hN]
  rw [htag]
  calc ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u)
      ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * cellCount j κ₀ X) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_inv_mul_iff₀ hNr]; linarith
    _ = (N : ℝ≥0∞)⁻¹ * (cellCount j κ₀ X : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hNr,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by gcongr

/-- On `F(r)`, `K N r^u ≤ ∑ᵢ I_i`. -/
theorem le_sum_violSet {K u : ℝ} {M N j : ℕ} {X : ParticleConfig d N}
    (hX : FirstViolation K u M j X) :
    ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u) * N ≤
      ∑ i : Fin N, (violSet (d := d) K u M N j i).indicator 1 X := by
  obtain ⟨⟨κ, hκ⟩, -⟩ := hX
  have hcnt : K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ (cellCount j κ X : ℝ) := by
    have h1 := le_bulkCap K u M N j
    have h2 : (bulkCap K u M N j : ℝ) ≤ cellCount j κ X := by exact_mod_cast hκ.le
    linarith
  have hsum : (cellCount j κ X : ℝ≥0∞) ≤
      ∑ i : Fin N, (violSet (d := d) K u M N j i).indicator 1 X := by
    unfold cellCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · have hmem : X ∈ violSet (d := d) K u M N j i := by
        simp only [violSet, mem_ofPred_eq, hi]; exact hκ
      rw [indicator_of_mem hmem]; simp
    · exact zero_le
  refine le_trans ?_ hsum
  rcases le_or_gt (K * (((2 : ℝ) ^ j)⁻¹) ^ u) 0 with hK | hK
  · rw [ENNReal.ofReal_of_nonpos hK, zero_mul]; exact zero_le
  rw [← ENNReal.ofReal_natCast (cellCount j κ X), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul hK.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Exchangeability: `ν_k(I_i = 1) = ν_k(I₁ = 1)`. -/
theorem bpNu_violSet_eq {s bds B L C₁ κ α : ℝ} (hP : BPParams d s bds) {N : ℕ → ℕ}
    {βs : ℕ → ℝ} {bs : ℕ → OneParticle d → ℝ} {g : ∀ k, ParticleConfig d (N k) → ℝ}
    (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g) (K u : ℝ) (M j k : ℕ) (hN : 0 < N k)
    (i : Fin (N k)) :
    bpNu d s bds N βs bs g k (violSet K u M (N k) j i) =
      bpNu d s bds N βs bs g k (violSet K u M (N k) j ⟨0, hN⟩) := by
  obtain ⟨hd, hs1, _, hb⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  obtain ⟨-, -, hβ, hbc, -, hsym, -, -⟩ := hseq
  have hc : 0 ≤ s * bds * βs k := by have := (hβ k).1; positivity
  have := (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := N k) hd0 hs0 hc
    (bs k) (hbc k).2.1.2.2.1).2.2.2.1
  set σ : Equiv.Perm (Fin (N k)) := Equiv.swap ⟨0, hN⟩ i
  set e := (RieszPoincare.Providers.WholeFTR.relabelLIE (d := d) σ).toMeasurableEquiv with he
  have heX : ∀ X, e X = relabel σ X := fun X =>
    RieszPoincare.Providers.WholeFTR.relabelLIE_apply σ X
  have hPe : (bpLaw d (N k) s bds (βs k) (bs k)).map e = bpLaw d (N k) s bds (βs k) (bs k) :=
    RieszPoincare.Providers.WholeFTR.gibbsLaw_map_relabel _ s _ σ
  have hνe : (bpNu d s bds N βs bs g k).map e = bpNu d s bds N βs bs g k := by
    simp only [bpNu, testMeasure]
    rw [RieszPoincare.Providers.WholeMain.map_withDensity_equiv, hPe]
    congr 1
    funext X
    simp only [Function.comp_apply]
    congr 2
    rw [← hsym k σ (e.symm X), ← heX, e.apply_symm_apply]
  have hmp : MeasurePreserving e (bpNu d s bds N βs bs g k) (bpNu d s bds N βs bs g k) :=
    ⟨e.measurable, hνe⟩
  have hpre : e ⁻¹' violSet K u M (N k) j ⟨0, hN⟩ = violSet K u M (N k) j i := by
    ext X
    simp only [mem_preimage, violSet, mem_ofPred_eq, heX,
      RieszPoincare.Providers.WholeFTR.particlePosition_relabel,
      RieszPoincare.Providers.WholeFTR.cellCount_relabel, σ, Equiv.swap_apply_left]
  rw [← hpre, hmp.measure_preimage_equiv]

/-- **Tag reduction** (`BPTagReductionStep`, source L4005–L4017). -/
theorem bpTagReduction : BPTagReductionStep := by
  intro d s bds hP B L C₁ κ α K _hK M j N βs bs g hseq k
  have hN : 0 < N k := lt_of_lt_of_le two_pos (hseq.2.1 k)
  set u := wholeU d s
  set ν := bpNu d s bds N βs bs g k with hν
  set c : ℝ≥0∞ := ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u) with hc
  set F : ParticleConfig d (N k) → ℝ≥0∞ :=
    fun X => ∑ i : Fin (N k), (violSet K u M (N k) j i).indicator 1 X with hF
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun i _ => measurable_one.indicator (measurableSet_violSet K u M _ j i)
  have hNne : (N k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hint : ∫⁻ X, F X ∂ν = N k * ν (violSet K u M (N k) j ⟨0, hN⟩) := by
    rw [hF, lintegral_finsetSum _ fun i _ =>
      measurable_one.indicator (measurableSet_violSet K u M _ j i)]
    simp_rw [lintegral_indicator_one (measurableSet_violSet K u M _ j _)]
    simp_rw [hν, bpNu_violSet_eq hP hseq K u M j k hN]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmark : c * N k * ν {X | FirstViolation K u M j X} ≤ ∫⁻ X, F X ∂ν := by
    calc c * N k * ν {X | FirstViolation K u M j X}
        ≤ c * N k * ν {X | c * N k ≤ F X} := by
          refine mul_le_mul' le_rfl (measure_mono fun X hX => ?_)
          exact le_sum_violSet hX
      _ ≤ ∫⁻ X, F X ∂ν := mul_meas_ge_le_lintegral₀ hFm.aemeasurable _
  rw [hint, mul_comm c, mul_assoc] at hmark
  have h1 := (ENNReal.mul_le_mul_iff_right hNne (ENNReal.natCast_ne_top _)).1 hmark
  exact h1.trans (measure_mono (violSet_tag_subset hN))

end RieszPoincare.Providers.BPFixed
