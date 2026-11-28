import RieszPoincare.Providers.BoundedProfile.Converse
import RieszPoincare.Providers.EuclidBulk.Admissibility

/-!
# `thm:boundedprofile#whole-space-cap-probability` (source L3689–L3699)

First conjunct of `WholeSpaceBulkStmt`: `P(𝒜_N^c) = o(1)` uniformly in `β ∈ [0,B]` and the
smooth class, on all of space (no box).

Route (source L3689–L3699): for a cell `Q` of side `r = 2^{-j}` put `p_Q = σ(Q)`, `σ = q dx`.
With `k = k(r)`, the one-label domination (`EuclidBulk.gibbsLaw_count_gt_le`) gives
`P(#Q > k) ≤ binom(N,k+1) (e^{BK_r} p_Q)^{k+1}`; `p_Q ≤ q̂ r^d` (`#density-sup-bound`,
`BoundedProfile.exp_le_densityBound`) and `∑_Q p_Q = 1` give, per level,
`∑_Q P(#Q > k) ≤ q̂⁻¹ 2^{jd} binom(N,k+1)(D₀ r^d)^{k+1} ≤ q̂⁻¹ (KN)^{-1/2} 2^{-jγ}`
(`EuclidBulk.level_bound`), summed geometrically over all levels.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.WholeSpaceBulk

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeMain (wholeU)

variable {d : ℕ}

/-- `∑_Q p_Q = 1` over the level-`j` dyadic cells of all of space. -/
lemma tsum_refLaw_dyadicCell (q : OneParticle d → ℝ) [IsProbabilityMeasure (refLaw q)]
    (j : ℕ) : ∑' κ : Fin d → ℤ, refLaw q (dyadicCell d j κ) = 1 := by
  rw [← measure_iUnion (f := dyadicCell d j) (fun κ κ' h => Set.disjoint_left.2 fun x hx hx' =>
      h ((show dyadicIndex j x = κ from hx).symm.trans hx'))
    (fun κ => measurableSet_dyadicCell d j κ)]
  have : (⋃ κ, dyadicCell d j κ) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨dyadicIndex j x, rfl⟩
  rw [this, measure_univ]

/-- A non-admissible configuration overfills some dyadic cell (of any level, anywhere). -/
lemma admissible_compl_subset {N : ℕ} (s K u : ℝ) (M : ℕ) :
    (admissible d s K u M N)ᶜ ⊆
      ⋃ j : ℕ, ⋃ κ : Fin d → ℤ, {X : ParticleConfig d N | bulkCap K u M N j <
        (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card} := by
  intro X hX
  simp only [admissible, Set.mem_compl_iff, Set.mem_ofPred_eq, BulkAdmissible, not_forall,
    not_le] at hX
  obtain ⟨j, _, κ, hκ⟩ := hX
  exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨κ, hκ⟩⟩

/-- **`thm:boundedprofile#whole-space-cap-probability`** (L3689–L3699): the first conjunct of
`WholeSpaceBulkStmt`, with the same quantifier structure (`K₀, M₀` before `K ≥ K₀, M ≥ M₀`;
`N₀` uniform in `β ∈ [0,B]` and the smooth class). -/
theorem wsCapProbability (d : ℕ) (s bds : ℝ) (hP : BPParams d s bds) (B L C₁ κ α : ℝ) :
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
          (bpLaw d N s bds β b).real (admissible d s K (wholeU d s) M N)ᶜ ≤ ε := by
  obtain ⟨hd, hs2, hsd, hb⟩ := hP
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  set u := wholeU d s with hu_def
  have hsu : s < u := by simp only [hu_def, wholeU]; linarith
  have hud : u < d := by simp only [hu_def, wholeU]; linarith
  have hdu : (0 : ℝ) < d - u := by linarith
  set qh : ℝ := max (densityBound d L) 1 with hqh_def
  have hqh0 : 0 < qh := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Kr : ℝ := rowConst d s bds qh
  set E : ℝ := Real.exp (B * Kr)
  have hE : 0 < E := Real.exp_pos _
  set D₀ : ℝ := E * qh with hD₀_def
  have hD₀ : 0 ≤ D₀ := by positivity
  refine ⟨2 * Real.exp 1 * D₀ + 1, ⌈((d : ℝ) + u / 2) / (d - u)⌉₊, fun K hK M hM ε hε => ?_⟩
  have hKpos : 0 < K := by
    have : 0 ≤ 2 * Real.exp 1 * D₀ := by positivity
    linarith
  have hKD : 2 * Real.exp 1 * D₀ ≤ K := by linarith
  set γ : ℝ := (d - u) * (M + 1) - d - u / 2
  have hγ : 0 < γ := by
    have h1 : ((d : ℝ) + u / 2) / (d - u) ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    rw [div_le_iff₀ hdu] at h1
    simp only [γ]
    nlinarith
  set ρ : ℝ := (2 : ℝ) ^ (-γ)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- choice of `N₀`
  have hlim : Tendsto (fun N : ℕ => qh⁻¹ * (K * N) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => K * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hKpos
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1).const_mul qh⁻¹
    rw [mul_zero] at h2
    exact h2.congr fun N => rfl
  have hev := (tendsto_order.1 hlim).2 (ε * (1 - ρ)) (by
    have : 0 < 1 - ρ := by linarith
    positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
  refine ⟨max N₂ 1, fun N hN β hβ hβB b hcl => ?_⟩
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨-, ⟨hL, hLip, hint, -⟩, -⟩ := hcl
  set q : OneParticle d → ℝ := fun x => Real.exp (b x) with hq_def
  have hqm : Measurable q := (Real.continuous_exp.comp hLip.continuous).measurable
  have hq0 : ∀ x, 0 ≤ q x := fun x => (Real.exp_pos _).le
  have hqh : ∀ x, q x ≤ qh := fun x =>
    (exp_le_densityBound hd1 hL hLip hint x).trans (le_max_left _ _)
  have : IsProbabilityMeasure (refLaw q) := TagEuclid.referenceLaw_isProbability q hq0 hint
  have hPeq : bpLaw d N s bds β b = GibbsLaw (N := N) (refLaw q) s (s * bds * β) 0 := by
    show GibbsLaw (N := N) (bpRef b) s (s * bds * β) 0 = _
    rw [bpRef_eq_referenceLaw]
  set P := bpLaw d N s bds β b
  set cN : ℝ := qh⁻¹ * (K * N) ^ (-(1 / 2 : ℝ))
  have hcN : 0 ≤ cN := by positivity
  -- one level
  have hlevel : ∀ j : ℕ,
      P (⋃ κ : Fin d → ℤ, {X : ParticleConfig d N | bulkCap K u M N j <
          (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card}) ≤
        ENNReal.ofReal (cN * ρ ^ j) := by
    intro j
    set k := bulkCap K u M N j
    set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr_def
    have hr0 : 0 < r := by positivity
    have hr : ((2 : ℝ) ^ j) ^ d * r ^ d = 1 := by
      rw [← mul_pow, hr_def, mul_inv_cancel₀ (by positivity), one_pow]
    have hνκ : ∀ κ : Fin d → ℤ, refLaw q (dyadicCell d j κ) ≤ ENNReal.ofReal (qh * r ^ d) := by
      intro κ
      refine (refLaw_le_volume q hint hqh _ (measurableSet_dyadicCell d j κ)).trans (le_of_eq ?_)
      rw [volume_dyadicCell, ← ENNReal.ofReal_mul hqh0.le]
    set c : ℝ≥0∞ := (N.choose (k + 1) : ℝ≥0∞) * ENNReal.ofReal E ^ (k + 1) *
      ENNReal.ofReal (qh * r ^ d) ^ k
    have hcell : ∀ κ : Fin d → ℤ,
        P {X : ParticleConfig d N | k <
          (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card} ≤
          c * refLaw q (dyadicCell d j κ) := by
      intro κ
      have h := gibbsLaw_count_gt_le hd1 hs hsd hb hβ hβB q hqm hq0 hint hqh hN1
        (measurableSet_dyadicCell d j κ) k
      rw [← hPeq] at h
      refine h.trans ?_
      calc (N.choose (k + 1) : ℝ≥0∞) *
            (ENNReal.ofReal (Real.exp (B * rowConst d s bds qh)) *
              ReferenceLaw (fun _ => 0) q (dyadicCell d j κ)) ^ (k + 1)
          = (N.choose (k + 1) : ℝ≥0∞) * ENNReal.ofReal E ^ (k + 1) *
              refLaw q (dyadicCell d j κ) ^ k * refLaw q (dyadicCell d j κ) := by
            rw [mul_pow, pow_succ (refLaw q (dyadicCell d j κ))]; ring
        _ ≤ c * refLaw q (dyadicCell d j κ) := by
            simp only [c]
            gcongr
            exact hνκ κ
    have hcreal : c = ENNReal.ofReal ((N.choose (k + 1) : ℝ) * E ^ (k + 1) * (qh * r ^ d) ^ k) := by
      simp only [c]
      rw [ENNReal.ofReal_mul (p := (N.choose (k + 1) : ℝ) * E ^ (k + 1)) (by positivity),
        ENNReal.ofReal_mul (p := (N.choose (k + 1) : ℝ)) (by positivity),
        ENNReal.ofReal_pow hE.le, ENNReal.ofReal_pow (p := qh * r ^ d) (by positivity),
        ENNReal.ofReal_natCast]
    have hkM : M ≤ k := le_max_left _ _
    have hk2 : ⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ ≤ k := le_max_right _ _
    have hkK : K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk2)
    have hlb := level_bound d hud hKpos hD₀ hKD M N k j (by omega) hkM hkK
    have key : (N.choose (k + 1) : ℝ) * E ^ (k + 1) * (qh * r ^ d) ^ k =
        qh⁻¹ * (((2 : ℝ) ^ j) ^ d * ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1))) := by
      have h1 : qh⁻¹ * qh = 1 := inv_mul_cancel₀ hqh0.ne'
      calc _ = (N.choose (k + 1) : ℝ) * E ^ (k + 1) * (qh * r ^ d) ^ k * (qh⁻¹ * qh) *
            (((2 : ℝ) ^ j) ^ d * r ^ d) := by rw [h1, hr]; ring
        _ = _ := by simp only [hD₀_def]; ring
    calc P (⋃ κ : Fin d → ℤ, {X : ParticleConfig d N | k <
          (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card})
        ≤ ∑' κ : Fin d → ℤ, P {X : ParticleConfig d N | k <
          (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card} :=
          measure_iUnion_le _
      _ ≤ ∑' κ : Fin d → ℤ, c * refLaw q (dyadicCell d j κ) := ENNReal.tsum_le_tsum hcell
      _ = c := by rw [ENNReal.tsum_mul_left, tsum_refLaw_dyadicCell, mul_one]
      _ ≤ ENNReal.ofReal (cN * ρ ^ j) := by
          rw [hcreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [key]
          calc qh⁻¹ * (((2 : ℝ) ^ j) ^ d * ((N.choose (k + 1) : ℝ) * (D₀ * r ^ d) ^ (k + 1)))
              ≤ qh⁻¹ * ((K * N) ^ (-(1 / 2 : ℝ)) * ρ ^ j) :=
                mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hqh0.le)
            _ = cN * ρ ^ j := by simp only [cN]; ring
  -- all levels
  have hsum : Summable fun j : ℕ => cN * ρ ^ j :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hall : P (⋃ j : ℕ, ⋃ κ : Fin d → ℤ, {X : ParticleConfig d N | bulkCap K u M N j <
      (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card}) ≤
        ENNReal.ofReal (cN / (1 - ρ)) := by
    refine (measure_iUnion_le _).trans ?_
    refine (ENNReal.tsum_le_tsum hlevel).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum, tsum_mul_left,
      tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hcN_lt : cN < ε * (1 - ρ) := hN₂ N hN2
  have hcN' : cN / (1 - ρ) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have htot : P (admissible d s K u M N)ᶜ ≤ ENNReal.ofReal ε :=
    (measure_mono (admissible_compl_subset s K u M)).trans
      (hall.trans (ENNReal.ofReal_le_ofReal hcN'))
  exact ENNReal.toReal_le_of_le_ofReal hε.le htot

end RieszPoincare.Providers.WholeSpaceBulk
