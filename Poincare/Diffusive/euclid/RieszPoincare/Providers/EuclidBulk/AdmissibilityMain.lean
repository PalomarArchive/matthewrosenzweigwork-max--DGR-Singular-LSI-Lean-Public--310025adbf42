import RieszPoincare.Providers.EuclidBulk.Admissibility

/-!
# First assertion of `pr:euclidean-bulk`: `P(G_N^c) = o(1)`

Graph node `pr:euclidean-bulk#admissibility-probability` (L2344–L2359), with
`eq:eu-cell-probability` and `pr:euclidean-bulk#one-label-domination` (see `Occupation.lean`,
`OneLabel.lean`).  Uses only the family premises: positive normalised densities (continuity of
`q` from the locally Lipschitz logarithm), the common density bound and `N q(Ω_N^c) = o(1)`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidBulk

open RieszPoincare.Providers.TagEuclid

/-- A positive density with locally Lipschitz logarithm is measurable. -/
lemma measurable_of_log {d : ℕ} {q : OneParticle d → ℝ} (hq : ∀ x, 0 < q x)
    (hl : LocallyLipschitz fun x => Real.log (q x)) : Measurable q := by
  have hc : Continuous fun x => Real.exp (Real.log (q x)) := hl.continuous.rexp
  have : (fun x => Real.exp (Real.log (q x))) = q := funext fun x => Real.exp_log (hq x)
  rw [this] at hc
  exact hc.measurable

open Classical in
/-- **`pr:euclidean-bulk#admissibility-probability`** (L2344–L2359): the first assertion of
`pr:euclidean-bulk`, with thresholds `K₀, M₀` (either cap may be increased) and `N₀` uniform in
`β ∈ [0,B]` and the family. -/
theorem bulk_admissibility (d : ℕ) (s b B u : ℝ) (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hb : 0 < b) (hsu : s < u) (hud : u < d)
    (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ) (hF : BulkReferenceFamily d 𝒬 qh Cg CP m) :
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
        (bulkLaw d N s b β q).real (bulkGood d s K u M N)ᶜ ≤ ε := by
  obtain ⟨hden, hbd, htail, -, -, -⟩ := hF
  have hd1 : 1 ≤ d := by omega
  have hu : 0 < u := hs.trans hsu
  have hdu : (0 : ℝ) < d - u := by linarith
  set qh' : ℝ := max qh 0 with hqh'
  have hqh'0 : 0 ≤ qh' := le_max_right _ _
  set Kr : ℝ := rowConst d s b qh'
  set E : ℝ := Real.exp (B * Kr)
  have hE : 0 < E := Real.exp_pos _
  set D₀ : ℝ := E * qh'
  have hD₀ : 0 ≤ D₀ := by positivity
  refine ⟨2 * Real.exp 1 * D₀ + 1, ⌈((d : ℝ) + u / 2) / (d - u)⌉₊, fun K hK M hM ε hε => ?_⟩
  have hKpos : 0 < K := by have : 0 ≤ 2 * Real.exp 1 * D₀ := by positivity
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
  obtain ⟨N₁, hN₁⟩ := htail (ε / (2 * E)) (by positivity)
  have hlim := radius_tendsto d hKpos
  have hev := (tendsto_order.1 hlim).2 (ε * (1 - ρ) / 2) (by
    have : 0 < 1 - ρ := by linarith
    positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
  refine ⟨max (max N₁ N₂) 1, fun N hN β hβ hβB q hq => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hq0, hq1, hql⟩ := hden q hq
  have hqm := measurable_of_log hq0 hql
  have hq0' : ∀ x, 0 ≤ q x := fun x => (hq0 x).le
  have hqh : ∀ x, q x ≤ qh' := fun x => (hbd q hq x).trans (le_max_left _ _)
  set P := bulkLaw d N s b β q
  set R := bulkRadius N
  set Ω := openCube d (R : ℝ)
  have hΩm : MeasurableSet Ω := by
    have : Ω = ⋂ k, (fun x : OneParticle d => x k) ⁻¹' Set.Ioo (-(R : ℝ)) R := by
      ext x; simp [Ω, openCube, abs_lt]
    rw [this]
    exact MeasurableSet.iInter fun k =>
      ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable) measurableSet_Ioo
  -- the exterior part
  have hext : P {X : ParticleConfig d N | 0 < (Finset.univ.filter fun l =>
      ParticlePosition X l ∈ Ωᶜ).card} ≤ ENNReal.ofReal (ε / 2) := by
    have h := gibbsLaw_count_gt_le hd1 hs hsd hb hβ hβB q hqm hq0' hq1 hqh hNpos hΩm.compl 0
    refine h.trans ?_
    have hν := hN₁ N hN1 q hq
    have hνfin : refLaw q Ωᶜ ≠ ⊤ := by
      have := TagEuclid.referenceLaw_isProbability q hq0' hq1
      exact measure_ne_top _ _
    rw [Nat.choose_one_right, zero_add, pow_one]
    have heq : (N : ℝ≥0∞) * (ENNReal.ofReal E * refLaw q Ωᶜ) =
        ENNReal.ofReal (E * ((N : ℝ) * (refLaw q).real Ωᶜ)) := by
      rw [ENNReal.ofReal_mul hE.le, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        measureReal_def, ENNReal.ofReal_toReal hνfin]
      ring
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc E * ((N : ℝ) * (refLaw q).real Ωᶜ) ≤ E * (ε / (2 * E)) :=
          mul_le_mul_of_nonneg_left hν hE.le
      _ = ε / 2 := by field_simp
  -- one cell
  set cN : ℝ := (2 * (R : ℝ)) ^ d * (K * N) ^ (-(1 / 2 : ℝ))
  have hcN : 0 ≤ cN := by positivity
  have hcell : ∀ j : ℕ, ∀ κ : Fin d → ℤ,
      P {X : ParticleConfig d N | bulkCap K u M N j <
          (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card} ≤
        ENNReal.ofReal ((N.choose (bulkCap K u M N j + 1) : ℝ) *
          (D₀ * (((2 : ℝ) ^ j)⁻¹) ^ d) ^ (bulkCap K u M N j + 1)) := by
    intro j κ
    have h := gibbsLaw_count_gt_le hd1 hs hsd hb hβ hβB q hqm hq0' hq1 hqh hNpos
      (measurableSet_dyadicCell d j κ) (bulkCap K u M N j)
    refine h.trans ?_
    have hν : refLaw q (dyadicCell d j κ) ≤ ENNReal.ofReal (qh' * (((2 : ℝ) ^ j)⁻¹) ^ d) := by
      refine (refLaw_le_volume q hq1 hqh _ (measurableSet_dyadicCell d j κ)).trans ?_
      rw [volume_dyadicCell, ← ENNReal.ofReal_mul hqh'0]
    calc (N.choose (bulkCap K u M N j + 1) : ℝ≥0∞) *
          (ENNReal.ofReal E * refLaw q (dyadicCell d j κ)) ^ (bulkCap K u M N j + 1)
        ≤ (N.choose (bulkCap K u M N j + 1) : ℝ≥0∞) *
          (ENNReal.ofReal E * ENNReal.ofReal (qh' * (((2 : ℝ) ^ j)⁻¹) ^ d)) ^
            (bulkCap K u M N j + 1) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hE.le, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        simp only [D₀]
        ring_nf
  -- one level
  have hlevel : ∀ j : ℕ,
      P (⋃ κ ∈ cellBox d R j, {X : ParticleConfig d N | bulkCap K u M N j <
          (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card}) ≤
        ENNReal.ofReal (cN * ρ ^ j) := by
    intro j
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => hcell j κ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [card_cellBox]
    set k := bulkCap K u M N j
    have hkM : M ≤ k := le_max_left _ _
    have hk2 : ⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ ≤ k := le_max_right _ _
    have hkK : K * N * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk2)
    have hlb := level_bound d hud hKpos hD₀ hKD M N k j (by omega) hkM hkK
    have hR0 : (0 : ℝ) ≤ (2 * (R : ℝ)) ^ d := by positivity
    calc (2 * (R : ℝ)) ^ d * ((2 : ℝ) ^ j) ^ d *
          ((N.choose (k + 1) : ℝ) * (D₀ * (((2 : ℝ) ^ j)⁻¹) ^ d) ^ (k + 1))
        = (2 * (R : ℝ)) ^ d * (((2 : ℝ) ^ j) ^ d *
          ((N.choose (k + 1) : ℝ) * (D₀ * (((2 : ℝ) ^ j)⁻¹) ^ d) ^ (k + 1))) := by ring
      _ ≤ (2 * (R : ℝ)) ^ d * ((K * N) ^ (-(1 / 2 : ℝ)) * ρ ^ j) :=
          mul_le_mul_of_nonneg_left hlb hR0
      _ = cN * ρ ^ j := by simp only [cN]; ring
  -- all levels
  have hsum : Summable fun j : ℕ => cN * ρ ^ j := (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hall : P (⋃ j : ℕ, ⋃ κ ∈ cellBox d R j, {X : ParticleConfig d N | bulkCap K u M N j <
      (Finset.univ.filter fun l => ParticlePosition X l ∈ dyadicCell d j κ).card}) ≤
        ENNReal.ofReal (cN / (1 - ρ)) := by
    refine (measure_iUnion_le _).trans ?_
    refine (ENNReal.tsum_le_tsum hlevel).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum, tsum_mul_left,
      tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hcN_lt : cN < ε * (1 - ρ) / 2 := hN₂ N hN2
  have hcN' : cN / (1 - ρ) ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have htot : P (bulkGood d s K u M N)ᶜ ≤ ENNReal.ofReal ε := by
    refine (measure_mono (bad_subset s K u M)).trans ((measure_union_le _ _).trans ?_)
    calc _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (cN / (1 - ρ)) := add_le_add hext hall
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact ENNReal.toReal_le_of_le_ofReal hε.le htot

end RieszPoincare.Providers.EuclidBulk
