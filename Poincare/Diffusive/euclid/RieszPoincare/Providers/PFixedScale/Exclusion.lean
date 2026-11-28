import RieszPoincare.Providers.WholeFixed.Exclusion

set_option autoImplicit false

/-!
# Fixed-scale exclusion from upper cell bounds (`sec:closeeu`, L3357–L3363)

`tendsto_fixedScale_of_upper` (conditional helper, distinct name): the fixed-scale event has
vanishing `ν_k`-probability as soon as every cell test `φ` has `ν_k(⟨μ_N,φ⟩ > c) → 0` for
`c > Kρ (2^{-j}+2δ)^d`.  This replaces the deterministic-limit hypothesis of
`WholeFixed.tendsto_fixedScale_of_empirical`, so that random (non-unique) limits, as in §4.6 at
`α = 0`, can be used.

Provenance: copy-adapted from the same-root file
`RieszPoincare/Providers/WholeFixed/Exclusion.lean` (sha256
d689002d6b304a8da19cd48da8abba726acedaaa36f0e672c8c51b0d0ce97d37), lines 80–212

(1) name, docstring and hypotheses: `ρ, hρ0, hρK, hconv` replaced by `hKρ0 : 0 ≤ Kρ` and
`hup`; the line deriving `hKρ0` from `ρ` deleted; (2) the threshold `ε p` is now
`K (2^{-j})^u` (no `− ∫ φ ρ`), the positivity block `hε` deleted; (3) the bad events
`{ε p < |⟨μ_N,φ p⟩ − ∫ φ p ρ|}` become `{ε p < ⟨μ_N,φ p⟩}` (three occurrences), the final
membership step is `exact h7`; (4) `hconv (φ p) (ε p) (hε p)` becomes
`hup p.1 p.2 (δ p.1) (ε p) (hδpos p.1) (hδlt p.1)`.  Helper lemmas (`cellCount_mul_exp_le`,
`abs_dyadicIndex_le`, `cellTest`, `cellCount_le_empiricalPairing`) are imported, not copied.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszPoincare.Providers.PFixedScale

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain RieszPoincare.EuclidMacro
open RieszPoincare.WholeTail RieszPoincare.Providers.WholeFixed

variable {d : ℕ}

/-- **Fixed scales from upper cell bounds** (L3357–L3363), conditional helper: if for every
cell test `φ = cellTest j κ δ` and every `c > Kρ (2^{-j} + 2δ)^d` the probabilities
`ν_k(⟨μ_N, φ⟩ > c)` tend to `0`, then `ν_k({A ≤ T} ∩ ⋃_{r > r₀} F(r)) → 0` for `K > Kρ ≥ 0`. -/
theorem tendsto_fixedScale_of_upper {s K u : ℝ} (M : ℕ) {a T r₀ : ℝ} (ha : 0 < a)
    (hr₀ : 0 < r₀) (hu0 : 0 < u) (hud : u ≤ d) {Kρ : ℝ} (hKρ0 : 0 ≤ Kρ) (hK : Kρ < K)
    (N : ℕ → ℕ) (hN : ∀ k, 0 < N k) (ν : ∀ k, Measure (ParticleConfig d (N k)))
    (hup : ∀ (j : ℕ) (κ : Fin d → ℤ) (δ c : ℝ), 0 < δ →
      Kρ * (((2 : ℝ) ^ j)⁻¹ + 2 * δ) ^ d < c →
      Tendsto (fun k => ν k {X | c < empiricalPairing X (cellTest j κ δ)}) atTop (𝓝 0)) :
    Tendsto (fun k => ν k (fixedScaleEvent s K u M (N k) a T r₀)) atTop (𝓝 0) := by
  have hK0 : 0 < K := hKρ0.trans_lt hK
  -- finitely many levels
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hr₀ (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div_pow, one_div] at hJ
  have hlev : ∀ j : ℕ, r₀ < ((2 : ℝ) ^ j)⁻¹ → j < J := by
    intro j hj
    by_contra hge
    push Not at hge
    have : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ J)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hge)
    linarith
  -- the far radius
  set c0 := K * r₀ ^ u with hc0
  have hc0pos : 0 < c0 := mul_pos hK0 (Real.rpow_pos_of_pos hr₀ u)
  set R := max 0 (T - Real.log c0 / a) with hRdef
  have hR0 : 0 ≤ R := le_max_left _ _
  have hRexp : Real.exp (a * T) ≤ c0 * Real.exp (a * R) := by
    have h1 : a * T - Real.log c0 ≤ a * R := by
      have h := le_max_right 0 (T - Real.log c0 / a)
      have h2 : a * (T - Real.log c0 / a) ≤ a * R := mul_le_mul_of_nonneg_left h ha.le
      rwa [mul_sub, mul_div_cancel₀ _ ha.ne'] at h2
    calc Real.exp (a * T) = c0 * Real.exp (a * T - Real.log c0) := by
          rw [Real.exp_sub, Real.exp_log hc0pos]; field_simp
      _ ≤ c0 * Real.exp (a * R) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hc0pos.le
  set L : ℤ := ⌈(2 : ℝ) ^ J * R⌉ + 1 with hLdef
  have hL : (2 : ℝ) ^ J * R + 1 ≤ L := by
    rw [hLdef]; push_cast; linarith [Int.le_ceil ((2 : ℝ) ^ J * R)]
  -- per-level enlargement
  have hδex : ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧
      Kρ * (((2 : ℝ) ^ j)⁻¹ + 2 * δ) ^ d < K * (((2 : ℝ) ^ j)⁻¹) ^ u := by
    intro j
    set r := ((2 : ℝ) ^ j)⁻¹
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hlt : Kρ * (r + 2 * 0) ^ d < K * r ^ u := by
      rw [mul_zero, add_zero]
      have h1 : r ^ d ≤ r ^ u := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hud
      calc Kρ * r ^ d ≤ Kρ * r ^ u := mul_le_mul_of_nonneg_left h1 hKρ0
        _ < K * r ^ u := mul_lt_mul_of_pos_right hK (Real.rpow_pos_of_pos hr0 u)
    have hcont : Continuous fun δ : ℝ => Kρ * (r + 2 * δ) ^ d := by fun_prop
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Kρ * (r + 2 * δ) ^ d < K * r ^ u :=
      nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const hlt)
    obtain ⟨δ, hδ, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδpos, hδ⟩
  choose δ hδpos hδlt using hδex
  -- index set and bad events
  let S : Finset (ℕ × (Fin d → ℤ)) :=
    Finset.range J ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-L) L)
  let φ : ℕ × (Fin d → ℤ) → BoundedContinuousFunction (OneParticle d) ℝ :=
    fun p => cellTest p.1 p.2 (δ p.1)
  let ε : ℕ × (Fin d → ℤ) → ℝ := fun p => K * (((2 : ℝ) ^ p.1)⁻¹) ^ u
  have hsub : ∀ k, fixedScaleEvent s K u M (N k) a T r₀ ⊆
      ⋃ p ∈ S, {X | ε p < empiricalPairing X (φ p)} := by
    intro k X hX
    obtain ⟨hA, j, -, hj, ⟨κ, hκ⟩, -⟩ := hX
    have hjJ := hlev j hj
    have hNk : (0 : ℝ) < N k := by exact_mod_cast hN k
    have hcount : K * (N k) * (((2 : ℝ) ^ j)⁻¹) ^ u < cellCount j κ X := by
      have h1 : K * (N k) * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ (bulkCap K u M (N k) j : ℝ) := by
        unfold bulkCap
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      exact h1.trans_lt (by exact_mod_cast hκ)
    have hκS : κ ∈ Fintype.piFinset (fun _ => Finset.Icc (-L) L) := by
      rw [Fintype.mem_piFinset]
      by_contra hout
      push Not at hout
      obtain ⟨l, hl⟩ := hout
      have hlL : (L : ℝ) < |(κ l : ℝ)| := by
        have : L < |κ l| := by
          by_contra hc
          push Not at hc
          exact hl (Finset.mem_Icc.2 (abs_le.1 hc))
        rw [← Int.cast_abs]; exact_mod_cast this
      have hfar : ∀ i, dyadicIndex j (ParticlePosition X i) = κ →
          R ≤ ‖ParticlePosition X i‖ := by
        intro i hi
        have h1 := abs_dyadicIndex_le j (ParticlePosition X i) l
        rw [hi] at h1
        have hjJ' : (2 : ℝ) ^ j * R ≤ 2 ^ J * R :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjJ.le) hR0
        have h3 : (2 : ℝ) ^ j * R < 2 ^ j * ‖ParticlePosition X i‖ := by linarith
        exact (lt_of_mul_lt_mul_left h3 (by positivity)).le
      have hce := cellCount_mul_exp_le (hN k) ha X hA j κ hfar
      have hER := Real.exp_pos (a * R)
      have h4 : (cellCount j κ X : ℝ) ≤ N k * c0 := by
        have : (cellCount j κ X : ℝ) * Real.exp (a * R) ≤ (N k * c0) * Real.exp (a * R) := by
          calc (cellCount j κ X : ℝ) * Real.exp (a * R) ≤ N k * Real.exp (a * T) := hce
            _ ≤ N k * (c0 * Real.exp (a * R)) := mul_le_mul_of_nonneg_left hRexp hNk.le
            _ = (N k * c0) * Real.exp (a * R) := by ring
        exact le_of_mul_le_mul_right this hER
      have h5 : r₀ ^ u < (((2 : ℝ) ^ j)⁻¹) ^ u := Real.rpow_lt_rpow hr₀.le hj hu0
      have h6 : N k * c0 < K * (N k) * (((2 : ℝ) ^ j)⁻¹) ^ u := by
        rw [hc0]
        have := mul_lt_mul_of_pos_left h5 (mul_pos hK0 hNk)
        linarith
      linarith
    have hpS : (j, κ) ∈ S := Finset.mem_product.2 ⟨Finset.mem_range.2 hjJ, hκS⟩
    refine Set.mem_biUnion hpS ?_
    show ε (j, κ) < empiricalPairing X (φ (j, κ))
    have hemp := cellCount_le_empiricalPairing X j κ (δ j)
    have h7 : K * (((2 : ℝ) ^ j)⁻¹) ^ u < empiricalPairing X (φ (j, κ)) := by
      calc K * (((2 : ℝ) ^ j)⁻¹) ^ u = (N k : ℝ)⁻¹ * (K * N k * (((2 : ℝ) ^ j)⁻¹) ^ u) := by
            field_simp
        _ < (N k : ℝ)⁻¹ * cellCount j κ X := mul_lt_mul_of_pos_left hcount (inv_pos.2 hNk)
        _ ≤ empiricalPairing X (φ (j, κ)) := hemp
    exact h7
  have hle : ∀ k, ν k (fixedScaleEvent s K u M (N k) a T r₀) ≤
      ∑ p ∈ S, ν k {X | ε p < empiricalPairing X (φ p)} :=
    fun k => (measure_mono (hsub k)).trans (measure_biUnion_finset_le S _)
  have hsum : Tendsto (fun k => ∑ p ∈ S,
      ν k {X | ε p < empiricalPairing X (φ p)}) atTop (𝓝 0) := by
    have := tendsto_finsetSum S (fun p _ => hup p.1 p.2 (δ p.1) (ε p) (hδpos p.1) (hδlt p.1))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k => zero_le) hle

end RieszPoincare.Providers.PFixedScale
