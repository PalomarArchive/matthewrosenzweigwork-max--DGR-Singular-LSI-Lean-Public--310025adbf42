import RieszPoincare.Providers.WholeFixed.CellTest

set_option autoImplicit false

/-!
# Fixed-scale exclusion from a bounded limiting density (`sec:closeeu`, L3357–L3363)

`tendsto_fixedScale_of_empirical`: if the empirical measures under `ν_k` converge in probability
(against every bounded continuous test) to `ρ dx` with `ρ ≤ Kρ < K`, then
`ν_k({A ≤ T} ∩ ⋃_{r > r₀} F(r)) → 0`.

Route (source L3357–L3363): on `{A ≤ T}` a cell carrying more than `K N r^u ≥ K N r₀^u` labels
lies within the radius `R = max 0 (T − a⁻¹ log(K r₀^u))` (centre bound from
`N⁻¹∑ e^{a⟨xᵢ⟩} ≤ e^{aT}`), so only finitely many cells of side `r > r₀` can violate; each is
majorized by a continuous `φ` with `∫ φρ ≤ Kρ (r+2δ)^d < K r^u`, and a violation forces
`⟨μ_N, φ⟩ − ∫ φ ρ > K r^u − ∫ φρ > 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszPoincare.Providers.WholeFixed

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain RieszPoincare.EuclidMacro
open RieszPoincare.WholeTail

variable {d : ℕ}

lemma norm_le_bracket (x : OneParticle d) : ‖x‖ ≤ bracket x := by
  unfold bracket
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- `A ≤ T` gives `∑ᵢ e^{a⟨xᵢ⟩} ≤ N e^{aT}`. -/
lemma softmaxNorm_le_of_logMax_le {N : ℕ} (hN : 0 < N) {a T : ℝ} (ha : 0 < a)
    (X : ParticleConfig d N) (h : logMax a X ≤ T) :
    softmaxNorm a (radii X) ≤ N * Real.exp (a * T) := by
  have hS := softmaxNorm_pos hN a (radii X)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold logMax at h
  have h1 : Real.log (softmaxNorm a (radii X) / N) ≤ a * T := by
    rw [inv_mul_le_iff₀ ha] at h; exact h
  rw [Real.log_le_iff_le_exp (div_pos hS hNr), div_le_iff₀ hNr] at h1
  linarith

/-- Centre bound: if every label in the cell has `|xᵢ| ≥ R`, then `#(cell) e^{aR} ≤ N e^{aT}`
on `{A ≤ T}`. -/
lemma cellCount_mul_exp_le {N : ℕ} (hN : 0 < N) {a T R : ℝ} (ha : 0 < a)
    (X : ParticleConfig d N) (hA : logMax a X ≤ T) (j : ℕ) (κ : Fin d → ℤ)
    (hfar : ∀ i, dyadicIndex j (ParticlePosition X i) = κ → R ≤ ‖ParticlePosition X i‖) :
    (cellCount j κ X : ℝ) * Real.exp (a * R) ≤ N * Real.exp (a * T) := by
  refine le_trans ?_ (softmaxNorm_le_of_logMax_le hN ha X hA)
  unfold cellCount softmaxNorm radii
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  calc ∑ i ∈ Finset.univ.filter (fun i => dyadicIndex j (ParticlePosition X i) = κ),
        ((1 : ℕ) : ℝ) * Real.exp (a * R)
      ≤ ∑ i ∈ Finset.univ.filter (fun i => dyadicIndex j (ParticlePosition X i) = κ),
          Real.exp (a * bracket (ParticlePosition X i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Nat.cast_one, one_mul]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          ((hfar i (Finset.mem_filter.1 hi).2).trans (norm_le_bracket _)) ha.le)
    _ ≤ ∑ i, Real.exp (a * bracket (ParticlePosition X i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => (Real.exp_pos _).le

lemma abs_dyadicIndex_le (j : ℕ) (x : OneParticle d) (l : Fin d) :
    |(dyadicIndex j x l : ℝ)| ≤ 2 ^ j * ‖x‖ + 1 := by
  have h1 := Int.floor_le ((2 : ℝ) ^ j * x l)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ j * x l)
  have hx : |x l| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x l
    rwa [Real.norm_eq_abs] at this
  have hp : (0 : ℝ) ≤ 2 ^ j := by positivity
  have h3 : |(2 : ℝ) ^ j * x l| ≤ 2 ^ j * ‖x‖ := by
    rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left hx hp
  rw [abs_le] at h3 ⊢
  simp only [dyadicIndex]
  constructor <;> linarith

/-- **Fixed scales from the limiting density** (L3357–L3363). -/
theorem tendsto_fixedScale_of_empirical {s K u : ℝ} (M : ℕ) {a T r₀ : ℝ} (ha : 0 < a)
    (hr₀ : 0 < r₀) (hu0 : 0 < u) (hud : u ≤ d) {Kρ : ℝ} (hK : Kρ < K)
    (N : ℕ → ℕ) (hN : ∀ k, 0 < N k) (ν : ∀ k, Measure (ParticleConfig d (N k)))
    (ρ : OneParticle d → ℝ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρK : ∀ x, ρ x ≤ Kρ)
    (hconv : ∀ (φ : BoundedContinuousFunction (OneParticle d) ℝ) (ε : ℝ), 0 < ε →
      Tendsto (fun k => ν k {X | ε < |empiricalPairing X φ - ∫ x, φ x * ρ x|}) atTop (𝓝 0)) :
    Tendsto (fun k => ν k (fixedScaleEvent s K u M (N k) a T r₀)) atTop (𝓝 0) := by
  have hKρ0 : 0 ≤ Kρ := (hρ0 0).trans (hρK 0)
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
  let ε : ℕ × (Fin d → ℤ) → ℝ := fun p => K * (((2 : ℝ) ^ p.1)⁻¹) ^ u - ∫ x, φ p x * ρ x
  have hε : ∀ p, 0 < ε p := by
    intro p
    have h1 := integral_cellTest_mul_le (j := p.1) (κ := p.2) (hδpos p.1) hρ0 hρK
    have h2 := hδlt p.1
    simp only [ε, φ]; linarith
  have hsub : ∀ k, fixedScaleEvent s K u M (N k) a T r₀ ⊆
      ⋃ p ∈ S, {X | ε p < |empiricalPairing X (φ p) - ∫ x, φ p x * ρ x|} := by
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
    show ε (j, κ) < |empiricalPairing X (φ (j, κ)) - ∫ x, φ (j, κ) x * ρ x|
    have hemp := cellCount_le_empiricalPairing X j κ (δ j)
    have h7 : K * (((2 : ℝ) ^ j)⁻¹) ^ u < empiricalPairing X (φ (j, κ)) := by
      calc K * (((2 : ℝ) ^ j)⁻¹) ^ u = (N k : ℝ)⁻¹ * (K * N k * (((2 : ℝ) ^ j)⁻¹) ^ u) := by
            field_simp
        _ < (N k : ℝ)⁻¹ * cellCount j κ X := mul_lt_mul_of_pos_left hcount (inv_pos.2 hNk)
        _ ≤ empiricalPairing X (φ (j, κ)) := hemp
    rw [lt_abs]; left
    simp only [ε]
    linarith
  have hle : ∀ k, ν k (fixedScaleEvent s K u M (N k) a T r₀) ≤
      ∑ p ∈ S, ν k {X | ε p < |empiricalPairing X (φ p) - ∫ x, φ p x * ρ x|} :=
    fun k => (measure_mono (hsub k)).trans (measure_biUnion_finset_le S _)
  have hsum : Tendsto (fun k => ∑ p ∈ S,
      ν k {X | ε p < |empiricalPairing X (φ p) - ∫ x, φ p x * ρ x|}) atTop (𝓝 0) := by
    have := tendsto_finsetSum S (fun p _ => hconv (φ p) (ε p) (hε p))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k => zero_le) hle

end RieszPoincare.Providers.WholeFixed
