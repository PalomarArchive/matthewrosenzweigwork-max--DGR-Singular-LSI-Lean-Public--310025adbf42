import RieszPoincare.Providers.BPExclusion.Level
import RieszPoincare.Providers.WholeMicroLevel.Main
import RieszPoincare.Providers.BoundedProfile.Interfaces

set_option autoImplicit false

/-!
# `thm:boundedprofile#microscopic-exclusion` (source L4130–L4161)

PROVIDER THEOREM `bpMicroExclusion : BoundedProfile.BPMicroExclusionStmt`.

Route (source L4130–L4161, "The microscopic sum"): the conditional dilute-cube estimate of
`sec:Rlocal` is applied at every tile with no spatial window; the one-body oscillation on a cube
of half-side `ρ` is `≤ L·2√d ρ` from `‖∇b‖∞ ≤ L` (uniform in location, L4131–L4132); the
indicator `m' > k(r)` is retained in the conditional probability error (`perWidth_big_le`), and by
bounded overlap at most `5^d N/(k(r)+1) ≤ r^{-u}` tiles carry that many mobile labels
(`level_sum_big`).  Per level (`bpMicroLevel`, helper with a distinct name):
`ν(F(r)) ≤ C ℓ² ℰ + C r^{-2d} [C (r/ℓ)^{d-u}]^M E[f²]`
(the source's `C r^{-u}(ℓ/r)^d` is bounded by `C r^{-2d}`, using `ℓ ≤ 1`, `u < d`, `r ≤ 1`).
With `M₁ = ⌈2d/((1−α)(d−u))⌉ + 1` the exponent `ε = (1−α)(d−u)M − 2d > 0`, and the dyadic sums
are bounded as in the audited `WholeMicro.micro_of_steps` (`ℰ → 0`; tail of `∑ r^ε`).

Reused by import (audited, unchanged): `WholeMicro.{widths, exteriorField, applyDilute,
violationProb}`, `WholeMicroLevel.{micro_small, lam_le, mBef_le}`, the scale lemmas of
`WholeMicro.Assembly`, `WholeRmeso.isProbability_of_norm`.  The th:whole per-level assembly
`WholeMicroLevel.microLevel` / `micro_pw` is NOT reused: it consumes `RlocalWell` (`D²V ≤ ΛI`,
`|∇V| ≤ Λ⟨x⟩`) and the window `{A ≤ T}`.  Where these enter there: `micro_pw` uses `RlocalWell`

§4), with `|c| ≤ C_T J` from the window; `{A ≤ T}` also bounds the number of window tiles.  Here `b` is `L`-Lipschitz (`BPClass`), so the oscillation
bound `L·2√dρ` needs no window, and the tile count is replaced by the retained indicator.  Neither
alternative (Hessian / modulus), the PI constant `C₁`, nor smoothness of `b` beyond continuity is
used (the source's micro sum uses only bounded log gradient).
-/

open MeasureTheory Real Filter Topology
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.BPExclusion

open RieszPoincare.Providers.WholeMicroLevel
open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.BoundedProfile (bpLaw bpRef)

variable {d : ℕ}

/-- `F(2^{-j})` without a spatial window. -/
def bpLevelEvent {N : ℕ} (K u : ℝ) (M j : ℕ) : Set (ParticleConfig d N) :=
  {X | FirstViolation K u M j X}

/-- **Covering by violating tiles** (L4132–L4133): if every coordinate of every position is
`≤ R` in absolute value, a first violation at level `j` lies in a violating tile of
`tileBox d i R`. -/
lemma exists_tileViol_bounded {u K : ℝ} {M N i j : ℕ} (hij : i ≤ j) {R : ℝ}
    {X : ParticleConfig d N} (hR : ∀ a k, |ParticlePosition X a k| ≤ R)
    (hX : ∃ κ : Fin d → ℤ, bulkCap K u M N j < cellCount j κ X) :
    ∃ τ ∈ tileBox d i R, tileViol K u M N i j τ X := by
  classical
  obtain ⟨κ', hκ'⟩ := hX
  have hpos : cellCount j κ' X ≠ 0 := by omega
  unfold cellCount at hpos
  obtain ⟨a₀, ha₀⟩ := Finset.card_ne_zero.1 hpos
  have ha₀' : dyadicIndex j (ParticlePosition X a₀) = κ' := (Finset.mem_filter.1 ha₀).2
  refine ⟨dyadicIndex i (ParticlePosition X a₀), dyadicIndex_mem_tileBox fun k => hR a₀ k, κ', ?_⟩
  refine lt_of_lt_of_le hκ' (le_of_eq ?_)
  unfold cellCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨h, dyadicIndex_nest hij (h.trans ha₀'.symm)⟩
  · exact fun h => h.1

/-- Compactly supported tests vanish outside a coordinate box. -/
lemma exists_coord_bound {N : ℕ} {f : ParticleConfig d N → ℝ} (hfc : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ X, f X ≠ 0 → ∀ a k, |ParticlePosition X a k| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hfc.isCompact.isBounded.exists_norm_le
  refine ⟨max R₀ 0, le_max_right _ _, fun X hX a k => ?_⟩
  have h1 : ‖X‖ ≤ R₀ := hR₀ X (subset_tsupport f hX)
  have h2 : ‖X (a, k)‖ ≤ ‖X‖ := PiLp.norm_apply_le X (a, k)
  rw [Real.norm_eq_abs] at h2
  have e : ParticlePosition X a k = X (a, k) := rfl
  rw [e]
  linarith [le_max_left R₀ 0]

/-- `N/(k(r)+1) ≤ r^{-d}` for `K ≥ 1`, `u ≤ d`. -/
lemma natCast_div_bulkCap_le {K u : ℝ} (hK : 1 ≤ K) (hud : u ≤ d) (M N j : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) / ((bulkCap K u M N j : ℕ) + 1) ≤ (side j)⁻¹ ^ d := by
  have hr0 := side_pos j
  have hr1 := side_le_one j
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : side j ^ (d : ℝ) ≤ side j ^ u := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hud
  rw [Real.rpow_natCast] at h1
  have h2 : K * N * side j ^ u ≤ (bulkCap K u M N j : ℝ) := by
    unfold bulkCap
    have := Nat.le_ceil (K * N * (((2 : ℝ) ^ j)⁻¹) ^ u)
    have h3 : ((⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ : ℕ) : ℝ) ≤
        ((max M ⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    exact this.trans h3
  have hu0 : 0 ≤ side j ^ u := Real.rpow_nonneg hr0.le _
  have h4 : N * side j ^ d ≤ (bulkCap K u M N j : ℝ) + 1 := by
    have : (N : ℝ) * side j ^ u ≤ K * N * side j ^ u := by
      have := mul_le_mul_of_nonneg_right hK (mul_nonneg hN0.le hu0)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hN0.le]
  have hd0 : 0 < side j ^ d := pow_pos hr0 d
  rw [div_le_iff₀ (by positivity), inv_pow]
  calc (N : ℝ) = N * side j ^ d * (side j ^ d)⁻¹ := by field_simp
    _ ≤ ((bulkCap K u M N j : ℝ) + 1) * (side j ^ d)⁻¹ :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (side j ^ d)⁻¹ * ((bulkCap K u M N j : ℝ) + 1) := by ring

/-- **Per-level microscopic display without a window** (L4130–L4139; helper with a distinct
name, NOT the source node's conclusion).  For `D/((D+1)u−s) < z < η < 1/u`, `α = z/η`, `M ≥ 1`,
`K > 1`: for all large `N`, `β ∈ [0,B]`, continuous `L`-Lipschitz `b`, symmetric smooth compactly
supported `f`, and retained `r = 2^{-j} ≤ N^{-η}`:
`E_P[f² 1_{F(r)}] ≤ C ℓ² ℰ(f) + C r^{-2d} [C (r/ℓ)^{d-u}]^M E_P[f²]`. -/
theorem bpMicroLevel {s bds B L : ℝ} (hd : 2 ≤ d) (hs1 : (d : ℝ) - 2 < s) (hsd : s < d)
    (hb : 0 < bds) (hL : 0 ≤ L) {z η : ℝ}
    (hz : (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < z) (hzη : z < η)
    (hη : η < 1 / wholeU d s) {M : ℕ} (hM1 : 1 ≤ M) {K : ℝ} (hK : 1 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, Continuous b → LipschitzWith L.toNNReal b →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → SymmetricTest f →
    ∀ j : ℕ, Retained s N j → side j ≤ (N : ℝ) ^ (-η) →
      ∫ X in bpLevelEvent K (wholeU d s) M j, f X ^ 2 ∂bpLaw d N s bds β b ≤
        C * ell (z / η) j ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) f +
        C * (side j)⁻¹ ^ (2 * d) *
          (C * (side j / ell (z / η) j) ^ ((d : ℝ) - wholeU d s)) ^ M *
            ∫ X, f X ^ 2 ∂bpLaw d N s bds β b := by
  set u := wholeU d s with hu
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hsu : s < u := by rw [hu, wholeU]; linarith
  have hud : u < d := by rw [hu, wholeU]; linarith
  have hu0 : 0 < u := by linarith
  have hden : 0 < (2 * s + 4) * u - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hden) hz
  have hη0 : 0 < η := hz0.trans hzη
  set α := z / η with hα
  have hα0 : 0 < α := div_pos hz0 hη0
  have hα1 : α < 1 := (div_lt_one hη0).2 hzη
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨c₀, C₁, hc₀, hC₁, hW⟩ := widths d u K α 5 M hu0.le hK0 hα0 hα1 (le_refl _)
  obtain ⟨Cef, hCef, hEF⟩ := exteriorField d s K M hd hs1 hsd hK0 α 5 c₀ C₁ hα0 hα1 le_rfl hc₀ hC₁
  obtain ⟨Cad, hCad, hAD⟩ := applyDilute d s 1 hd hs hsd zero_le_one
  obtain ⟨Cv, hCv, hVP⟩ := violationProb d u K M hu0 (by linarith) hM1 C₁ Cad hC₁ hCad
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hsd0 := Real.sqrt_nonneg (d : ℝ)
  set Kv := L * (4 * Real.sqrt d) with hKv
  have hKv0 : 0 ≤ Kv := by positivity
  set K₀ := bds * B' * C₁ ^ (2 * s + 4) + C₁ * bds * B' * Cef * (2 + M) + C₁ * Kv with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hdu : 0 < (d : ℝ) - u := by linarith
  set ε := min (1 / 2) (min ((1 / Cv) ^ (1 / ((d : ℝ) - u))) (1 / (2 * (K₀ + 1)))) with hε
  have hCv0 : 0 < Cv := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ (1 / Cv) ^ (1 / ((d : ℝ) - u)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / (2 * (K₀ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hK₀ε : K₀ * ε ≤ 1 / 2 := by
    calc K₀ * ε ≤ K₀ * (1 / (2 * (K₀ + 1))) := mul_le_mul_of_nonneg_left hε3 hK₀0
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨N₁, hsmall⟩ := micro_small hd hs1 hsd hz hzη hη ε hε0
  set C := max (max (64 * Cad * 5 ^ d) (4 * 5 ^ d * Cv)) Cv with hC
  refine ⟨C, le_trans hCv0.le (le_max_right _ _), max N₁ 2, ?_⟩
  intro N hN hN2 β hβ hβB b hbc hbL f hf hfc hfs j hret hrj
  have hlaw : bpLaw d N s bds β b = wholeLaw d N s bds β (fun x => -b x) := rfl
  rw [hlaw]
  set V : OneParticle d → ℝ := fun x => -b x with hVdef
  have hVc : Continuous V := hbc.neg
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have := wholeLaw_isFinite (d := d) (N := N) (by omega) hN1 hs hb.le hβ V
  obtain ⟨hr, hQ, hJm⟩ := hsmall N (le_trans (le_max_left _ _) hN) hN1 j hret hrj
  set i := tileLevel α j with hi
  have hij : i ≤ j := tileLevel_le hα0.le hα1.le j
  set ℓ := ell α j with hℓ
  have hℓi : ℓ = side i := rfl
  have hℓ0 : 0 < ℓ := ell_pos α j
  have hℓ1 : ℓ ≤ 1 := ell_le_one α j
  set m := mEll N u ℓ with hm
  have hm1 : 1 ≤ m := by
    have : 0 ≤ (N : ℝ) * ℓ ^ u := mul_nonneg hN0.le (Real.rpow_nonneg hℓ0.le _)
    rw [hm, mEll]; linarith
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hj : j = 0 := by omega
    have h1 : side j = 1 := by rw [hj]; simp [side]
    have h2 : (N : ℝ) ^ (-η) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by linarith)
    linarith
  have h2r : 2 * side j ≤ ℓ := by
    have := (div_le_iff₀ hℓ0).1 (hr.trans hε1); linarith
  have hbase : Cv * (side j / side i) ^ ((d : ℝ) - u) ≤ 1 := by
    have h1 : (side j / ℓ) ^ ((d : ℝ) - u) ≤ ((1 / Cv) ^ (1 / ((d : ℝ) - u))) ^ ((d : ℝ) - u) :=
      Real.rpow_le_rpow (div_nonneg (side_pos j).le hℓ0.le) (hr.trans hε2) hdu.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdu.ne', Real.rpow_one] at h1
    rw [← hℓi]
    calc Cv * (side j / ℓ) ^ ((d : ℝ) - u) ≤ Cv * (1 / Cv) := mul_le_mul_of_nonneg_left h1 hCv0.le
      _ = 1 := by field_simp
  have hNℓ : 0 < (N : ℝ) * ℓ ^ s := mul_pos hN0 (Real.rpow_pos_of_pos hℓ0 s)
  have hQ0' : 0 ≤ m ^ (2 * s + 4) / (N * ℓ ^ s) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) hNℓ.le
  have hmu : (N : ℝ) * ℓ ^ u ≤ m := by rw [hm, mEll]; linarith
  -- the coordinate box of the support of `f`
  obtain ⟨R, hR0, hRf⟩ := exists_coord_bound hfc
  set p := Cv * (side i / side j) ^ d * (Cv * (side j / side i) ^ ((d : ℝ) - u)) ^ M with hp
  have hp0 : 0 ≤ p := by
    rw [hp]
    have := (side_pos i).le; have := (side_pos j).le
    have : 0 ≤ (side j / side i) ^ ((d : ℝ) - u) := Real.rpow_nonneg (by positivity) _
    positivity
  have hQε' : bds * B' * C₁ ^ (2 * s + 4) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) ≤ 1 := by
    have h1 : bds * B' * C₁ ^ (2 * s + 4) ≤ K₀ := by
      have : 0 ≤ C₁ * bds * B' * Cef * (2 + M) := by positivity
      have : 0 ≤ C₁ * Kv := mul_nonneg hC₁ hKv0
      rw [hK₀]; linarith
    have h2 := mul_le_mul h1 hQ hQ0' hK₀0
    linarith
  have hlam : ∀ w : ℝ, ℓ ≤ w → ∀ n : ℕ, (n : ℝ) ≤ C₁ * m →
      bds * β / N * (n : ℝ) ^ (2 * s + 4) ≤ w ^ s := fun w hw n hn =>
    lam_le hb hβ hβB' hN0 hC₁ hm1 hℓ0 hw hs (Nat.cast_nonneg n) hn hQε'
  set Bef := Cef * (m ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s) with hBef
  have hBef0 : 0 ≤ Bef := by
    rw [hBef]
    have h1 : 0 ≤ m ^ (s + 1) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ ℓ ^ (u - s) := Real.rpow_nonneg hℓ0.le _
    have h3 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h4 : 0 ≤ Cef * (m ^ (s + 1) + M) := mul_nonneg hCef (add_nonneg h1 h3)
    exact add_nonneg (div_nonneg h4 hNℓ.le) (mul_nonneg hCef h2)
  have hmBef : m * Bef ≤ Cef * (2 + M) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) :=
    mBef_le M hN0 hm1 hℓ0 hs hCef hmu
  -- the one-body oscillation from `‖∇b‖∞ ≤ L` (L4131–L4132)
  have hVosc : ∀ (c : OneParticle d) (ρ : ℝ), 0 ≤ ρ → ∀ y y' : OneParticle d,
      y ∈ closedCube c ρ → y' ∈ closedCube c ρ → V y - V y' ≤ L * (2 * Real.sqrt d * ρ) := by
    intro c ρ hρ y y' hy hy'
    have h1 := hbL.dist_le_mul y' y
    rw [Real.coe_toNNReal _ hL, Real.dist_eq, dist_eq_norm] at h1
    have hyy : ‖y' - y‖ ≤ 2 * Real.sqrt d * ρ := by
      calc ‖y' - y‖ = ‖(y' - c) - (y - c)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖y' - c‖ + ‖y - c‖ := norm_sub_le _ _
        _ ≤ Real.sqrt d * ρ + Real.sqrt d * ρ := add_le_add
            (norm_sub_le_of_mem_closedCube hρ hy') (norm_sub_le_of_mem_closedCube hρ hy)
        _ = 2 * Real.sqrt d * ρ := by ring
    have h2 : V y - V y' = b y' - b y := by simp only [hVdef]; ring
    rw [h2]
    calc b y' - b y ≤ |b y' - b y| := le_abs_self _
      _ ≤ L * ‖y' - y‖ := h1
      _ ≤ L * (2 * Real.sqrt d * ρ) := mul_le_mul_of_nonneg_left hyy hL
  -- applying `level_sum_big`
  have hlevel := level_sum_big (P := wholeLaw d N s bds β V) hf hfc
    (ev := bpLevelEvent K u M j) (i := i) (tileBox d i R)
    (fun τ w X => permitted K u M N j (cellCenter i τ) (w / 2) (5 * ell α j / 2)
      (c₀ * ell α j / mEll N u (ell α j)) (C₁ * mEll N u (ell α j)) X)
    (fun τ X => tileViol K u M N i j τ X)
    (fun τ => measurableSet_permitted K u M N j (cellCenter i τ) _ _ _)
    (fun τ => (measurable_tileViol K u M N i j τ N).setOf) hCad hp0 (bulkCap K u M N j) ?cov ?pw
  case cov =>
    intro X hX hfX
    obtain ⟨τ, hτ, hv⟩ := exists_tileViol_bounded hij (hRf X hfX) hX.1
    exact ⟨τ, hτ, hv, hW N j hj1 X hX.2 (cellCenter i τ)⟩
  case pw =>
    intro τ _ w hw
    have hw' : w ∈ Set.Icc (3 * ℓ) (4 * ℓ) := by rw [hℓi]; exact hw
    have hw4 : w ≤ 4 * ℓ := hw'.2
    have hw0 : 0 < w := by linarith [hw'.1]
    set Bv := L * (2 * Real.sqrt d * (w / 2)) with hBv
    have hBv0 : 0 ≤ Bv := by
      have : 0 ≤ 2 * Real.sqrt d * (w / 2) := by positivity
      exact mul_nonneg hL this
    have hmBv : m * Bv ≤ Kv * (JJ j * (m * ℓ)) := by
      have e1 : Bv = L * Real.sqrt d * w := by rw [hBv]; ring
      have e2 : Kv * ℓ = L * Real.sqrt d * (4 * ℓ) := by rw [hKv]; ring
      have h1 : Bv ≤ Kv * ℓ := by
        rw [e1, e2]; exact mul_le_mul_of_nonneg_left hw4 (mul_nonneg hL hsd0)
      have h2 : Kv * ℓ ≤ Kv * (JJ j * ℓ) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hℓ0.le (one_le_JJ j)) hKv0
      calc m * Bv ≤ m * (Kv * (JJ j * ℓ)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
        _ = Kv * (JJ j * (m * ℓ)) := by ring
    have htot : C₁ * m * (bds * B' * Bef + Bv) ≤ 1 := by
      have e : C₁ * m * (bds * B' * Bef + Bv) =
          C₁ * bds * B' * (m * Bef) + C₁ * (m * Bv) := by ring
      rw [e]
      have hA0 : 0 ≤ C₁ * bds * B' := by positivity
      have hA1 : 0 ≤ C₁ * bds * B' * Cef * (2 + M) := by positivity
      have t1 := mul_le_mul_of_nonneg_left hmBef hA0
      have t2 := mul_le_mul_of_nonneg_left hmBv hC₁
      have t3 := mul_le_mul_of_nonneg_left hQ hA1
      have t4 := mul_le_mul_of_nonneg_left hJm (mul_nonneg hC₁ hKv0)
      have t5 : (C₁ * bds * B' * Cef * (2 + M) + C₁ * Kv) * ε ≤ K₀ * ε := by
        apply mul_le_mul_of_nonneg_right _ hε0.le
        have : 0 ≤ bds * B' * C₁ ^ (2 * s + 4) := by positivity
        rw [hK₀]; linarith
      have e1 : C₁ * bds * B' * (Cef * (2 + M) * (m ^ (2 * s + 4) / (N * ℓ ^ s))) =
          C₁ * bds * B' * Cef * (2 + M) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) := by ring
      have e2 : C₁ * (Kv * (JJ j * (m * ℓ))) = C₁ * Kv * (JJ j * (m * ℓ)) := by ring
      have e3 : (C₁ * bds * B' * Cef * (2 + M) + C₁ * Kv) * ε =
          C₁ * bds * B' * Cef * (2 + M) * ε + C₁ * Kv * ε := by ring
      linarith
    refine perWidth_big_le hd hN1 hs hb hβ hβB' hVc hf hfc hfs τ
      (by linarith [hw.1, side_pos i] : side i ≤ w)
      (Bef := Bef) (Bv := Bv) hCad hp0 hBef0 hBv0 ?_ ?_ ?_ ?_ htot
    · intro n hn1 hn Φ hΦm hosc
      have hlam0 : 0 ≤ bds * β / N := by positivity
      exact hAD n hn1 _ w (bds * β / N) hw0 hlam0 (hlam w (by linarith [hw'.1]) n hn) Φ hΦm hosc
    · intro n hn ψ hψm hψ0 hdens
      have hn' : (n : ℝ) ≤ C₁ * mEll N u (side i) := by rw [← hℓi]; exact hn
      have h := hVP N n i j hij τ _ w (by linarith [hw.1]) hn' hbase ψ hψm hψ0 hdens
      convert h using 4
      ext Y
      simp only [Set.mem_ofPred_eq, tileViol]
    · intro Z hZ y y' hy hy'
      exact hEF N j hN1 hj1 h2r _ w hw' Z hZ y y' hy hy'
    · intro y y' hy hy'
      exact hVosc _ (w / 2) (by linarith) y y' hy hy'
  -- the final constants
  refine hlevel.trans ?_
  rw [hℓi]
  have hsi : 0 < side i := side_pos i
  have hsj : 0 < side j := side_pos j
  have hE : 0 ≤ PhysicalEnergy (wholeLaw d N s bds β V) f := integral_nonneg fun X => sq_nonneg _
  have hQ0 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw d N s bds β V := integral_nonneg fun X => sq_nonneg _
  set x := (side j / side i) ^ ((d : ℝ) - u) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (div_nonneg hsj.le hsi.le) _
  have h1 : 64 * Cad * 5 ^ d * side i ^ 2 * PhysicalEnergy (wholeLaw d N s bds β V) f ≤
      C * side i ^ 2 * PhysicalEnergy (wholeLaw d N s bds β V) f := by
    have h64 : 64 * Cad * 5 ^ d ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hnn : 0 ≤ side i ^ 2 * PhysicalEnergy (wholeLaw d N s bds β V) f :=
      mul_nonneg (sq_nonneg _) hE
    calc 64 * Cad * 5 ^ d * side i ^ 2 * PhysicalEnergy (wholeLaw d N s bds β V) f
        = (64 * Cad * 5 ^ d) * (side i ^ 2 * PhysicalEnergy (wholeLaw d N s bds β V) f) := by
          ring
      _ ≤ C * (side i ^ 2 * PhysicalEnergy (wholeLaw d N s bds β V) f) :=
          mul_le_mul_of_nonneg_right h64 hnn
      _ = _ := by ring
  have hNk := natCast_div_bulkCap_le hK.le hud.le M N j hN1
  have h2 : 4 * p * (5 ^ d * N / ((bulkCap K u M N j : ℕ) + 1)) ≤
      C * (side j)⁻¹ ^ (2 * d) * (C * x) ^ M := by
    have hCv' : Cv ≤ C := le_max_right _ _
    have hC4 : 4 * 5 ^ d * Cv ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hpow : (Cv * x) ^ M ≤ (C * x) ^ M :=
      pow_le_pow_left₀ (mul_nonneg hCv0.le hx0) (mul_le_mul_of_nonneg_right hCv' hx0) M
    have hij' : (side i / side j) ^ d ≤ (side j)⁻¹ ^ d := by
      refine pow_le_pow_left₀ (div_nonneg hsi.le hsj.le) ?_ d
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 hsj.le) (side_le_one i)
    have hinv0 : 0 ≤ (side j)⁻¹ ^ d := pow_nonneg (inv_nonneg.2 hsj.le) d
    have hq0 : 0 ≤ (N : ℝ) / ((bulkCap K u M N j : ℕ) + 1) := by positivity
    have hpw0 : 0 ≤ (Cv * x) ^ M := pow_nonneg (mul_nonneg hCv0.le hx0) M
    have e : 4 * p * (5 ^ d * N / ((bulkCap K u M N j : ℕ) + 1)) =
        (4 * 5 ^ d * Cv) * ((side i / side j) ^ d *
          ((N : ℝ) / ((bulkCap K u M N j : ℕ) + 1))) * (Cv * x) ^ M := by
      rw [hp]; ring
    have e2 : (side j)⁻¹ ^ (2 * d) = (side j)⁻¹ ^ d * (side j)⁻¹ ^ d := by
      rw [two_mul, pow_add]
    rw [e, e2]
    have hm2 : (side i / side j) ^ d * ((N : ℝ) / ((bulkCap K u M N j : ℕ) + 1)) ≤
        (side j)⁻¹ ^ d * (side j)⁻¹ ^ d := mul_le_mul hij' hNk hq0 hinv0
    calc (4 * 5 ^ d * Cv) * ((side i / side j) ^ d *
          ((N : ℝ) / ((bulkCap K u M N j : ℕ) + 1))) * (Cv * x) ^ M
        ≤ C * ((side j)⁻¹ ^ d * (side j)⁻¹ ^ d) * (C * x) ^ M := by
          gcongr
      _ = C * ((side j)⁻¹ ^ d * (side j)⁻¹ ^ d) * (C * x) ^ M := rfl
  have h3 := mul_le_mul_of_nonneg_right h2 hQ0
  linarith

end RieszPoincare.Providers.BPExclusion
