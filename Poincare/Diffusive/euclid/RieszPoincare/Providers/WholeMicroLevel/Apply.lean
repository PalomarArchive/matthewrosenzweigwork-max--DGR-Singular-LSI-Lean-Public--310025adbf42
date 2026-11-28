import RieszPoincare.Providers.WholeMicroLevel.PerWidth
import RieszPoincare.Providers.WholeMicroLevel.Arith

set_option autoImplicit false

/-!
# The per-width estimate with the step constants (`sec:Rlocal#micro-exclusion`, L3262–L3307)

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper with a distinct name).

`micro_pw` instantiates `perWidth_le` with the conclusions of `ApplyDiluteStep` (`Θ = 1`),
`ViolationProbStep`, `ExteriorFieldStep` and `OneBodyOscStep` at one level, given the scale
smallness `m_ℓ^{2s+4}/(Nℓ^s) ≤ ε`, `J m_ℓ ℓ ≤ ε`, `K₀ ε ≤ 1/2` (total oscillation `≤ 1`).
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.EuclidBulkCore (labelGradSq)

variable {d N : ℕ}

open Classical in
theorem micro_pw (hd : 2 ≤ d) (hN1 : 1 ≤ N) {s b β B' Lam K u : ℝ} {M i j : ℕ} (hs : 0 < s)
    (hb : 0 < b) (hβ : 0 ≤ β) (hβB' : β ≤ B') (hLam : 0 < Lam) {V : OneParticle d → ℝ}
    (hV : RlocalWell d Lam V) {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfs : SymmetricTest f)
    {ℓ c₀ C₁ Cef Cad Cv Cw Kv K₀ ε R : ℝ} (hℓi : ℓ = side i) (hℓ1 : ℓ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hCef : 0 ≤ Cef) (hCad : 0 ≤ Cad) (hCv : 0 ≤ Cv) (hCw : 0 ≤ Cw)
    (hKv : Kv = Lam * (1 + Real.sqrt d * (Cw + 5)) * (4 * Real.sqrt d))
    (hK₀ : K₀ = b * B' * C₁ ^ (2 * s + 4) + C₁ * b * B' * Cef * (2 + M) + C₁ * Kv)
    (hε0 : 0 < ε) (hK₀ε : K₀ * ε ≤ 1 / 2) (hm1 : 1 ≤ mEll N u ℓ)
    (hQ : mEll N u ℓ ^ (2 * s + 4) / (N * ℓ ^ s) ≤ ε) (hJm : JJ j * (mEll N u ℓ * ℓ) ≤ ε)
    (hR0 : 0 ≤ R) (hRJ : R ≤ Cw * JJ j)
    (hbase : Cv * (side j / side i) ^ ((d : ℝ) - u) ≤ 1)
    (hlam : ∀ w : ℝ, ℓ ≤ w → ∀ n : ℕ, (n : ℝ) ≤ C₁ * mEll N u ℓ →
      b * β / N * (n : ℝ) ^ (2 * s + 4) ≤ w ^ s)
    (hmBef : mEll N u ℓ * (Cef * (mEll N u ℓ ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s)) ≤
      Cef * (2 + M) * (mEll N u ℓ ^ (2 * s + 4) / (N * ℓ ^ s)))
    (hBef0 : 0 ≤ Cef * (mEll N u ℓ ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s))
    (hAD : ∀ n : ℕ, 1 ≤ n → ∀ (c : OneParticle d) (w lam : ℝ), 0 < w → 0 ≤ lam →
      lam * (n : ℝ) ^ (2 * s + 4) ≤ w ^ s →
      ∀ Φ : ParticleConfig d n → ℝ, Measurable Φ →
        (∀ Y ∈ boxSet n c (w / 2), ∀ Y' ∈ boxSet n c (w / 2), Φ Y - Φ Y' ≤ 1) →
        (∀ h : ParticleConfig d n → ℝ, ContDiff ℝ 1 h →
            (∀ (σ : Equiv.Perm (Fin n)) (Y : ParticleConfig d n), h (relabel σ Y) = h Y) →
          ∫ Y in boxSet n c (w / 2), (h Y -
              (∫ Y' in boxSet n c (w / 2), h Y' * Real.exp (-(lam * pairE s Y') - Φ Y')) /
                ∫ Y' in boxSet n c (w / 2), Real.exp (-(lam * pairE s Y') - Φ Y')) ^ 2 *
              Real.exp (-(lam * pairE s Y) - Φ Y) ≤
            Cad * w ^ 2 * ∫ Y in boxSet n c (w / 2),
              ‖EuclideanGradient h Y‖ ^ 2 * Real.exp (-(lam * pairE s Y) - Φ Y)) ∧
        ∀ Y ∈ boxSet n c (w / 2), (w ^ d) ^ n * Real.exp (-(lam * pairE s Y) - Φ Y) ≤
          Cad * ∫ Y' in boxSet n c (w / 2), Real.exp (-(lam * pairE s Y') - Φ Y'))
    (hVP : ∀ (n : ℕ) (κ : Fin d → ℤ) (c : OneParticle d) (w : ℝ), 3 * side i ≤ w →
      (n : ℝ) ≤ C₁ * mEll N u (side i) → Cv * (side j / side i) ^ ((d : ℝ) - u) ≤ 1 →
      ∀ ψ : ParticleConfig d n → ℝ, Measurable ψ → (∀ Y, 0 ≤ ψ Y) →
        (∀ Y ∈ boxSet n c (w / 2), (w ^ d) ^ n * ψ Y ≤ Cad * ∫ Y' in boxSet n c (w / 2), ψ Y') →
        ∫ Y in boxSet n c (w / 2) ∩ {Y | ∃ κ' : Fin d → ℤ, bulkCap K u M N j <
            (Finset.univ.filter fun a => dyadicIndex j (ParticlePosition Y a) = κ' ∧
              dyadicIndex i (ParticlePosition Y a) = κ).card}, ψ Y ≤
          Cv * (side i / side j) ^ d * (Cv * (side j / side i) ^ ((d : ℝ) - u)) ^ M *
            ∫ Y in boxSet n c (w / 2), ψ Y)
    (hEF : ∀ (c : OneParticle d) (w : ℝ), w ∈ Set.Icc (3 * ℓ) (4 * ℓ) →
      ∀ X : ParticleConfig d N,
        permitted K u M N j c (w / 2) (5 * ℓ / 2) (c₀ * ℓ / mEll N u ℓ) (C₁ * mEll N u ℓ) X →
        ∀ y y' : OneParticle d, y ∈ closedCube c (w / 2) → y' ∈ closedCube c (w / 2) →
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter
              (fun k => ParticlePosition X k ∉ closedCube c (w / 2)),
            (‖y - ParticlePosition X k‖ ^ (-s) - ‖y' - ParticlePosition X k‖ ^ (-s)) ≤
          Cef * (mEll N u ℓ ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s)) :
    ∀ τ ∈ tileBox d i R, ∀ w ∈ Set.Icc (3 * side i) (4 * side i),
      ∫⁻ X, {X | permitted K u M N j (cellCenter i τ) (w / 2) (5 * ℓ / 2)
          (c₀ * ℓ / mEll N u ℓ) (C₁ * mEll N u ℓ) X ∧ tileViol K u M N i j τ X}.indicator
          (fun X => ENNReal.ofReal (f X ^ 2)) X ∂wholeLaw d N s b β V ≤
        ∫⁻ X, {X | permitted K u M N j (cellCenter i τ) (w / 2) (5 * ℓ / 2)
          (c₀ * ℓ / mEll N u ℓ) (C₁ * mEll N u ℓ) X}.indicator
          (fun X => ENNReal.ofReal (2 * (Cad * w ^ 2) *
            ∑ k ∈ mobileSet (cellCenter i τ) (w / 2) X, labelGradSq f k X +
              2 * (Cv * (side i / side j) ^ d * (Cv * (side j / side i) ^ ((d : ℝ) - u)) ^ M) *
                f X ^ 2)) X
          ∂wholeLaw d N s b β V := by
  intro τ hτ w hw
  have hℓ0 : 0 < ℓ := hℓi ▸ side_pos i
  have hw' : w ∈ Set.Icc (3 * ℓ) (4 * ℓ) := by rw [hℓi]; exact hw
  have hw3 : 3 * ℓ ≤ w := hw'.1
  have hw4 : w ≤ 4 * ℓ := hw'.2
  have hw0 : 0 < w := by linarith
  have hB' : 0 ≤ B' := hβ.trans hβB'
  have hm0 : 0 ≤ mEll N u ℓ := le_trans zero_le_one hm1
  have hKv0 : 0 ≤ Kv := by
    rw [hKv]; have := Real.sqrt_nonneg (d : ℝ)
    exact mul_nonneg (mul_nonneg hLam.le (add_nonneg zero_le_one
      (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))) (by positivity)
  have hp0 : 0 ≤ Cv * (side i / side j) ^ d * (Cv * (side j / side i) ^ ((d : ℝ) - u)) ^ M := by
    have := (side_pos i).le; have := (side_pos j).le
    have : 0 ≤ (side j / side i) ^ ((d : ℝ) - u) := Real.rpow_nonneg (by positivity) _
    positivity
  have hcn : ‖cellCenter (d := d) i τ‖ ≤ Real.sqrt d * (R + 3) := norm_cellCenter_le_of_mem hR0 hτ
  have hsd0 := Real.sqrt_nonneg (d : ℝ)
  set Bv := Lam * (1 + ‖cellCenter (d := d) i τ‖ + Real.sqrt d * (w / 2)) *
    (2 * Real.sqrt d * (w / 2)) with hBv
  have hBv0 : 0 ≤ Bv := by
    rw [hBv]
    have h1 : 0 ≤ Real.sqrt d * (w / 2) := mul_nonneg hsd0 (by linarith)
    have h2 : 0 ≤ 1 + ‖cellCenter (d := d) i τ‖ + Real.sqrt d * (w / 2) := by
      linarith [norm_nonneg (cellCenter (d := d) i τ)]
    have h3 : 0 ≤ 2 * Real.sqrt d * (w / 2) := by
      have : 2 * Real.sqrt d * (w / 2) = 2 * (Real.sqrt d * (w / 2)) := by ring
      rw [this]; linarith
    exact mul_nonneg (mul_nonneg hLam.le h2) h3
  have hmBv : mEll N u ℓ * Bv ≤ Kv * (JJ j * (mEll N u ℓ * ℓ)) := by
    rw [hKv]
    exact mBv_le hLam.le hsd0 (norm_nonneg _) hcn hRJ (one_le_JJ j) hw0.le hw4 hℓ1 hm0
  set Bef := Cef * (mEll N u ℓ ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s) with hBef
  have htot : C₁ * mEll N u ℓ * (b * B' * Bef + Bv) ≤ 1 := by
    have e : C₁ * mEll N u ℓ * (b * B' * Bef + Bv) =
        C₁ * b * B' * (mEll N u ℓ * Bef) + C₁ * (mEll N u ℓ * Bv) := by ring
    rw [e]
    have hA0 : 0 ≤ C₁ * b * B' := by positivity
    have hA1 : 0 ≤ C₁ * b * B' * Cef * (2 + M) := by positivity
    have t1 := mul_le_mul_of_nonneg_left hmBef hA0
    have t2 := mul_le_mul_of_nonneg_left hmBv hC₁
    have t3 := mul_le_mul_of_nonneg_left hQ hA1
    have t4 := mul_le_mul_of_nonneg_left hJm (mul_nonneg hC₁ hKv0)
    have t5 : (C₁ * b * B' * Cef * (2 + M) + C₁ * Kv) * ε ≤ K₀ * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0.le
      have : 0 ≤ b * B' * C₁ ^ (2 * s + 4) := by positivity
      rw [hK₀]; linarith
    have e1 : C₁ * b * B' * (Cef * (2 + M) * (mEll N u ℓ ^ (2 * s + 4) / (N * ℓ ^ s))) =
        C₁ * b * B' * Cef * (2 + M) * (mEll N u ℓ ^ (2 * s + 4) / (N * ℓ ^ s)) := by ring
    have e2 : C₁ * (Kv * (JJ j * (mEll N u ℓ * ℓ))) = C₁ * Kv * (JJ j * (mEll N u ℓ * ℓ)) := by
      ring
    have e3 : (C₁ * b * B' * Cef * (2 + M) + C₁ * Kv) * ε =
        C₁ * b * B' * Cef * (2 + M) * ε + C₁ * Kv * ε := by ring
    linarith
  refine perWidth_le hd hN1 hs hb hβ hβB' hV.1.continuous hf hfc hfs τ (by linarith : side i ≤ w)
    (Bef := Bef) (Bv := Bv) hCad hp0 hBef0 hBv0 ?_ ?_ ?_ ?_ htot
  · intro n hn1 hn Φ hΦm hosc
    have hlam0 : 0 ≤ b * β / N := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      positivity
    exact hAD n hn1 _ w (b * β / N) hw0 hlam0 (hlam w (by linarith) n hn) Φ hΦm hosc
  · intro n hn ψ hψm hψ0 hdens
    have hn' : (n : ℝ) ≤ C₁ * mEll N u (side i) := by rw [← hℓi]; exact hn
    have h := hVP n τ _ w (by linarith [hw.1]) hn' hbase ψ hψm hψ0 hdens
    convert h using 4
    ext Y
    simp only [Set.mem_ofPred_eq, tileViol]
  · intro Z hZ y y' hy hy'
    exact hEF _ w hw' Z hZ y y' hy hy'
  · intro y y' hy hy'
    exact oneBodyOsc d Lam V hV _ (w / 2) (by linarith) y y' hy hy'

end RieszPoincare.Providers.WholeMicroLevel
