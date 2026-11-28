import RieszPoincare.Providers.WholeMicroLevel.Main
import RieszPoincare.Providers.Rperturb.Interfaces

set_option autoImplicit false

/-!
# `sec:Rlocal#micro-exclusion` for wells with only `|∇V| ≤ Λ⟨x⟩` (`MicroExclusionGradStmt`)

Source L3208–L3329, as used in §4.6: "the microscopic comparison uses only the linear growth
bound on `∇V`" (L3651–L3652).

The audited `th:whole` micro chain consumes `RlocalWell` only through continuity of `V` and the
one-body oscillation clause `oneBodyOsc`, whose proof discards the Hessian component.  The


`RlocalWell d Lam V` ↦ `GradGrowthWell d Lam V`; the destructuring `⟨hVs, -, hg⟩` ↦ `⟨hVs, hg⟩`;
names `OneBodyOscStep, MicroLevelStep, oneBodyOsc, micro_pw, microLevel, micro_of_steps` ↦
`…Grad…`/`…_grad` variants; target `MicroExclusionStmt` ↦ `MicroExclusionGradStmt`.
Copied regions:
* `WholeMicro/Steps.lean` L167–L174 (file sha256 16d8934c09de179a83705ed0db0db6ea9807e05f2033252b1324aaebd7c492cd)
* `WholeMicro/Steps.lean` L229–L247 (file sha256 16d8934c09de179a83705ed0db0db6ea9807e05f2033252b1324aaebd7c492cd)
* `WholeMicro/Elementary.lean` L229–L268 (file sha256 b2cdfa34d9bf9e8550d746be4e47a9669f43129c585841bdfc4347bf3bb79c7e)
* `WholeMicroLevel/Apply.lean` L27–L157 (file sha256 1a8fb8a52aa7e16d55e97248133a8bb61ff14bc71186aa5016d751443b7d7f15)
* `WholeMicroLevel/Main.lean` L63–L262 (file sha256 7e4f58d4bca947ffbacde4bc6473ce25830fce80c81c82e880a0001091d2cefa)
* `WholeMicro/Assembly.lean` L146–L285 (file sha256 e0812014870eaf9e61ce22995040aa245ba528429e9572b0c9f5317ed2e74c6b)
All other lemmas are imported unchanged.
-/

open MeasureTheory Real Filter Topology
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.Rperturb

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMicroLevel
  RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.EuclidBulkCore (labelGradSq)

variable {d N : ℕ}

/-- **`sec:Rlocal#micro-exterior-oscillation`**, one-body clause (L3260–L3261): for
`|∇V(x)| ≤ Λ⟨x⟩`, the oscillation of `V` over a closed sup-cube of half-side `ρ` about `c` is at
most `Λ(1 + |c| + √d ρ)·2√d ρ` (on window tiles `|c| ≤ C_T J`, this is `≤ C_Λ(1+T+log N)ℓ`). -/
def OneBodyOscGradStep : Prop :=
  ∀ (d : ℕ) (Lam : ℝ) (V : OneParticle d → ℝ), GradGrowthWell d Lam V →
  ∀ (c : OneParticle d) (ρ : ℝ), 0 ≤ ρ → ∀ y y' : OneParticle d,
    y ∈ closedCube c ρ → y' ∈ closedCube c ρ →
      V y - V y' ≤ Lam * (1 + ‖c‖ + Real.sqrt d * ρ) * (2 * Real.sqrt d * ρ)

/-- **`sec:Rlocal#micro-exclusion`**, per-level display (L3308–L3317; helper with a distinct
name, NOT the source node's conclusion).  For `D/((D+1)u−s) < z < η < 1/u`, `α = z/η`, every `M`,
`K > 1`, `a > 0`, `T`: for all large `N`, `β ∈ [0,B]`, wells with `|∇V| ≤ Λ⟨x⟩` only,
symmetric smooth compactly supported `f`, and retained `r = 2^{-j} ≤ N^{-η}`:
`E_P[f² 1_{F(r) ∩ {A ≤ T}}] ≤ C ℓ² ℰ(f) + C J^d r^{-d} [C (r/ℓ)^{d-u}]^M E_P[f²]`. -/
def MicroLevelGradStep : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ z η : ℝ, (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < z → z < η →
    η < 1 / wholeU d s →
  ∀ (M : ℕ) (K : ℝ), 1 < K → ∀ a : ℝ, 0 < a → ∀ T : ℝ,
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, GradGrowthWell d Lam V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → SymmetricTest f →
  ∀ j : ℕ, Retained s N j → side j ≤ (N : ℝ) ^ (-η) →
    ∫ X in microLevelEvent K (wholeU d s) M N a T j, f X ^ 2 ∂wholeLaw d N s b β V ≤
      C * ell (z / η) j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f +
      C * JJ j ^ d * (side j)⁻¹ ^ d *
        (C * (side j / ell (z / η) j) ^ ((d : ℝ) - wholeU d s)) ^ M *
          ∫ X, f X ^ 2 ∂wholeLaw d N s b β V

/-- **`sec:Rlocal#micro-exterior-oscillation`**, one-body clause (L3260–L3261). -/
theorem oneBodyOscGrad : OneBodyOscGradStep := by
  intro d Lam V hV c ρ hρ y y' hy hy'
  obtain ⟨hVs, hg⟩ := hV
  have hdiff : Differentiable ℝ V := hVs.differentiable (by simp)
  have hLam : 0 ≤ Lam := by
    have h := hg 0
    have := bracket_pos (0 : OneParticle d)
    by_contra hneg
    push Not at hneg
    have : Lam * bracket 0 < 0 := mul_neg_of_neg_of_pos hneg this
    linarith [norm_nonneg (gradient V 0)]
  set L := Lam * (1 + ‖c‖ + Real.sqrt d * ρ)
  have hbound : ∀ x ∈ closedCube c ρ, ‖fderiv ℝ V x‖ ≤ L := by
    intro x hx
    rw [show ‖fderiv ℝ V x‖ = ‖gradient V x‖ by simp [gradient]]
    refine (hg x).trans (mul_le_mul_of_nonneg_left ?_ hLam)
    have h1 : bracket x ≤ 1 + ‖x‖ := by
      unfold bracket
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg x]
    have h2 : ‖x‖ ≤ ‖c‖ + Real.sqrt d * ρ := by
      calc ‖x‖ = ‖c + (x - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖x - c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + Real.sqrt d * ρ := by
            linarith [norm_sub_le_of_mem_closedCube hρ hx]
    linarith
  have hmv := (convex_closedCube c ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hdiff x) hbound hy' hy
  have hyy : ‖y - y'‖ ≤ 2 * Real.sqrt d * ρ := by
    calc ‖y - y'‖ = ‖(y - c) - (y' - c)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖y - c‖ + ‖y' - c‖ := norm_sub_le _ _
      _ ≤ Real.sqrt d * ρ + Real.sqrt d * ρ := add_le_add
          (norm_sub_le_of_mem_closedCube hρ hy) (norm_sub_le_of_mem_closedCube hρ hy')
      _ = 2 * Real.sqrt d * ρ := by ring
  have hL0 : 0 ≤ L := mul_nonneg hLam (by positivity)
  calc V y - V y' ≤ ‖V y - V y'‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ L * ‖y - y'‖ := hmv
    _ ≤ L * (2 * Real.sqrt d * ρ) := mul_le_mul_of_nonneg_left hyy hL0
    _ = Lam * (1 + ‖c‖ + Real.sqrt d * ρ) * (2 * Real.sqrt d * ρ) := rfl

open Classical in
theorem micro_pw_grad (hd : 2 ≤ d) (hN1 : 1 ≤ N) {s b β B' Lam K u : ℝ} {M i j : ℕ} (hs : 0 < s)
    (hb : 0 < b) (hβ : 0 ≤ β) (hβB' : β ≤ B') (hLam : 0 < Lam) {V : OneParticle d → ℝ}
    (hV : GradGrowthWell d Lam V) {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f)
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
    exact oneBodyOscGrad d Lam V hV _ (w / 2) (by linarith) y y' hy hy'

/-- **`MicroLevelGradStep`** (`sec:Rlocal#micro-exclusion`, per-level display L3308–L3317). -/
theorem microLevelGrad : MicroLevelGradStep := by
  intro d s b B Lam hd hs1 hsd hb hLam z η hz hzη hη M K hK a ha T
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
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · -- `M = 0`
    subst hM0
    refine ⟨1, zero_le_one, 0, fun N _ hN2 β hβ _ V _ f hf hfc _ j _ _ => ?_⟩
    have hN1 : 1 ≤ N := by omega
    have := wholeLaw_isFinite (d := d) (N := N) (by omega) hN1 hs hb.le hβ V
    obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf.continuous
    have hQi : Integrable (fun X => f X ^ 2) (wholeLaw d N s b β V) :=
      Integrable.of_bound (hf.continuous.measurable.pow_const 2).aestronglyMeasurable (Mf ^ 2)
        (Filter.Eventually.of_forall fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have := hMf X; rw [Real.norm_eq_abs] at this
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2)
    have h1 := setIntegral_le_integral (s := microLevelEvent K u 0 N a T j) hQi
      (Filter.Eventually.of_forall fun X => sq_nonneg (f X))
    have hE : 0 ≤ PhysicalEnergy (wholeLaw d N s b β V) f := integral_nonneg fun X => sq_nonneg _
    have hQ0 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw d N s b β V := integral_nonneg fun X => sq_nonneg _
    have hJ : 1 ≤ JJ j ^ d := one_le_pow₀ (one_le_JJ j)
    have hr : 1 ≤ (side j)⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ (side_pos j)).2 (side_le_one j))
    have hJr : 1 ≤ JJ j ^ d * (side j)⁻¹ ^ d := one_le_mul_of_one_le_of_one_le hJ hr
    simp only [pow_zero, mul_one, one_mul]
    have : 0 ≤ ell α j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f := by positivity
    nlinarith
  -- `M ≥ 1`: the constants
  obtain ⟨c₀, C₁, hc₀, hC₁, hW⟩ := widths d u K α 5 M hu0.le hK0 hα0 hα1 (le_refl _)
  obtain ⟨Cef, hCef, hEF⟩ := exteriorField d s K M hd hs1 hsd hK0 α 5 c₀ C₁ hα0 hα1 le_rfl hc₀ hC₁
  obtain ⟨Cad, hCad, hAD⟩ := applyDilute d s 1 hd hs hsd zero_le_one
  obtain ⟨Cv, hCv, hVP⟩ := violationProb d u K M hu0 (by linarith) hM1 C₁ Cad hC₁ hCad
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set Cw := |T| + Real.sqrt d + u / a + 2 with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  set Ct := 2 * Cw + 5 with hCt
  set Kv := Lam * (1 + Real.sqrt d * (Cw + 5)) * (4 * Real.sqrt d) with hKv
  have hKv0 : 0 ≤ Kv := by positivity
  set K₀ := b * B' * C₁ ^ (2 * s + 4) + C₁ * b * B' * Cef * (2 + M) + C₁ * Kv with hK₀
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
  set C := max (max (64 * Cad * 5 ^ d) (4 * Cv * Ct ^ d)) Cv with hC
  refine ⟨C, le_trans (by positivity) (le_max_right _ _), max N₁ 2, ?_⟩
  intro N hN hN2 β hβ hβB V hV f hf hfc hfs j hret hrj
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hVc : Continuous V := hV.1.continuous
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
  -- the scale quantities
  have hNℓ : 0 < (N : ℝ) * ℓ ^ s := mul_pos hN0 (Real.rpow_pos_of_pos hℓ0 s)
  have hQ0' : 0 ≤ m ^ (2 * s + 4) / (N * ℓ ^ s) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) hNℓ.le
  have hmu : (N : ℝ) * ℓ ^ u ≤ m := by rw [hm, mEll]; linarith
  -- the tile radius
  set R := |winRad d u a T j| + 1 with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRJ : R ≤ Cw * JJ j := winRad_le d T hu0.le ha j
  -- the per-width data
  set p := Cv * (side i / side j) ^ d * (Cv * (side j / side i) ^ ((d : ℝ) - u)) ^ M with hp
  have hp0 : 0 ≤ p := by
    rw [hp]
    have := (side_pos i).le; have := (side_pos j).le
    have : 0 ≤ (side j / side i) ^ ((d : ℝ) - u) := Real.rpow_nonneg (by positivity) _
    positivity
  have hQε' : b * B' * C₁ ^ (2 * s + 4) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) ≤ 1 := by
    have h1 : b * B' * C₁ ^ (2 * s + 4) ≤ K₀ := by
      have : 0 ≤ C₁ * b * B' * Cef * (2 + M) := by positivity
      have : 0 ≤ C₁ * Kv := mul_nonneg hC₁ hKv0
      rw [hK₀]; linarith
    have h2 := mul_le_mul h1 hQ hQ0' hK₀0
    linarith
  have hlam : ∀ w : ℝ, ℓ ≤ w → ∀ n : ℕ, (n : ℝ) ≤ C₁ * m →
      b * β / N * (n : ℝ) ^ (2 * s + 4) ≤ w ^ s := fun w hw n hn =>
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
  -- applying `level_sum`
  have hlevel := level_sum (P := wholeLaw d N s b β V) hf hfc
    (ev := microLevelEvent K u M N a T j) (i := i) (tileBox d i R)
    (fun τ w X => permitted K u M N j (cellCenter i τ) (w / 2) (5 * ell α j / 2)
      (c₀ * ell α j / mEll N u (ell α j)) (C₁ * mEll N u (ell α j)) X)
    (fun τ X => tileViol K u M N i j τ X)
    (fun τ => measurableSet_permitted K u M N j (cellCenter i τ) _ _ _)
    (fun τ => (measurable_tileViol K u M N i j τ N).setOf) hCad hp0 ?cov ?pw
  case cov =>
    intro X hX
    obtain ⟨τ, hτ, hv⟩ := exists_tileViol hu0.le hK ha hN1 hij hX
    exact ⟨τ, hτ, hv, hW N j hj1 X hX.2.2 (cellCenter i τ)⟩
  case pw =>
    exact micro_pw_grad hd hN1 hs hb hβ hβB' hLam hV hf hfc hfs hℓi hℓ1 hC₁ hCef hCad hCv0.le hCw0
      hKv hK₀ hε0 hK₀ε hm1 hQ hJm hR0 hRJ hbase hlam hmBef hBef0 hAD
      (fun n κ c w h3 hn hb' ψ hψm hψ0 hd' => hVP N n i j hij κ c w h3 hn hb' ψ hψm hψ0 hd')
      (fun c w hw X hX y y' hy hy' => hEF N j hN1 hj1 h2r c w hw X hX y y' hy hy')
  -- the final constants
  refine hlevel.trans ?_
  rw [hℓi]
  have hsi : 0 < side i := side_pos i
  have hE : 0 ≤ PhysicalEnergy (wholeLaw d N s b β V) f := integral_nonneg fun X => sq_nonneg _
  have hQ0 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw d N s b β V := integral_nonneg fun X => sq_nonneg _
  have hT : ((tileBox d i R).card : ℝ) ≤ (Ct * JJ j / side i) ^ d := by
    refine (card_tileBox_le hR0).trans (pow_le_pow_left₀ (by positivity) ?_ d)
    apply div_le_div_of_nonneg_right _ hsi.le
    have := one_le_JJ j
    have e : Ct * JJ j = 2 * (Cw * JJ j) + 5 * JJ j := by rw [hCt]; ring
    rw [e]; linarith
  set x := (side j / side i) ^ ((d : ℝ) - u) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (div_nonneg (side_pos j).le hsi.le) _
  have h1 : 64 * Cad * 5 ^ d * side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f ≤
      C * side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f := by
    have h64 : 64 * Cad * 5 ^ d ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hnn : 0 ≤ side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f :=
      mul_nonneg (sq_nonneg _) hE
    calc 64 * Cad * 5 ^ d * side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f
        = (64 * Cad * 5 ^ d) * (side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f) := by ring
      _ ≤ C * (side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f) :=
          mul_le_mul_of_nonneg_right h64 hnn
      _ = _ := by ring
  have h2 : 4 * p * ((tileBox d i R).card : ℝ) ≤
      C * JJ j ^ d * (side j)⁻¹ ^ d * (C * x) ^ M := by
    have hCv' : Cv ≤ C := le_max_right _ _
    have hCt' : 4 * Cv * Ct ^ d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hpow : (Cv * x) ^ M ≤ (C * x) ^ M :=
      pow_le_pow_left₀ (mul_nonneg hCv0.le hx0) (mul_le_mul_of_nonneg_right hCv' hx0) M
    have e : (side i / side j) ^ d * (Ct * JJ j / side i) ^ d =
        Ct ^ d * JJ j ^ d * (side j)⁻¹ ^ d := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      have := side_pos j
      field_simp
    have hJ0 : 0 ≤ JJ j ^ d * (side j)⁻¹ ^ d :=
      mul_nonneg (pow_nonneg (JJ_pos j).le d) (pow_nonneg (inv_nonneg.2 (side_pos j).le) d)
    calc 4 * p * ((tileBox d i R).card : ℝ)
        ≤ 4 * p * (Ct * JJ j / side i) ^ d :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hp0)
      _ = 4 * Cv * ((side i / side j) ^ d * (Ct * JJ j / side i) ^ d) * (Cv * x) ^ M := by
          rw [hp]; ring
      _ = (4 * Cv * Ct ^ d) * (JJ j ^ d * (side j)⁻¹ ^ d) * (Cv * x) ^ M := by rw [e]; ring
      _ ≤ C * (JJ j ^ d * (side j)⁻¹ ^ d) * (C * x) ^ M := by gcongr
      _ = C * JJ j ^ d * (side j)⁻¹ ^ d * (C * x) ^ M := by ring
  have h3 := mul_le_mul_of_nonneg_right h2 hQ0
  linarith

theorem micro_of_steps_grad (hL : MicroLevelGradStep) : MicroExclusionGradStmt := by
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

/-- **`MicroExclusionGradStmt`** (input (v) of `cor:Rperturb#smooth-background-extension`). -/
theorem microExclusionGrad : MicroExclusionGradStmt := micro_of_steps_grad microLevelGrad

end RieszPoincare.Providers.Rperturb
