import RieszPoincare.Providers.BPIC.Interfaces
import RieszPoincare.Providers.BPDrift.Main
import RieszPoincare.Providers.BgZone.Parts
import RieszPoincare.Providers.BgZone.Zone
import RieszPoincare.Providers.BgIbp.Split

set_option autoImplicit false

/-!
# Assembly of lane I-C: `bpBackgroundModulus_of_parts`

`bpBackgroundModulus_of_parts :
  BPICDriftInst → BPICZoneInst → BPICOneBodyInst → BPICWeightTestInst → BPBackgroundModulusStep`
(source L4108–L4119, L4120–L4127).

Choice of the family: under `ModulusAlt` (`0 ≤ α ≤ 1`, `s + 1 − α < d`),
`ξ = (s + 2 − d + min(2, 1 + α))/2`, so `s + 2 − d < ξ < min(2, 1 + α)` (`t = 2 + s − ξ > s + 1 − α`,
L3401, L4088), `m = ⌈2/ξ⌉ + 1` (`mξ > 2`), `δ = min(δ₁, ½, (d − s)/4)`.  When the parameters
allow no `ModulusAlt` background the statement is vacuous.

Per cell `Q = κ` (`F = h_Q = f√w_Q`, `γ = q a_λ χ`, `Z = γ∇b`, `Y = (Z(xᵢ))ᵢ`, `P = bpLaw`):
1. C1 (`BPICDriftInst`), weighted by `F² = f² w_Q` off collisions (`P`-null for `β > 0`):
   `E[F² bracket] ≤ E[f² p_Q Z₁] − E[F² c₁(bβ/N) q pairGain] − E[F² ∑ gSecond γ b]`
   (`e^{−L̃}·(drift bound) ≤ 4C m_r e`, `BPDrift.exp_drift_le`);
2. C2 (`BgIbp.gbg_identity_split`, `V₀ = 0`, the `Z·∇V₀` term vanishes):
   `−E[F²∑gSecond] = E[F²∑Z·∇b] + 2E[F⟨∇F,Y⟩] − E[F²⟨∇(βH),Y⟩] + ½E[F²∑∇γ·∇b]`;
3. C3 (`BPICZoneInst`, gain constant `c₁`): the pair term is at most the reserved gain
   (which cancels) plus `C B m_r(…) E[F² L♯²] ≤ 8C m_r e E[f² p_Q]` (`BgZone.zone_err_le`,
   `L♯² e^{−L̃} ≤ 4`);
4. C4 (`BPICOneBodyInst`): `E[F²(∑Z·∇b + ½∑∇γ·∇b)] ≤ C m_r e E[f² p_Q]` (`L♯ e^{−L̃} ≤ 1`);
   the test term `2E[F⟨∇F,Y⟩] ≤ 2|E[…]|` is summed by `BPICWeightTestInst`.
Summation over the box uses `∑_Q p_Q ≤ 1` (dummy state).  A non-integrable cell integrand has
integral `0`, which is below the (nonnegative) cell bound.

**Copy-adaptation record.** The collision filter `hae`, the continuity `hpc` of `p_Q`, the
non-integrable branch and the box summation `hsum` are adapted from the proof of
`BPDrift.bpDriftHessStep` (same-root integrated file `RieszPoincare/Providers/BPDrift/Main.lean`,
sha256 `6790ab54c117af4a4fbd36ad0c0a85af275629caeb7856256fa0bba909355573`).  Substitutions:
the pointwise drift bound `hpt` of `gainDriftHessStep` ↦ the C1/C2/C3/C4 cell chain above;
`∫ f²(p_Q Z)` ↦ `Z ∫ f² p_Q` (`hpa`); the constant `4 C_D` ↦ `4C_D + 8C_z + C_4 + C_t`.
`exp_drift_le`, `weight_le` are imported, not copied.
-/

open MeasureTheory Real Filter
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BPIC

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp RieszPoincare.Providers.BgZone
open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPInter
open RieszPoincare.Providers.BPDrift (exp_drift_le weight_le)

/--
`‖Db‖ ≤ L` from the Lipschitz bound, and the local Hölder bound from the global one. -/
lemma smoothBackground_of_bp {d : ℕ} {s L κ α : ℝ} {b : OneParticle d → ℝ}
    (hb : ContDiff ℝ ∞ b) (hcls : BPClass s L κ α b) (hM : ModulusAlt s L α b) :
    SmoothBackground d L α b := by
  refine ⟨hb, fun x => ?_, fun hα x y _ => (hM.2.2.2 hα).2 x y⟩
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hcls.2.1
  rwa [Real.coe_toNNReal L hcls.1] at this

/-- `2 < (⌈2/ξ⌉ + 1) ξ` for `ξ > 0`. -/
lemma two_lt_mexp_mul {ξ : ℝ} (hξ : 0 < ξ) : 2 < ((⌈2 / ξ⌉₊ + 1 : ℕ) : ℝ) * ξ := by
  have h := Nat.le_ceil (2 / ξ)
  have e : (2 / ξ + 1) * ξ = 2 + ξ := by field_simp
  push_cast
  calc (2 : ℝ) < 2 + ξ := by linarith
    _ = (2 / ξ + 1) * ξ := e.symm
    _ ≤ ((⌈2 / ξ⌉₊ : ℝ) + 1) * ξ := by gcongr

/-- `q · oneBodySecond(−b) = −∑ᵢ gSecond γ b (xᵢ)` (`γ = q a_λ χ`). -/
lemma oneBodySecond_neg {n N : ℕ} (ξ lam q : ℝ) (j : ℕ) (c : OneParticle (n + 1))
    (b : OneParticle (n + 1) → ℝ) (X : ParticleConfig (n + 1) N) :
    q * BPDrift.oneBodySecond n ξ lam j c (fun x => -b x) X =
      -∑ i, gSecond (bgGamma n ξ lam q j c) b (ParticlePosition X i) := by
  unfold BPDrift.oneBodySecond
  have h1 : fderiv ℝ (fun y => -b y) = fun y => -fderiv ℝ b y := funext fun y => fderiv_fun_neg
  have h2 : ∀ x, fderiv ℝ (fderiv ℝ fun y => -b y) x = -fderiv ℝ (fderiv ℝ b) x := fun x => by
    rw [h1]; exact fderiv_fun_neg
  have h3 : ∀ x, gradient (fun y => -b y) x = -gradient b x := fun x => by
    simp only [gradient, h1, map_neg]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gSecond_bgGamma, h2, h3]
  unfold lap
  simp only [neg_apply, map_neg, Finset.sum_neg_distrib]
  ring

/-- `e^{−L̃} L♯² ≤ 4` and `e^{−L̃} L♯ ≤ 1` for `1 ≤ L♯ ≤ L̃`. -/
lemma exp_Locc_le {Lx Ls : ℝ} (hL1 : 1 ≤ Lx) (hLs : Lx ≤ Ls) :
    Real.exp (-Ls) * Lx ^ 2 ≤ 4 ∧ Real.exp (-Ls) * Lx ≤ 1 := by
  have hle : Real.exp (-Ls) ≤ Real.exp (-Lx) := Real.exp_le_exp.2 (by linarith)
  have h2 := sq_mul_exp_neg_le (x := Lx) (by linarith)
  have h1 := mul_exp_neg_le (x := Lx)
  have hx2 : 0 ≤ Lx ^ 2 := sq_nonneg _
  have hx : 0 ≤ Lx := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hle hx2]
  · nlinarith [mul_le_mul_of_nonneg_right hle hx]

/-- Final real arithmetic: `Ka X + Ct(Z + T) ≤ (Ka + Ct)(X + Y + Z + W)` for `T ≤ Y`. -/
lemma final_le {Ka Ct X Y Z W T : ℝ} (hKa : 0 ≤ Ka) (hCt : 0 ≤ Ct) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hT : T ≤ Y) :
    Ka * X + Ct * (Z + T) ≤ (Ka + Ct) * (X + Y + Z + W) := by
  have := mul_le_mul_of_nonneg_left hT hCt
  nlinarith [mul_nonneg hKa hY, mul_nonneg hKa hZ, mul_nonneg hKa hW, mul_nonneg hCt hX,
    mul_nonneg hCt hW]

/-- Pointwise algebra of the weighted drift: from `br + gn ≤ G − S` and `E G ≤ Z₁`,
`f² (E p) br ≤ f²(p Z₁) − f²(E p) gn − f²(E p) S`. -/
lemma pt_drift_alg {f2 E p br gn G S Z1 : ℝ} (hf2 : 0 ≤ f2) (hE : 0 ≤ E) (hp : 0 ≤ p)
    (h : br + gn ≤ G - S) (hEG : E * G ≤ Z1) :
    f2 * (E * p) * br ≤ f2 * (p * Z1) - f2 * (E * p) * gn - f2 * (E * p) * S := by
  have h0 : 0 ≤ f2 * (E * p) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h h0
  have h2 := mul_le_mul_of_nonneg_left hEG (mul_nonneg hf2 hp)
  nlinarith

/-- Pointwise algebra of the zone weight: `f² (E p) L♯² ≤ f² (p · 4)` for `E L♯² ≤ 4`. -/
lemma pt_locc_alg {f2 E p Lx : ℝ} (hf2 : 0 ≤ f2) (hp : 0 ≤ p) (h4 : E * Lx ^ 2 ≤ 4) :
    f2 * (E * p) * Lx ^ 2 ≤ f2 * (p * 4) := by
  have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hf2 hp)
  nlinarith

/-- Pointwise algebra of the one-body terms. -/
lemma pt_one_alg {f2 E p S1 S2 A Lx : ℝ} (hf2 : 0 ≤ f2) (hE : 0 ≤ E) (hp : 0 ≤ p)
    (hA : 0 ≤ A) (hS : |S1| + 1 / 2 * |S2| ≤ A * Lx) (h1 : E * Lx ≤ 1) :
    f2 * (E * p) * S1 + 1 / 2 * (f2 * (E * p) * S2) ≤ f2 * (p * A) := by
  have hS' : S1 + 1 / 2 * S2 ≤ A * Lx := by
    have := le_abs_self S1; have := neg_abs_le S2; have := le_abs_self S2; linarith
  have k1 : f2 * (E * p) * S1 + 1 / 2 * (f2 * (E * p) * S2) = (f2 * p * E) * (S1 + 1 / 2 * S2) := by
    ring
  have k2 := mul_le_mul_of_nonneg_left hS' (by positivity : 0 ≤ f2 * p * E)
  have k3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ f2 * p * A)
  rw [k1]
  nlinarith

/-- **Cell estimate (conditional helper).**  For one cell `(j, c)` with test `F = h_Q`, given
the C1 bound `hdrift` off collisions, its weighted majorant `hEG`, the C3 bound `hzone` for
`F` and the C4 pointwise one-body bound `hone`:
`E[f² w_Q bracket] ≤ (Z₁ + 4E_z + A) E[f² p_Q] + 2|E[F⟨∇F, Y⟩]|`.
All hypotheses are discharged in `bpBackgroundModulus_of_parts` from the four lane `Prop`s. -/
lemma cell_bound {n N : ℕ} (hN : 2 ≤ N) {s bds β ξ b₀ c₀ c₁ Z1 Ez A : ℝ} (hs0 : 0 < s)
    (hbds : 0 < bds) (hβ0 : 0 ≤ β) {mexp j : ℕ} (R : ℝ) (κ : Fin (n + 1) → ℤ)
    (c : OneParticle (n + 1)) (W : OneParticle (n + 1) → OneParticle (n + 1))
    {b : OneParticle (n + 1) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hP : IsProbabilityMeasure (bpLaw (n + 1) N s bds β b))
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (ht : 2 + s - ξ < ((n + 1 : ℕ) : ℝ)) (hEz : 0 ≤ Ez) (hA : 0 ≤ A) (hZ1 : 0 ≤ Z1)
    (G1 : ParticleConfig (n + 1) N → ℝ)
    (hEG : ∀ X, Real.exp (-Lsm (wholeU (n + 1) s) j X) * G1 X ≤ Z1)
    (hdrift : ∀ X : ParticleConfig (n + 1) N, (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
      bpDriftBracket (n + 1) N s bds β b ξ b₀ mexp j c W X +
          c₁ * (bds * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X ≤
        G1 X - ∑ i, gSecond (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b
          (ParticlePosition X i))
    (hzone : -∫ X, hBP (wholeU (n + 1) s) R j κ f X ^ 2 *
        ⟪gradient (PairInteraction (N := N) s (s * bds * β) 0) X,
          commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b)
            X⟫ ∂bpLaw (n + 1) N s bds β b ≤
      c₁ * ∫ X, hBP (wholeU (n + 1) s) R j κ f X ^ 2 * ((bds * β / N) * (b₀ * side j ^ (2 - ξ)) *
          pairGain n s ξ c₀ mexp j c X) ∂bpLaw (n + 1) N s bds β b +
        Ez * ∫ X, hBP (wholeU (n + 1) s) R j κ f X ^ 2 * Locc (wholeU (n + 1) s) j X ^ 2
          ∂bpLaw (n + 1) N s bds β b)
    (hone : ∀ X : ParticleConfig (n + 1) N,
      |∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b
          (ParticlePosition X i), gradient b (ParticlePosition X i)⟫| +
        1 / 2 * |∑ i, gAccel (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b
          (ParticlePosition X i)| ≤ A * Locc (wholeU (n + 1) s) j X) :
    ∫ X, f X ^ 2 * wBP (wholeU (n + 1) s) R j κ X *
        bpDriftBracket (n + 1) N s bds β b ξ b₀ mexp j c W X ∂bpLaw (n + 1) N s bds β b ≤
      (Z1 + 4 * Ez + A) *
          ∫ X, f X ^ 2 * pBP (wholeU (n + 1) s) R j κ X ∂bpLaw (n + 1) N s bds β b +
        2 * |∫ X, hBP (wholeU (n + 1) s) R j κ f X *
          ⟪gradient (hBP (wholeU (n + 1) s) R j κ f) X,
            commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c)
              b) X⟫ ∂bpLaw (n + 1) N s bds β b| := by
  set u := wholeU (n + 1) s with hudef
  set q := b₀ * side j ^ (2 - ξ) with hqdef
  set γ := bgGamma n ξ (lamJ mexp j) q j c with hγdef
  set F := hBP u R j κ f with hFdef
  set P := bpLaw (n + 1) N s bds β b with hPdef
  have hN1 : 1 ≤ N := by omega
  have hFin : IsFiniteMeasure P := inferInstance
  have hcoup : 0 ≤ s * bds * β := by positivity
  have hFc1 : ContDiff ℝ 1 F := contDiff_hBP u R j κ (hf.of_le (by norm_cast))
  have hFcs : HasCompactSupport F := hasCompactSupport_hBP u R j κ hfc
  have hF2 : ∀ X, F X ^ 2 = f X ^ 2 * (Real.exp (-Lsm u j X) * pBP u R j κ X) := fun X =>
    hBP_sq u R j κ f X
  have hpc : Continuous fun X : ParticleConfig (n + 1) N => pBP u R j κ X :=
    (contDiff_aBP (N := N) u j κ (n := 0)).continuous.div
      (contDiff_DBP (N := N) u R j (n := 0)).continuous fun X => (DBP_pos u R j X).ne'
  have hpI : ∀ a : ℝ, Integrable (fun X => f X ^ 2 * (pBP u R j κ X * a)) P :=
    fun a => integrable_sq_mul_cont hFin hf.continuous hfc (hpc.mul continuous_const)
  have hpa : ∀ a : ℝ, ∫ X, f X ^ 2 * (pBP u R j κ X * a) ∂P =
      a * ∫ X, f X ^ 2 * pBP u R j κ X ∂P := fun a => by
    rw [← integral_const_mul]; congr 1; funext X; ring
  set Ip := ∫ X, f X ^ 2 * pBP u R j κ X ∂P with hIpdef
  have hIp0 : 0 ≤ Ip :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (pBP_nonneg u R j κ X)
  set T := ∫ X, F X * ⟪gradient F X, commonField (N := N) (gField γ b) X⟫ ∂P with hTdef
  have hRHS0 : 0 ≤ (Z1 + 4 * Ez + A) * Ip + 2 * |T| := by
    have := abs_nonneg T; positivity
  -- collisions are null
  have hae : ∀ᵐ X ∂P, β = 0 ∨ X ∉ CollisionSet (n + 1) N := by
    rcases hβ0.eq_or_lt with h0 | hpos
    · exact Filter.Eventually.of_forall fun X => Or.inl h0.symm
    · have h0 : P (CollisionSet (n + 1) N) = 0 :=
        gibbsLaw_collisionSet_eq_zero (by omega) hs0 (by positivity) (fun x => -b x)
          hb.continuous.neg
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with X hX using Or.inr hX
  -- C2 with `V₀ = 0`
  have hid := gbg_identity_split (n := n) (N := N) (by omega) hs0 hcoup
    (V₀ := fun _ => (0 : ℝ)) (w := b) (γ := γ) contDiff_const (hb.of_le (by norm_cast))
    ((contDiff_bgGamma ξ (lamJ mexp j) q j c).of_le (by norm_cast)) hFc1 hFcs
  obtain ⟨iS, -, iU, -, -, iA, hidE⟩ := hid
  simp only [gradient_fun_const, inner_zero_right, Finset.sum_const_zero, mul_zero,
    integral_zero, zero_sub] at hidE
  simp only [zero_sub] at iS iU iA hidE
  -- the gain
  set g := c₁ * (bds * β / N) * q with hgdef
  have iPG : Integrable (fun X => F X ^ 2 * pairGain n s ξ c₀ mexp j c X) P :=
    integrable_sq_mul_pairGain (by omega) hs0 hcoup (V := fun x => -b x)
      (hb.neg.of_le (by norm_cast)) ht mexp j c hFc1.continuous hFcs
  have iG : Integrable (fun X => F X ^ 2 * (g * pairGain n s ξ c₀ mexp j c X)) P := by
    refine (iPG.const_mul g).congr (Filter.Eventually.of_forall fun X => ?_)
    simp only; ring
  have hgain : ∫ X, F X ^ 2 * (g * pairGain n s ξ c₀ mexp j c X) ∂P =
      c₁ * ∫ X, F X ^ 2 * ((bds * β / N) * q * pairGain n s ξ c₀ mexp j c X) ∂P := by
    rw [← integral_const_mul]; congr 1; funext X; rw [hgdef]; ring
  -- C1, weighted
  have hpt : ∀ᵐ X ∂P, f X ^ 2 * wBP u R j κ X *
      bpDriftBracket (n + 1) N s bds β b ξ b₀ mexp j c W X ≤
      f X ^ 2 * (pBP u R j κ X * Z1) - F X ^ 2 * (g * pairGain n s ξ c₀ mexp j c X) -
        F X ^ 2 * ∑ i, gSecond γ b (ParticlePosition X i) := by
    filter_upwards [hae] with X hX
    rw [hF2 X]
    exact pt_drift_alg (sq_nonneg _) (Real.exp_pos _).le (pBP_nonneg u R j κ X)
      (hdrift X hX) (hEG X)
  by_cases hI : Integrable (fun X => f X ^ 2 * wBP u R j κ X *
      bpDriftBracket (n + 1) N s bds β b ξ b₀ mexp j c W X) P
  swap
  · rw [integral_undef hI]; exact hRHS0
  have iAB : Integrable (fun X => f X ^ 2 * (pBP u R j κ X * Z1) -
      F X ^ 2 * (g * pairGain n s ξ c₀ mexp j c X)) P := (hpI Z1).sub iG
  have iABC : Integrable (fun X => f X ^ 2 * (pBP u R j κ X * Z1) -
      F X ^ 2 * (g * pairGain n s ξ c₀ mexp j c X) -
      F X ^ 2 * ∑ i, gSecond γ b (ParticlePosition X i)) P := iAB.sub iS
  have hstep1 := integral_mono_ae hI iABC hpt
  rw [integral_sub iAB iS, integral_sub (hpI Z1) iG, hpa Z1] at hstep1
  -- `E[F² L♯²] ≤ 4 E[f² p_Q]`
  have hL4 : ∫ X, F X ^ 2 * Locc u j X ^ 2 ∂P ≤ 4 * Ip := by
    rw [hIpdef, ← hpa 4]
    refine integral_mono (integrable_sq_mul_Locc_sq hN1 hFin hFc1.continuous hFcs u j)
      (hpI 4) fun X => ?_
    show F X ^ 2 * Locc u j X ^ 2 ≤ f X ^ 2 * (pBP u R j κ X * 4)
    rw [hF2 X]
    exact pt_locc_alg (sq_nonneg _) (pBP_nonneg u R j κ X)
      (exp_Locc_le (WholeRmeso.one_le_Locc u j X) (Locc_le_Lsm u hN1 j X)).1
  have hzone2 := mul_le_mul_of_nonneg_left hL4 hEz
  -- C4: one-body terms
  have hone' : ∫ X, F X ^ 2 * ∑ i, ⟪gField γ b (ParticlePosition X i),
        gradient b (ParticlePosition X i)⟫ ∂P +
      1 / 2 * ∫ X, F X ^ 2 * ∑ i, gAccel γ b (ParticlePosition X i) ∂P ≤ A * Ip := by
    rw [hIpdef, ← integral_const_mul, ← integral_add iU (iA.const_mul _), ← hpa A]
    refine integral_mono (iU.add (iA.const_mul _)) (hpI A) fun X => ?_
    show F X ^ 2 * _ + 1 / 2 * (F X ^ 2 * _) ≤ f X ^ 2 * (pBP u R j κ X * A)
    rw [hF2 X]
    exact pt_one_alg (sq_nonneg _) (Real.exp_pos _).le (pBP_nonneg u R j κ X) hA (hone X)
      (exp_Locc_le (WholeRmeso.one_le_Locc u j X) (Locc_le_Lsm u hN1 j X)).2
  have htest := le_abs_self T
  have e1 : (Z1 + 4 * Ez + A) * Ip = Z1 * Ip + Ez * (4 * Ip) + A * Ip := by ring
  rw [e1]
  linarith

/-- **Lane I-C assembly.** -/
theorem bpBackgroundModulus_of_parts (hC1 : BPICDriftInst) (hC3 : BPICZoneInst)
    (hC4 : BPICOneBodyInst) (hT : BPICWeightTestInst) : BPBackgroundModulusStep := by
  intro d s bds hPar B L C₁ kap α η _ _
  have hPar' := hPar
  obtain ⟨hd, hs1, hs2, hbds⟩ := hPar
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hD2 : (2 : ℝ) ≤ D := by simp only [D]; exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u := wholeU (n + 1) s with hudef
  have hu : u = (D + s) / 2 := rfl
  by_cases hαc : 0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < D ∧ 0 ≤ L
  swap
  · -- no `ModulusAlt` background exists: the statement is vacuous
    have hξ0 : 0 < (s + 2 - D + 2) / 2 := by linarith
    refine ⟨(s + 2 - D + 2) / 2, ⌈2 / ((s + 2 - D + 2) / 2)⌉₊ + 1, 1, by linarith, by linarith,
      two_lt_mexp_mul hξ0, one_pos, ?_⟩
    intro CW _
    refine ⟨1, one_pos, 1, one_pos, 0, le_rfl, ?_⟩
    intro N _ β _ _ b hcls hM
    exact absurd ⟨hM.1, hM.2.1, hM.2.2.1, hcls.2.1.1⟩ hαc
  obtain ⟨hα0, hα1, hαd, hL0⟩ := hαc
  set ξ := (s + 2 - D + min 2 (1 + α)) / 2 with hξdef
  have hmin2 : min 2 (1 + α) ≤ 2 := min_le_left _ _
  have hminα : min 2 (1 + α) ≤ 1 + α := min_le_right _ _
  have hminl : s + 2 - D < min 2 (1 + α) := lt_min (by linarith) (by linarith)
  have hξl : s + 2 - D < ξ := by rw [hξdef]; linarith
  have hξ2 : ξ < 2 := by rw [hξdef]; linarith
  have hξα : ξ < 1 + α := by rw [hξdef]; linarith
  have hξ0 : 0 < ξ := by linarith
  set mexp := ⌈2 / ξ⌉₊ + 1 with hmexp
  obtain ⟨δ₁, c₀, c₁, hδ₁0, hδ₁1, hc₀, hc₀1, hc₁, hG⟩ :=
    hC1 n s bds B L hn hPar' hL0 ξ hξl hξ2 mexp
  set δ := min δ₁ (min (1 / 2) ((D - s) / 4)) with hδdef
  have hδ0 : 0 < δ := lt_min hδ₁0 (lt_min (by norm_num) (by linarith))
  have hδδ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδh : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδq : δ ≤ (D - s) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ1 : δ < 1 := by linarith
  have hδu : δ ≤ D - u := by rw [hu]; linarith
  refine ⟨ξ, mexp, δ, hξl, hξ2, two_lt_mexp_mul hξ0, hδ0, ?_⟩
  intro CW hCW
  obtain ⟨b₀, hb₀, CD, hCD, hG'⟩ := hG CW hCW
  obtain ⟨r₁, hr₁, Cz, hCz, hZone⟩ :=
    hC3 n s bds B L α hn hPar' hL0 hα0 hα1 ξ mexp c₀ c₁ hξl hξ2 hξα hc₀ hc₀1 hc₁ b₀ hb₀
  obtain ⟨C4, hC40, hOB⟩ := hC4 n s bds hn hPar' L ξ δ hL0 hξ0 hξ2 hδ0 hδ1 hδu b₀ hb₀
  obtain ⟨Ct, hCt, hTest⟩ := hT n s bds hn hPar' L α ξ hL0 hξ0 hξ2 b₀ hb₀
  set Ka := 4 * CD + 8 * Cz + C4 with hKadef
  have hKa : 0 ≤ Ka := by positivity
  refine ⟨b₀, hb₀, r₁, hr₁, Ka + Ct, by positivity, ?_⟩
  intro N hN β hβ0 hβB b hcls hM f hf hfc R j _ hjr W hW
  have hN1 : 1 ≤ N := by omega
  have hB : 0 ≤ B := hβ0.trans hβB
  have hb : ContDiff ℝ ∞ b := hcls.1
  have hSB : SmoothBackground (n + 1) L α b := smoothBackground_of_bp hb hcls.2.1 hM
  have hbL : ∀ x, ‖fderiv ℝ b x‖ ≤ L := hSB.2.1
  have hP : IsProbabilityMeasure (bpLaw (n + 1) N s bds β b) :=
    isProbability_bpLaw (by omega) hs0 hbds.le hβ0 hcls.2.1.2.2.1
  have hFin : IsFiniteMeasure (bpLaw (n + 1) N s bds β b) := inferInstance
  -- constants
  set m := mr N u j with hmdef
  have hm0 : 0 ≤ m := mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg (WholeRmeso.side_pos j).le _)
  set K := Kj mexp j with hKdef
  have hJ : 1 ≤ JJ j := by unfold JJ; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  have hK1 : 1 ≤ K := one_le_pow₀ hJ
  have hK0 : 0 ≤ K := by linarith
  have hr0 := WholeRmeso.side_pos j
  have hr1 : side j ≤ 1 := WholeRmeso.side_le_one j
  have hrδ : 0 ≤ side j ^ δ := Real.rpow_nonneg hr0.le _
  have hrδ₁ : side j ^ δ₁ ≤ side j ^ δ := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hδδ₁
  have hrus : 0 ≤ side j ^ (u - s) := Real.rpow_nonneg hr0.le _
  have hKs : 0 ≤ K ^ (s + 2) := Real.rpow_nonneg hK0 _
  have hKξ : 0 ≤ K ^ (-ξ) := Real.rpow_nonneg hK0 _
  set e := JJ j * side j ^ δ + K ^ (-ξ) + B * K ^ (s + 2) * side j ^ (u - s) with hedef
  have hBK : 0 ≤ B * K ^ (s + 2) * side j ^ (u - s) := by positivity
  have hJr : 0 ≤ JJ j * side j ^ δ := by positivity
  have he0 : 0 ≤ e := by positivity
  have hme : 0 ≤ m * e := mul_nonneg hm0 he0
  -- cell constants
  set Ez := Cz * (B * m * (K ^ (s + 2) * side j ^ (u - s) + K ^ (-ξ) * side j ^ (1 + u - s)))
    with hEzdef
  have hEz0 : 0 ≤ Ez := by
    have := Real.rpow_nonneg hr0.le (1 + u - s); positivity
  have hEz : 4 * Ez ≤ 8 * Cz * (m * e) := by
    have h := zone_err_le (u := u) hB hm0 hK1 hr0 hr1 hs0.le hξ0.le
    have hBe : B * K ^ (s + 2) * side j ^ (u - s) ≤ e := by
      rw [hedef]; linarith only [hJr, hKξ]
    have h2 := mul_le_mul_of_nonneg_left hBe hm0
    have h3 : B * m * (K ^ (s + 2) * side j ^ (u - s) + K ^ (-ξ) * side j ^ (1 + u - s)) ≤
        2 * (m * e) := by linarith only [h, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 hCz
    rw [hEzdef]; linarith only [h4]
  set A := C4 * m * (side j ^ δ + K ^ (-ξ)) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hAe : A ≤ C4 * (m * e) := by
    have h1 : side j ^ δ ≤ JJ j * side j ^ δ := le_mul_of_one_le_left hrδ hJ
    have h2 : side j ^ δ + K ^ (-ξ) ≤ e := by rw [hedef]; linarith only [h1, hBK]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC40 hm0)
    rw [hAdef]; linarith only [h3]
  set Z1 := 4 * CD * (m * e) with hZ1def
  have hZ10 : 0 ≤ Z1 := by positivity
  have hcellc : Z1 + 4 * Ez + A ≤ Ka * (m * e) := by
    rw [hKadef, hZ1def]; linarith only [hEz, hAe]
  have hle1 : JJ j * side j ^ δ₁ + K ^ (-ξ) + B * K ^ (s + 2) * side j ^ (u - s) ≤ e := by
    have := mul_le_mul_of_nonneg_left hrδ₁ (le_trans zero_le_one hJ)
    rw [hedef]; linarith only [this]
  have hcell : ∀ κ : Fin (n + 1) → ℤ,
      ∫ X, f X ^ 2 * wBP u R j κ X *
          bpDriftBracket (n + 1) N s bds β b ξ b₀ mexp j (cellCenter j κ) (W κ) X
          ∂bpLaw (n + 1) N s bds β b ≤
        Ka * (m * e) * ∫ X, f X ^ 2 * pBP u R j κ X ∂bpLaw (n + 1) N s bds β b +
          2 * |∫ X, hBP u R j κ f X *
            ⟪gradient (hBP u R j κ f) X,
              commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
                (cellCenter j κ)) b) X⟫ ∂bpLaw (n + 1) N s bds β b| := by
    intro κ
    have hIp0 : 0 ≤ ∫ X, f X ^ 2 * pBP u R j κ X ∂bpLaw (n + 1) N s bds β b :=
      integral_nonneg fun X => mul_nonneg (sq_nonneg _) (pBP_nonneg u R j κ X)
    have hdrift := fun X hX => hG' N hN β hβ0 hβB b hb hbL j (cellCenter j κ) (W κ) (hW κ) X hX
    have hEG : ∀ X : ParticleConfig (n + 1) N, Real.exp (-Lsm u j X) * (CD * (Locc u j X ^ 2 * m * side j ^ δ₁ +
        B * Locc u j X ^ 2 * m * K ^ (s + 2) * side j ^ (u - s) +
        K ^ (-ξ) * m * Locc u j X)) ≤ Z1 := fun X => by
      have h1 := exp_drift_le hCD hm0 (Real.rpow_nonneg hr0.le δ₁) hJ hB hKs hrus hKξ
        (WholeRmeso.one_le_Locc u j X) (Locc_le_Lsm u hN1 j X)
      have h2 : 4 * CD * (m * (JJ j * side j ^ δ₁ + K ^ (-ξ) +
          B * K ^ (s + 2) * side j ^ (u - s))) ≤ Z1 := by
        rw [hZ1def]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 hm0)
          (mul_nonneg (by norm_num) hCD)
      exact h1.trans h2
    have h := cell_bound hN hs0 hbds hβ0 R κ (cellCenter j κ) (W κ) hb hP hf hfc
      (by linarith only [hξl]) hEz0 hA0 hZ10 _ hEG hdrift
      (hZone N hN β hβ0 hβB b hSB _ (contDiff_hBP u R j κ (hf.of_le (by norm_cast)))
        (hasCompactSupport_hBP u R j κ hfc) j (cellCenter j κ) hjr)
      (fun X => by
        have h1 := hOB mexp N j (cellCenter j κ) X b hbL
        have e1 : C4 * Locc u j X * m * (side j ^ δ + K ^ (-ξ)) = A * Locc u j X := by
          rw [hAdef]; ring
        rw [← e1]; exact h1)
    refine h.trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_right hcellc hIp0
  -- summation over the box
  have hpI' : ∀ κ : Fin (n + 1) → ℤ,
      Integrable (fun X => f X ^ 2 * pBP u R j κ X) (bpLaw (n + 1) N s bds β b) :=
    fun κ => integrable_sq_mul_cont hFin hf.continuous hfc
      ((contDiff_aBP (N := N) u j κ (n := 0)).continuous.div
        (contDiff_DBP (N := N) u R j (n := 0)).continuous fun X => (DBP_pos u R j X).ne')
  have hf2 : Integrable (fun X => f X ^ 2) (bpLaw (n + 1) N s bds β b) := by
    have := integrable_sq_mul_cont hFin hf.continuous hfc (continuous_const (y := (1 : ℝ)))
    simpa using this
  have hsum : ∑ κ ∈ boxCells (n + 1) R j,
      ∫ X, f X ^ 2 * pBP u R j κ X ∂bpLaw (n + 1) N s bds β b ≤
      ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b := by
    rw [← integral_finsetSum _ fun κ _ => hpI' κ]
    refine integral_mono (integrable_finsetSum _ fun κ _ => hpI' κ) hf2 fun X => ?_
    have hs := sum_pBP_le_one u R j X
    show ∑ κ ∈ boxCells (n + 1) R j, f X ^ 2 * pBP u R j κ X ≤ f X ^ 2
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hs (sq_nonneg (f X))
    linarith
  have htest := hTest N hN (bpLaw (n + 1) N s bds β b) hFin b hSB f hf hfc R mexp j
  refine (Finset.sum_le_sum fun κ _ => hcell κ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- final arithmetic
  have hE0 : 0 ≤ ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ PhysicalEnergy (bpLaw (n + 1) N s bds β b) f :=
    integral_nonneg fun X => sq_nonneg _
  have hsq : 0 ≤ side j * √(m * (∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) *
      PhysicalEnergy (bpLaw (n + 1) N s bds β b) f) :=
    mul_nonneg hr0.le (Real.sqrt_nonneg _)
  have hEE : 0 ≤ m * side j ^ 2 * PhysicalEnergy (bpLaw (n + 1) N s bds β b) f := by positivity
  have hJ36 : JJ j ^ 3 ≤ JJ j ^ 6 := pow_le_pow_right₀ hJ (by norm_num)
  have hJ3E : JJ j ^ 3 * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b ≤
      JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b :=
    mul_le_mul_of_nonneg_right hJ36 hE0
  have hJ6 : 0 ≤ JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b := by positivity
  have hA := mul_le_mul_of_nonneg_left hsum (mul_nonneg hKa hme)
  have hmeE : 0 ≤ m * e * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b := mul_nonneg hme hE0
  calc Ka * (m * e) * ∑ κ ∈ boxCells (n + 1) R j,
          ∫ X, f X ^ 2 * pBP u R j κ X ∂bpLaw (n + 1) N s bds β b + _
      ≤ Ka * (m * e) * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b + Ct *
          (side j * √(m * (∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) *
            PhysicalEnergy (bpLaw (n + 1) N s bds β b) f) +
          JJ j ^ 3 * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) := add_le_add hA htest
    _ = Ka * (m * e * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) + Ct *
          (side j * √(m * (∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) *
            PhysicalEnergy (bpLaw (n + 1) N s bds β b) f) +
          JJ j ^ 3 * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) := by ring
    _ ≤ (Ka + Ct) * (m * e * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b +
          side j * √(m * (∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) *
            PhysicalEnergy (bpLaw (n + 1) N s bds β b) f) +
          m * side j ^ 2 * PhysicalEnergy (bpLaw (n + 1) N s bds β b) f) :=
        final_le hKa hCt hmeE hJ6 hsq hEE hJ3E

end RieszPoincare.Providers.BPIC
