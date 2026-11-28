import RieszPoincare.Providers.BPIC.Assembly
import RieszPoincare.Providers.BgOne.Cell

set_option autoImplicit false

/-!
# Lane I-C instances C1, C3 and C4 (one-body)

* `bpICDriftInst : BPICDriftInst` — from `BPDrift.gainDriftStep` with `V = −b`, `cc = 1`,
  `Λ = L` (`|∇(−b)| = |∇b| ≤ L ≤ L(1 + R_x)`); the gain coefficient
  `(sbβ/N/s)·b₀r^{2−ξ}(c₁/2)` is `(c₁/2)(bβ/N)q`, `closePairGain … (lamJ m j) = pairGain` by
  definition, and `q·oneBodySecond(−b) = −∑ gSecond γ b` (`oneBodySecond_neg`).
* `bpICZoneInst : BPICZoneInst` — `BgZone.pBgZoneStep` at `V₀ = 0`: the law

* `bpICOneBodyInst : BPICOneBodyInst` — `BgOne.bgOne_cell_pointwise` at `V₀ = 0`, `W = 0`,
  `cc = 1`, `Λ = C_W = 0`, with `A = C_pop L♯` (`ballPopulationStep`); the `∇b·W` and `Z·∇V₀`
  terms vanish.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BPIC

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp RieszPoincare.Providers.BgZone
open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPInter

/-- **C1 instance proved.** -/
theorem bpICDriftInst : BPICDriftInst := by
  intro n s bds B L hn hPar hL ξ hξl hξ2 mexp
  obtain ⟨hd, hs1, hs2, hbds⟩ := hPar
  have hD : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨δ, c₀, c₁, hδ0, hδ1, hc₀, hc₀1, hc₁, hG⟩ :=
    BPDrift.gainDriftStep n s bds B L hn hs1 hs2 hbds hL ξ hξl hξ2 mexp
  refine ⟨δ, c₀, c₁ / 2, hδ0, hδ1, hc₀, hc₀1, by positivity, ?_⟩
  intro CW hCW
  obtain ⟨b₀, hb₀, C, hC, hG'⟩ := hG CW hCW
  refine ⟨b₀, hb₀, C, hC, ?_⟩
  intro N hN β hβ0 hβB b hb hbL j c W hW X hX
  have hgrad : ∀ x, ‖gradient (fun x => -b x) x‖ ≤ L * (1 + RX j c x) := by
    intro x
    have h1 : ‖gradient (fun x => -b x) x‖ = ‖fderiv ℝ b x‖ := by
      have e : fderiv ℝ (fun x => -b x) x = -fderiv ℝ b x := fderiv_fun_neg
      rw [gradient, LinearIsometryEquiv.norm_map, e, norm_neg]
    have hR := RieszPoincare.Providers.WholeRmesoDrift.RX_pos j c x
    rw [h1]
    nlinarith [hbL x]
  have h := hG' N hN β hβ0 hβB j c W hW 1 le_rfl (fun x => -b x) (hb.neg.of_le (by norm_cast))
    hgrad X hX
  rw [oneBodySecond_neg] at h
  have hgain : s * bds * β / N / s * (b₀ * side j ^ (2 - ξ) * (c₁ / 2) *
      BPDrift.closePairGain n s ξ c₀ (lamJ mexp j) j c X) =
      c₁ / 2 * (bds * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X := by
    have e : BPDrift.closePairGain n s ξ c₀ (lamJ mexp j) j c X = pairGain n s ξ c₀ mexp j c X :=
      rfl
    rw [e]
    field_simp
  rw [hgain, one_mul] at h
  unfold bpDriftBracket
  linarith

/-- **C3 instance proved.** -/
theorem bpICZoneInst : BPICZoneInst := by
  intro n s bds B L α hn hPar hL hα0 hα1 ξ mexp c₀ c₁ hξl hξ2 hξα hc₀ hc₀1 hc₁ b₀ hb₀
  obtain ⟨_, hs1, hs2, hbds⟩ := hPar
  obtain ⟨r₁, hr₁, C, hC, h⟩ :=
    pBgZoneStep n s bds B L α hn hs1 hs2 hbds hL hα0 hα1 ξ mexp c₀ c₁ hξl hξ2 hξα hc₀ hc₀1 hc₁
      b₀ hb₀
  refine ⟨r₁, hr₁, C, hC, fun N hN β hβ0 hβB b hb F hF hFc j c hj => ?_⟩
  have h' := h N hN β hβ0 hβB (fun _ => 0) b contDiff_const hb F hF hFc j c hj
  simp only [zero_sub] at h'
  exact h'

/-- **C4 (one-body) instance proved** from `BgOne.bgOne_cell_pointwise`. -/
theorem bpICOneBodyInst : BPICOneBodyInst := by
  intro n s bds hn hPar L ξ δ hL hξ0 hξ2 hδ0 hδ1 hδu b₀ hb₀
  obtain ⟨hd, hs1, hs2, _⟩ := hPar
  have hD : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hu : wholeU (n + 1) s = (((n + 1 : ℕ) : ℝ) + s) / 2 := rfl
  have hu0 : 0 < wholeU (n + 1) s := by rw [hu]; linarith
  have hud : wholeU (n + 1) s < ((n + 1 : ℕ) : ℝ) := by rw [hu]; linarith
  obtain ⟨Cpop, hCpop, hpop⟩ := ballPopulationStep (n + 1) (wholeU (n + 1) s) hu0.le
  obtain ⟨C0, hC0, hcell⟩ := BgOne.bgOne_cell_pointwise n hn hu0 hud hδ0 hδ1 hδu hξ0 hξ2
    hb₀.le hL (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  refine ⟨C0 * Cpop, mul_nonneg hC0 (by linarith), ?_⟩
  intro mexp N j c X b hbL
  have hA : 1 ≤ Cpop * Locc (wholeU (n + 1) s) j X := by
    have := WholeRmesoDrift.one_le_Locc (wholeU (n + 1) s) j X
    nlinarith
  have h := hcell mexp N j (Cpop * Locc (wholeU (n + 1) s) j X) 1 c X (fun _ => 0) b
    (fun _ => 0) hA (hpop N j X) le_rfl hbL
    (fun x => by simp [gradient_fun_const])
    (fun x => by simp)
  have h0 : 0 ≤ |∑ i, fderiv ℝ b (ParticlePosition X i) ((fun _ => (0 : OneParticle (n + 1)))
      (ParticlePosition X i))| := abs_nonneg _
  have h1 : 0 ≤ |∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b
      (ParticlePosition X i), gradient (fun _ => (0 : ℝ)) (ParticlePosition X i)⟫| := abs_nonneg _
  have e : C0 * (Cpop * Locc (wholeU (n + 1) s) j X) * mr N (wholeU (n + 1) s) j *
      (1 * side j ^ δ + Kj mexp j ^ (-ξ)) =
      C0 * Cpop * Locc (wholeU (n + 1) s) j X * mr N (wholeU (n + 1) s) j *
        (side j ^ δ + Kj mexp j ^ (-ξ)) := by ring
  rw [e] at h
  linarith

end RieszPoincare.Providers.BPIC
