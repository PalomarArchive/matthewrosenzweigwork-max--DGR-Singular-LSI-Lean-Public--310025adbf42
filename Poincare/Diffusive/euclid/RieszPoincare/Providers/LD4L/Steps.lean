import RieszPoincare.Providers.LD4.Steps
import RieszPoincare.Providers.EuclidLimFirst.ThetaPair
import RieszPoincare.Providers.BPFixed.Basic

set_option autoImplicit false

/-!
# Sub-step `Prop`s and assembly for LD-4 `LD4.LD4LimitPassStep` (E-67)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3926–L3932
("When `β>0`, the symmetrized pair force against `v` passes to the profile, since after cutting
off the diagonal, `(v(x)−v(y))·∇g(x−y)` belongs to `C₀(ℝ^{2d})` … and the diagonal error is
`O(δ^{t−s})` by the moment bound.  When `β=0`, the pair term tends to zero by the `β_N^{1−s/t}`


## Route (and one proof-route deviation)
For a cutoff radius `r > 0` write `farIntegrand … r` for `ldIntegrand` with the pair force
`q_v = pairForce` replaced by its diagonal cutoff `pfR … r = q_v · χ_r(x−y)`
(`EuclidLimFirst.PairCutoff`).
* **L-a/L-b** `LD4LFarPassStep`: `pfR` is continuous and vanishes when one point escapes, so the
  cut-off functional passes to every cylinder law limit (one-point-escape `C₀` approximation by
  `C_c ⊗ C_c` sums, Stone–Weierstrass), for every `β`.
* **L-c, pre-limit** `LD4LNearStep`: `|E_ν[G·(ldIntegrand − farIntegrand)]| ≤ c r^{t−s}`
  uniformly in `k`, from the first half of `BPSeqShearBound`
  (`β_k N^{-2} E∑_{i≠j}|xᵢ−xⱼ|^{-t} ≤ C`).
* **L-c, limit** `LD4LThetaStep`: `Θ`-integrability of `ldIntegrand` and
  `|E_Θ[G·(ldIntegrand − farIntegrand)]| ≤ c r^{t−s}`, from `E_Θ[pairEnergy t] < ∞` (`β > 0`;
  the pair term is `0` at `β = 0`).
* **L-e** `ld4LimitPass_of_steps`: `ε/3` in `r`.

*Route deviation (L-d).* The `β = 0` case needs no separate `β_k^{1−s/t}` interpolation: the
near-diagonal part is `O(r^{t−s})` uniformly in `k` for every `β_k ≥ 0` (the shear bound carries
the factor `β_k`), and the far part is a bounded `C₀` functional multiplied by `β_k → 0`.  This is

-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4L

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit RieszPoincare.Providers.LD4
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst

variable {d : ℕ}

/-- `ldIntegrand` with the pair force cut off near the diagonal at radius `r`:
`σ(∫ div v dμ − (β/2)∬ q_v χ_r dμdμ) − L∫|v|dμ`. -/
noncomputable def farIntegrand (s bds β L σ r : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : ℝ :=
  σ * (∫ x, divergence v x ∂μ - β / 2 * ∫ p, pfR s bds v r p ∂(μ.prod μ)) -
    L * ∫ x, ‖v x‖ ∂μ

/-- **L-a/L-b** (L3926–L3930, one-point escape): the cut-off weighted functional is integrable on
both sides and passes to every cylinder law limit. -/
def LD4LFarPassStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ τ : ℕ → ℕ, StrictMono τ → ∀ β : ℝ, Tendsto (fun k => βs (τ k)) atTop (𝓝 β) →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ →
  ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
  ∀ σ r : ℝ, 0 < r →
  ∀ (n : ℕ) (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ), CylWeightData φ Φ →
    Tendsto (fun k => ∫ X, cylW φ Φ (tagMeasure X) *
        farIntegrand s bds (βs (τ k)) L σ r v (tagMeasure X) ∂(bpNu d s bds N βs bs g (τ k)))
      atTop (𝓝 (∫ μ, cylW φ Φ μ * farIntegrand s bds β L σ r v μ ∂Θ))

/-- **L-c, pre-limit** (L3929–L3930 "the diagonal error is `O(δ^{t−s})` by the moment bound"):
uniformly in `k` and in the cutoff radius `r`. -/
def LD4LNearStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ t C : ℝ, s < t → t < d → BPSeqShearBound d s bds N βs bs g t C →
  ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
  ∀ σ : ℝ, |σ| ≤ 1 →
  ∀ (n : ℕ) (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ), CylWeightData φ Φ →
  ∃ c : ℝ, ∀ r : ℝ, 0 < r → ∀ k : ℕ,
    |(∫ X, cylW φ Φ (tagMeasure X) * ldIntegrand s bds (βs k) L σ v (tagMeasure X)
        ∂(bpNu d s bds N βs bs g k)) -
      ∫ X, cylW φ Φ (tagMeasure X) * farIntegrand s bds (βs k) L σ r v (tagMeasure X)
        ∂(bpNu d s bds N βs bs g k)| ≤ c * r ^ (t - s)

/--
dominator): `Θ`-integrability of `ldIntegrand` and the limit-side diagonal error. -/
def LD4LThetaStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ t : ℝ, s < t → t < d → ∀ β : ℝ, 0 ≤ β →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → (0 < β → ∫⁻ μ, pairEnergy t μ ∂Θ < ⊤) →
  ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
  ∀ L σ : ℝ, |σ| ≤ 1 →
    Integrable (fun μ => ldIntegrand s bds β L σ v μ) Θ ∧
    ∀ (n : ℕ) (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ), CylWeightData φ Φ →
    ∃ c : ℝ, ∀ r : ℝ, 0 < r →
      |(∫ μ, cylW φ Φ μ * ldIntegrand s bds β L σ v μ ∂Θ) -
        ∫ μ, cylW φ Φ μ * farIntegrand s bds β L σ r v μ ∂Θ| ≤ c * r ^ (t - s)

/-! ### L-e: assembly -/

/-- `ε/3` in the cutoff radius. -/
theorem tendsto_of_cutoff_approx {x : ℕ → ℝ} {y c e : ℝ} (he : 0 < e)
    (h : ∀ r : ℝ, 0 < r → ∃ (z : ℕ → ℝ) (z₀ : ℝ), Tendsto z atTop (𝓝 z₀) ∧
      (∀ k, |x k - z k| ≤ c * r ^ e) ∧ |y - z₀| ≤ c * r ^ e) :
    Tendsto x atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set r : ℝ := (ε / (3 * (|c| + 1))) ^ e⁻¹ with hr
  have hc1 : 0 < |c| + 1 := by positivity
  have hq : 0 < ε / (3 * (|c| + 1)) := by positivity
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq _
  have hre : r ^ e = ε / (3 * (|c| + 1)) := by
    rw [hr, ← Real.rpow_mul hq.le, inv_mul_cancel₀ he.ne', Real.rpow_one]
  have hbound : c * r ^ e < ε / 3 := by
    rw [hre]
    calc c * (ε / (3 * (|c| + 1))) ≤ |c| * (ε / (3 * (|c| + 1))) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hq.le
      _ < (|c| + 1) * (ε / (3 * (|c| + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) hq
      _ = ε / 3 := by field_simp
  obtain ⟨z, z₀, hz, hxz, hyz⟩ := h r hr0
  rw [Metric.tendsto_atTop] at hz
  obtain ⟨K, hK⟩ := hz (ε / 3) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  have h1 := hK k hk
  rw [Real.dist_eq] at h1 ⊢
  have h2 := hxz k
  calc |x k - y| = |(x k - z k) + (z k - z₀) + (z₀ - y)| := by ring_nf
    _ ≤ |x k - z k| + |z k - z₀| + |z₀ - y| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm z₀ y]; linarith
    _ = ε := by ring

/-- **Assembly (L-e).** `LD4LimitPassStep` from the three sub-steps. -/
theorem ld4LimitPass_of_steps (hF : LD4LFarPassStep) (hN : LD4LNearStep)
    (hT : LD4LThetaStep) : LD4LimitPassStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hsh τ hτ β hβ Θ hΘ hmass hlim hE
    v hv hvc σ hσ
  have hβ0 : 0 ≤ β :=
    ge_of_tendsto' hβ fun k => (hseq.2.2.1 (τ k)).1
  obtain ⟨hint, hT'⟩ := hT d s bds hP t hst htd β hβ0 Θ hΘ hmass hE v hv hvc L σ hσ
  refine ⟨hint, fun n φ Φ hΦ => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hN d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hsh v hv hvc σ hσ n φ Φ hΦ
  obtain ⟨c₂, hc₂⟩ := hT' n φ Φ hΦ
  refine tendsto_of_cutoff_approx (c := |c₁| + |c₂|) (e := t - s) (by linarith) fun r hr => ?_
  have hre : 0 ≤ r ^ (t - s) := Real.rpow_nonneg hr.le _
  refine ⟨_, _, hF d s bds hP B L C₁ κ α N βs bs g hseq τ hτ β hβ Θ hΘ hmass hlim v hv hvc σ r hr
    n φ Φ hΦ, fun k => (hc₁ r hr (τ k)).trans ?_, (hc₂ r hr).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_abs_self c₁).trans (by linarith [abs_nonneg c₂])) hre
  · exact mul_le_mul_of_nonneg_right ((le_abs_self c₂).trans (by linarith [abs_nonneg c₁])) hre

end RieszPoincare.Providers.LD4L
