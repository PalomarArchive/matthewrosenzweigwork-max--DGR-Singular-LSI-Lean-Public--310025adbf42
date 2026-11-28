import RieszPoincare.Providers.LD2.Steps
import RieszPoincare.Providers.EuclidFourier.LimitPrep

set_option autoImplicit false

/-!
# LD-2a `LD2EmpiricalStep`: sub-step `Prop`s and assembly (E-68)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3815–L3831.
Target: `RieszPoincare.Providers.LD2.LD2EmpiricalStep` (frozen, `LD2/Steps.lean`).


The mollifier is the centred Gaussian `γ_ε = gaussMeas ε` with covariance `ε I`
(density `∝ e^{-|u|²/(2ε)}`), so `|γ̂_ε(ζ)|² = e^{-ε|ζ|²}`.  The mollified kernel is
`smoothK s R ε z = E negT_R(z + U − V)`, `U, V` independent `γ_ε`.

Every `…Step` below is a `Prop` (NOT a theorem):

* `GaussLawStep` (E1): `γ_ε` is a probability measure with `|γ̂_ε(ζ)|² = e^{-ε|ζ|²}`;
* `GaussPairUnifStep` (E2): `sup_z E|z+U−V|^{-a} < ∞` (`0 < a < d`, fixed `ε`);
* `GaussPairScaleFreeStep` (E5a): `E|z+U−V|^{-a} ≤ C|z|^{-a}`, `C` independent of `ε`, `z`;
* `GaussTailStep` (E5b input): `γ_ε{|u| ≥ r} → 0` as `ε → 0`;
* `KernelCompareStep` (E5): `smoothK ≤ negT + θ|z|^{-t} + θ` off the origin, small `ε`;
* `SmoothedEnergyStep` (E1–E4): `∫ w_{R,ε}|μ̃̂|² ≤ A N^{-2} ∑_{i,j} smoothK(xᵢ − xⱼ)`.

`ld2Empirical_of_steps` (E6) proves `SmoothedEnergyStep → KernelCompareStep → LD2EmpiricalStep`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.LD2A

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.LD2
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- The centred Gaussian density with covariance `ε I`:
`e^{-|u|²/(2ε)} / ∫ e^{-|v|²/(2ε)} dv`. -/
noncomputable def gaussPdf (ε : ℝ) (u : OneParticle d) : ℝ :=
  Real.exp (-(2 * ε)⁻¹ * ‖u‖ ^ 2) / ∫ v : OneParticle d, Real.exp (-(2 * ε)⁻¹ * ‖v‖ ^ 2)

/-- The Gaussian mollifier `γ_ε`. -/
noncomputable def gaussMeas (ε : ℝ) : Measure (OneParticle d) :=
  volume.withDensity fun u => ENNReal.ofReal (gaussPdf ε u)

/-- The doubly mollified annular kernel `K_ε(z) = E negT_R(z + U − V)`, `U, V ~ γ_ε` i.i.d. -/
noncomputable def smoothK (s R ε : ℝ) (z : OneParticle d) : ℝ :=
  ∫ p, negT s R (z + p.1 - p.2) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε))

/-- **E1.** `γ_ε` is a probability measure and `|γ̂_ε(ζ)|² = e^{-ε|ζ|²}`. -/
def GaussLawStep : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → IsProbabilityMeasure (gaussMeas (d := d) ε) ∧
    ∀ ζ : OneParticle d, ‖charFun (gaussMeas (d := d) ε) ζ‖ ^ 2 = Real.exp (-ε * ‖ζ‖ ^ 2)

/-- **E2.** For fixed `ε`, `E|z + U − V|^{-a}` is bounded uniformly in `z` (`0 < a < d`). -/
def GaussPairUnifStep : Prop :=
  ∀ (d : ℕ) (a : ℝ), 1 ≤ d → 0 < a → a < d → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
    ∀ z : OneParticle d, ∫⁻ p, ‖z + p.1 - p.2‖ₑ ^ (-a)
      ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤ ENNReal.ofReal M

/-- **E5a.** Scale-free Gaussian bound `E|z + U − V|^{-a} ≤ C|z|^{-a}`, `C` independent of
`ε` and `z` (`0 < a < d`; at `z = 0` the right side is `⊤`). -/
def GaussPairScaleFreeStep : Prop :=
  ∀ (d : ℕ) (a : ℝ), 1 ≤ d → 0 < a → a < d → ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ z : OneParticle d, ∫⁻ p, ‖z + p.1 - p.2‖ₑ ^ (-a)
      ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤ ENNReal.ofReal C * ‖z‖ₑ ^ (-a)

/-- **E5b input.** Gaussian tail: `γ_ε{|u| ≥ r} → 0` as `ε → 0`. -/
def GaussTailStep : Prop :=
  ∀ (d : ℕ) (r θ : ℝ), 0 < r → 0 < θ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    gaussMeas (d := d) ε {u | r ≤ ‖u‖} ≤ ENNReal.ofReal θ

/-- **E5.** Pointwise comparison of the mollified kernel with `negT` off the origin, uniformly
in `z ≠ 0` for all small `ε` (`ε₀` depends on `R`, `θ`). -/
def KernelCompareStep : Prop :=
  ∀ (d : ℕ) (s : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → ∀ t : ℝ, s < t → t < d →
  ∀ R : ℝ, 1 ≤ R → ∀ θ : ℝ, 0 < θ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ z : OneParticle d, z ≠ 0 → smoothK s R ε z ≤ negT s R z + θ * ‖z‖ ^ (-t) + θ

/-- **E1–E4.** Fourier comparison for `μ̃ * γ_ε` (`Jfun_le`, `euMult`) and expansion of the
double integral: `∫ w_{R,ε}|μ̃̂|² ≤ A N^{-2} ∑_{i,j} K_ε(xᵢ − xⱼ)`, `A` independent of
`R`, `ε`, `N`. -/
def SmoothedEnergyStep : Prop :=
  ∀ (d : ℕ) (s : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d →
  ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 0 < N →
  ∀ X : ParticleConfig d N,
    ∫ ζ, ld2Weight s R ε ζ * ‖charFun (tagMeasure X) ζ‖ ^ 2 ≤
      A * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        smoothK s R ε (ParticlePosition X i - ParticlePosition X j))

/-! ### E6: summation -/

/-- Pairwise kernel comparison summed over all label pairs. -/
lemma sum_smoothK_le {s R ε t θ : ℝ} (hθ : 0 ≤ θ) {N : ℕ} (X : ParticleConfig d N)
    (hX : ∀ i j, i ≠ j → ParticlePosition X i ≠ ParticlePosition X j)
    (hK : ∀ z : OneParticle d, z ≠ 0 → smoothK s R ε z ≤ negT s R z + θ * ‖z‖ ^ (-t) + θ) :
    ∑ i : Fin N, ∑ j : Fin N, smoothK s R ε (ParticlePosition X i - ParticlePosition X j) ≤
      pairNegT s R X + θ * distinctPairSum t X + θ * (N : ℝ) ^ 2 +
        (N : ℝ) * smoothK s R ε (0 : OneParticle d) := by
  have hpt : ∀ i j : Fin N, smoothK s R ε (ParticlePosition X i - ParticlePosition X j) ≤
      (if i ≠ j then negT s R (ParticlePosition X i - ParticlePosition X j) else 0) +
      θ * (if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) + θ +
      (if i = j then smoothK s R ε (0 : OneParticle d) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hθ]
    · rw [if_pos hij, if_pos hij, if_neg hij, add_zero]
      exact hK _ (sub_ne_zero.2 (hX i j hij))
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j).trans (le_of_eq ?_)
  unfold pairNegT distinctPairSum
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma distinctPairSum_nonneg {N : ℕ} (t : ℝ) (X : ParticleConfig d N) :
    0 ≤ distinctPairSum t X := by
  unfold distinctPairSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- **Assembly (E6).** -/
theorem ld2Empirical_of_steps (hE : SmoothedEnergyStep) (hK : KernelCompareStep) :
    LD2EmpiricalStep := by
  intro d s hd hds hsd t hst htd
  obtain ⟨A, hA0, hA⟩ := hE d s hd hds hsd
  refine ⟨A, hA0, fun R hR η hη => ?_⟩
  have hθ : 0 < η / (A + 1) := by positivity
  obtain ⟨ε₀, hε₀, hK'⟩ := hK d s hd hds hsd t hst htd R hR (η / (A + 1)) hθ
  refine ⟨ε₀, hε₀, fun ε hε hεle => ⟨A * smoothK s R ε (0 : OneParticle d), fun N hN X hX => ?_⟩⟩
  refine (hA R hR ε hε N hN X).trans ?_
  have hsum := sum_smoothK_le (t := t) hθ.le X hX (hK' ε hε hεle)
  set θ := η / (A + 1) with hθdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hAθ : A * θ ≤ η := by
    rw [hθdef, mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hD := distinctPairSum_nonneg t X
  have h1 : A * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      smoothK s R ε (ParticlePosition X i - ParticlePosition X j)) ≤
      A * (((N : ℝ) ^ 2)⁻¹ * (pairNegT s R X + θ * distinctPairSum t X + θ * (N : ℝ) ^ 2 +
        (N : ℝ) * smoothK s R ε (0 : OneParticle d))) := by
    gcongr
  have e : A * (((N : ℝ) ^ 2)⁻¹ * (pairNegT s R X + θ * distinctPairSum t X + θ * (N : ℝ) ^ 2 +
        (N : ℝ) * smoothK s R ε (0 : OneParticle d))) = A * (pairNegT s R X / (N : ℝ) ^ 2) +
        (A * θ) * (distinctPairSum t X / (N : ℝ) ^ 2) + A * θ + A * smoothK s R ε (0 : OneParticle d) / (N : ℝ) := by
    field_simp
  have h2 : (A * θ) * (distinctPairSum t X / (N : ℝ) ^ 2) ≤
      η * (distinctPairSum t X / (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hAθ (by positivity)
  rw [e] at h1
  linarith

end RieszPoincare.Providers.LD2A
