module

public import RieszPoincare.Providers.SmoothCase.Micro.DiluteMult
public import RieszPoincare.Providers.BulkCube.Scaling

@[expose] public section

set_option autoImplicit false

/-!
# `lem:dilute` with a multiplier, in Euclidean block coordinates

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper for `eq:microsum#apply-dilute`,
source L1484–L1495). `dilute_euclid` transports `Micro.dilute_mult` (flat coordinates
`Fin n × Fin d → ℝ`, kernel `G`, coupling `γ`) to `EuclideanSpace ℝ (Fin n × Fin d)` on the unit
box `box01 n d = [0,1]^{n×d}` with the pure Riesz kernel `G(z) = c ‖z‖^{-s}` (so the kernel
hypothesis of `lem:dilute` holds with `C₀ = 0`): the Gibbs weight `e^{-H_0}` becomes
`exp(-rieszInteraction A s ·)` with `γ = A n / c`, and `γ n^{2s+3} ≤ 1 ⟺ A n^{2s+4} ≤ c`.
-/

open MeasureTheory Set
open RieszPoincare.Providers.Chamber RieszPoincare.Providers.BulkCube
open RieszPoincare.Providers.SmoothCase.Micro

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

variable {n d : ℕ}

/-- The unit box `[0,1]^{n×d}` in Euclidean block coordinates. -/
abbrev box01 (n d : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
  boxConfig (n := n) 0 (fun _ => 1)

lemma mem_box01_toLp (x : Fin n × Fin d → ℝ) :
    (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n × Fin d)) ∈ box01 n d ↔ x ∈ cubeSet n d := by
  simp only [box01, boxConfig, cubeSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    true_implies, Pi.zero_apply, zero_add]

lemma toLp_preimage_box01 :
    (WithLp.toLp 2 : (Fin n × Fin d → ℝ) → EuclideanSpace ℝ (Fin n × Fin d)) ⁻¹' box01 n d =
      cubeSet n d := by
  ext x
  exact mem_box01_toLp x

lemma setIntegral_box01 (Φ : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) :
    ∫ y in box01 n d, Φ y = ∫ x in cubeSet n d, Φ (WithLp.toLp 2 x) := by
  rw [← toLp_preimage_box01]
  exact ((PiLp.volume_preserving_toLp (Fin n × Fin d)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n × Fin d → ℝ)).measurableEmbedding Φ _).symm

lemma particle_toLp_sub (x : Fin n × Fin d → ℝ) (i j : Fin n) :
    particle (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n × Fin d)) i -
      particle (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n × Fin d)) j = pdiff x i j := by
  ext a
  simp [particle, pdiff]

lemma wt_eq_rieszInteraction (hn : 1 ≤ n) {A c s : ℝ} (hc : c ≠ 0) (x : Fin n × Fin d → ℝ) :
    wt (A * n / c) (fun z => c * ‖z‖ ^ (-s)) x =
      Real.exp (-rieszInteraction A s (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n × Fin d))) := by
  unfold wt diluteH rieszInteraction
  congr 2
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp_rw [particle_toLp_sub]
  have e : ∀ i j : Fin n, (if i < j then c * ‖pdiff x i j‖ ^ (-s) else 0) =
      c * (if i < j then ‖pdiff x i j‖ ^ (-s) else 0) := by
    intro i j; split_ifs <;> ring
  simp_rw [e, ← Finset.mul_sum]
  field_simp

lemma gradSq_comp_toLp {F : EuclideanSpace ℝ (Fin n × Fin d) → ℝ} (hF : Differentiable ℝ F)
    (x : Fin n × Fin d → ℝ) :
    gradSq (fun x => F (WithLp.toLp 2 x)) x = ‖gradient F (WithLp.toLp 2 x)‖ ^ 2 := by
  rw [CubePoincare.norm_gradient_sq]
  unfold gradSq
  have hT := (hF (WithLp.toLp 2 x)).hasFDerivAt.comp x
    (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : Fin n × Fin d => ℝ) x)
  rw [show (fun x => F (WithLp.toLp 2 x)) = F ∘ WithLp.toLp 2 from rfl, hT.fderiv]
  rfl

/-- **`lem:dilute` with a multiplier on the Euclidean unit box** (L1484–L1495): with the pure
Riesz kernel `c ‖·‖^{-s}` and `A n^{2s+4} ≤ c`, the weight `ρ = e^{-H_A} m` (`m` of
log-oscillation `≤ D₀` on the box) satisfies the Poincaré inequality for particle-symmetric
tests with coefficient `e^{D₀} C`, and has density `≤ e^{D₀} C` relative to the uniform law. -/
theorem dilute_euclid {d : ℕ} (hd : 0 < d) {s c : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 0 ≤ A → A * (n : ℝ) ^ (2 * s + 3 + 1) ≤ c →
      ∀ (m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (D₀ : ℝ), Measurable m → (∀ y, 0 < m y) →
      (∀ y ∈ box01 n d, ∀ y' ∈ box01 n d, m y ≤ Real.exp D₀ * m y') →
      (∀ F : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 F →
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ),
          F (WithLp.toLp 2 (permP σ x)) = F (WithLp.toLp 2 x)) →
        ∫ y in box01 n d, (F y - (∫ y' in box01 n d,
            F y' * (Real.exp (-rieszInteraction A s y') * m y')) /
            ∫ y' in box01 n d, Real.exp (-rieszInteraction A s y') * m y') ^ 2 *
            (Real.exp (-rieszInteraction A s y) * m y) ≤
          Real.exp D₀ * C * ∫ y in box01 n d,
            ‖gradient F y‖ ^ 2 * (Real.exp (-rieszInteraction A s y) * m y)) ∧
      ∀ y ∈ box01 n d, Real.exp (-rieszInteraction A s y) * m y ≤
        Real.exp D₀ * C * ∫ y' in box01 n d, Real.exp (-rieszInteraction A s y') * m y' := by
  obtain ⟨C, hC0, hC⟩ := dilute_mult hd (C₀ := 0) hs hsd hc
  refine ⟨C, hC0, fun n hn A hA hAn m D₀ hm hm0 hosc => ?_⟩
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun z => c * ‖z‖ ^ (-s) with hGdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set γ := A * n / c with hγdef
  have hγ : 0 ≤ γ := by positivity
  have hsmall : γ * (n : ℝ) ^ (2 * s + 3) ≤ 1 := by
    have e : γ * (n : ℝ) ^ (2 * s + 3) = A * (n : ℝ) ^ (2 * s + 3 + 1) / c := by
      rw [Real.rpow_add_one hn0.ne', hγdef]; ring
    rw [e, div_le_one hc]; exact hAn
  have hGm : Measurable G := measurable_const.mul (measurable_norm.pow_const _)
  have hGe : ∀ z, G (-z) = G z := fun z => by simp [hGdef]
  have hG0 : ∀ z, 0 ≤ G z := fun z => mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hGk : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ 0 := fun z _ => by simp [hGdef]
  have hwt : ∀ x : Fin n × Fin d → ℝ, wt γ G x =
      Real.exp (-rieszInteraction A s (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n × Fin d))) :=
    fun x => wt_eq_rieszInteraction hn hc.ne' x
  have hmT : Measurable fun x : Fin n × Fin d → ℝ => m (WithLp.toLp 2 x) :=
    hm.comp (MeasurableEquiv.toLp 2 (Fin n × Fin d → ℝ)).measurable
  have hosc' : ∀ x ∈ cubeSet n d, ∀ y ∈ cubeSet n d,
      m (WithLp.toLp 2 x) ≤ Real.exp D₀ * m (WithLp.toLp 2 y) := fun x hx y hy =>
    hosc _ ((mem_box01_toLp x).2 hx) _ ((mem_box01_toLp y).2 hy)
  obtain ⟨hP, hD⟩ := hC n hn G hGm hGe hG0 hGk γ hγ hsmall (fun x => m (WithLp.toLp 2 x)) D₀ hmT
    (fun x => hm0 _) hosc'
  simp only [hwt] at hP hD
  constructor
  · intro F hF hsym
    have hF' : ContDiff ℝ 1 (fun x : Fin n × Fin d → ℝ => F (WithLp.toLp 2 x)) :=
      hF.comp PiLp.contDiff_toLp
    have key := hP (fun x => F (WithLp.toLp 2 x)) hF' hsym
    simp only [gradSq_comp_toLp (hF.differentiable one_ne_zero)] at key
    simp only [setIntegral_box01]
    exact key
  · intro y hy
    have hx : WithLp.ofLp y ∈ cubeSet n d := by
      rw [← mem_box01_toLp]; simpa using hy
    have key := hD (WithLp.ofLp y) hx
    simp only [WithLp.toLp_ofLp] at key
    rw [setIntegral_box01]
    exact key

end RieszPoincare.Providers.SmoothCase.MicroDilute
