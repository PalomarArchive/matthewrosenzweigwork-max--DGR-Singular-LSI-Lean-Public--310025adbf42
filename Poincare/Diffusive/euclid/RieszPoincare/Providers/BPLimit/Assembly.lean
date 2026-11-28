import RieszPoincare.Providers.BPLimit.Interfaces

set_option autoImplicit false

/-!
# Assembly of `BPFixed.BPLimitDensityBoundStep` from the lanes LD-1…LD-5 (E-55)

* `bpShearMoment_of_parts : BPShearMomentHessStep → BPShearMomentModStep → BPShearMomentStep`;
* `bpSeqShear_of_step`: LD-1 gives `∃ t ∈ (s,d)` and `C` with `BPSeqShearBound` along any
  `BPTestSeq` (`t` with `s+1−α < t` when `s+1−α < d`; otherwise every `b_k` is in the Hessian
  alternative);
* `bpDensityFromEquation_of_parts : BPMarkedLogDensityStep → BPJensenBoundStep →
  BPDensityFromEquationStep`;
* `bpLimitDensity_of_lanes`: extract `β_{τσk} → β ∈ [0,B]` (Bolzano–Weierstrass; the cylinder law
  limit passes to the subsequence), then LD-2 (`β > 0`), LD-4, and per profile LD-3 and LD-5.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.BPLimit

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.WholeMain (testMeasure)
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

lemma physicalEnergy_nonneg' {N : ℕ} (P : Measure (ParticleConfig d N))
    (f : ParticleConfig d N → ℝ) : 0 ≤ PhysicalEnergy P f := by
  unfold PhysicalEnergy
  exact integral_nonneg fun _ => sq_nonneg _

/-- Monotonicity of `BPShearBound` in the constant. -/
lemma BPShearBound.mono {N : ℕ} {s bds β t C C' : ℝ} {b : OneParticle d → ℝ}
    {f : ParticleConfig d N → ℝ} (h : BPShearBound d N s bds β b f t C) (hCC : C ≤ C') :
    BPShearBound d N s bds β b f t C' := by
  have hI : 0 ≤ ∫ X, f X ^ 2 ∂(bpLaw d N s bds β b) +
      PhysicalEnergy (bpLaw d N s bds β b) f :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (physicalEnergy_nonneg' _ _)
  refine ⟨h.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC hI)),
    fun R hR => ⟨(h.2 R hR).1, (h.2 R hR).2.trans (mul_le_mul_of_nonneg_right hCC hI)⟩⟩

/-- LD-1 from its two alternatives. -/
theorem bpShearMoment_of_parts (hH : BPShearMomentHessStep) (hM : BPShearMomentModStep) :
    BPShearMomentStep := by
  intro d s bds hP B L C₁ κ α t hst htd
  obtain ⟨C₁', hC₁', hCH⟩ := hH d s bds hP B L C₁ κ α t hst htd
  by_cases hα : s + 1 - α < t
  · obtain ⟨C₂, hC₂, hCM⟩ := hM d s bds hP B L C₁ κ α t hst htd hα
    refine ⟨max C₁' C₂, le_max_of_le_left hC₁', ?_⟩
    intro N hN β hβ0 hβB b hb _ f hf hfc
    rcases hb.2.1.2.2.2 with hHb | hMb
    · exact (hCH N hN β hβ0 hβB b hb hHb f hf hfc).mono (le_max_left _ _)
    · exact (hCM N hN β hβ0 hβB b hb hMb f hf hfc).mono (le_max_right _ _)
  · refine ⟨C₁', hC₁', ?_⟩
    intro N hN β hβ0 hβB b hb hor f hf hfc
    rcases hor with hHb | hlt
    · exact hCH N hN β hβ0 hβB b hb hHb f hf hfc
    · exact absurd hlt hα

/-- The sequence shear bounds at a fixed admissible `t`. -/
lemma bpSeqShear_at (hS : BPShearMomentStep) {s bds : ℝ} (hP : BPParams d s bds)
    {B L C₁ κ α : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {bs : ℕ → OneParticle d → ℝ}
    {g : ∀ k, ParticleConfig d (N k) → ℝ} (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g)
    {t : ℝ} (hst : s < t) (htd : t < d) (hor : ∀ k, HessLowerAlt κ (bs k) ∨ s + 1 - α < t) :
    ∃ C : ℝ, BPSeqShearBound d s bds N βs bs g t C := by
  obtain ⟨-, hN2, hβ, hbc, hg, -, hg1, hE⟩ := hseq
  obtain ⟨C, hC0, hC⟩ := hS d s bds hP B L C₁ κ α t hst htd
  obtain ⟨E, hEb⟩ := hE.bddAbove_range
  refine ⟨C * (1 + E), fun k => ?_⟩
  have hk := hC (N k) (hN2 k) (βs k) (hβ k).1 (hβ k).2 (bs k) (hbc k) (hor k) (g k) (hg k).1
    (hg k).2
  have hEk : PhysicalEnergy (bpLaw d (N k) s bds (βs k) (bs k)) (g k) ≤ E :=
    hEb ⟨k, rfl⟩
  have hle : C * (∫ X, g k X ^ 2 ∂(bpLaw d (N k) s bds (βs k) (bs k)) +
      PhysicalEnergy (bpLaw d (N k) s bds (βs k) (bs k)) (g k)) ≤ C * (1 + E) := by
    rw [hg1 k]; exact mul_le_mul_of_nonneg_left (by linarith) hC0
  exact ⟨hk.1.trans (ENNReal.ofReal_le_ofReal hle),
    fun R hR => ⟨(hk.2 R hR).1, (hk.2 R hR).2.trans hle⟩⟩

/-- LD-1 gives the sequence shear bounds at some `t ∈ (s,d)`. -/
theorem bpSeqShear_of_step (hS : BPShearMomentStep) {s bds : ℝ} (hP : BPParams d s bds)
    {B L C₁ κ α : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {bs : ℕ → OneParticle d → ℝ}
    {g : ∀ k, ParticleConfig d (N k) → ℝ} (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g) :
    ∃ t C : ℝ, s < t ∧ t < d ∧ BPSeqShearBound d s bds N βs bs g t C := by
  have hsd : s < d := hP.2.2.1
  by_cases hα : s + 1 - α < d
  · set t := (max s (s + 1 - α) + d) / 2 with ht
    have h1 : s < t := by have := le_max_left s (s + 1 - α); rw [ht]; linarith [max_lt hsd hα]
    have h2 : t < d := by rw [ht]; linarith [max_lt hsd hα]
    have h3 : s + 1 - α < t := by
      have := le_max_right s (s + 1 - α); rw [ht]; linarith [max_lt hsd hα]
    obtain ⟨C, hC⟩ := bpSeqShear_at hS hP hseq h1 h2 fun _ => Or.inr h3
    exact ⟨t, C, h1, h2, hC⟩
  · set t := (s + d) / 2 with ht
    have h1 : s < t := by rw [ht]; linarith
    have h2 : t < d := by rw [ht]; linarith
    have hor : ∀ k, HessLowerAlt κ (bs k) ∨ s + 1 - α < t := by
      intro k
      rcases (hseq.2.2.2.1 k).2.1.2.2.2 with hHb | hMb
      · exact Or.inl hHb
      · exact absurd hMb.2.2.1 hα
    obtain ⟨C, hC⟩ := bpSeqShear_at hS hP hseq h1 h2 hor
    exact ⟨t, C, h1, h2, hC⟩

/-- LD-5 from LD-5a and LD-5b. -/
theorem bpDensityFromEquation_of_parts (h5a : BPMarkedLogDensityStep)
    (hJ : BPJensenBoundStep) : BPDensityFromEquationStep := by
  intro d s bds hP B L
  obtain ⟨C, hC0, hC⟩ := hJ d s bds hP B L
  refine ⟨C, hC0, fun β hβ0 hβB μ hμ hR F hFm hFL hEq => ?_⟩
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ ENNReal.one_lt_top⟩
  obtain ⟨hac, c, Ψ, hΨ, hΨ0, hae⟩ := h5a d s bds β L hP hβ0 μ inferInstance
    (fun h => (hR h).1) (fun h => ⟨(hR h).2.1, (hR h).2.2⟩) F hFm hFL hEq
  exact hC β hβ0 hβB μ hμ hac c Ψ hΨ hΨ0 hae

/-- The cylinder law limit passes to subsequences. -/
lemma cylLawLimit_comp {N : ℕ → ℕ} {ν : ∀ k, Measure (ParticleConfig d (N k))}
    {Θ : Measure (Measure (OneParticle d))} (h : CylLawLimit ν Θ) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : CylLawLimit (N := fun k => N (σ k)) (fun k => ν (σ k)) Θ :=
  fun n φ hφ Φ => (h n φ hφ Φ).comp hσ.tendsto_atTop

/-- **Assembly**: the lanes LD-1…LD-5 give `BPFixed.BPLimitDensityBoundStep`. -/
theorem bpLimitDensity_of_lanes (hS : BPShearMomentStep) (hE : BPProfileEnergyStep)
    (hQ : BPLimitEquationStep) (hM : BPMarkRepresentStep) (hD : BPDensityFromEquationStep) :
    BPLimitDensityBoundStep := by
  intro d s bds hP B L C₁ κ α
  obtain ⟨C, hC0, hC⟩ := hD d s bds hP B L
  refine ⟨C, hC0, ?_⟩
  intro N βs bs g hseq τ hτ Θ hΘ hmass hcyl
  obtain ⟨t, Cs, hst, htd, hSB⟩ := bpSeqShear_of_step hS hP hseq
  have hβmem : ∀ k, βs (τ k) ∈ Set.Icc (0 : ℝ) B :=
    fun k => ⟨(hseq.2.2.1 (τ k)).1, (hseq.2.2.1 (τ k)).2⟩
  obtain ⟨β, hβI, σ, hσ, hβlim⟩ := isCompact_Icc.tendsto_subseq hβmem
  have hτ' : StrictMono (fun k => τ (σ k)) := hτ.comp hσ
  have hcyl' : CylLawLimit (fun k => bpNu d s bds N βs bs g (τ (σ k))) Θ :=
    cylLawLimit_comp hcyl hσ
  have hβlim' : Tendsto (fun k => βs (τ (σ k))) atTop (𝓝 β) := hβlim
  have hreg : 0 < β → ∀ᵐ μ ∂Θ, BPLimitReg d s μ := fun hβ =>
    hE d s bds hP B L C₁ κ α N βs bs g hseq t Cs hst htd hSB _ hτ' β hβlim' hβ Θ hΘ hmass hcyl'
  have hineq := hQ d s bds hP B L C₁ κ α N βs bs g hseq t Cs hst htd hSB _ hτ' β hβlim' Θ hΘ
    hmass hcyl' hreg
  have hL : 0 ≤ L := (hseq.2.2.2.1 0).2.1.1
  have hreg' : ∀ᵐ μ ∂Θ, 0 < β → BPLimitReg d s μ := by
    by_cases hβ : 0 < β
    · filter_upwards [hreg hβ] with μ h _ using h
    · exact Eventually.of_forall fun μ h => absurd h hβ
  filter_upwards [hmass, hineq, hreg'] with μ hμ hI hR
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ ENNReal.one_lt_top⟩
  obtain ⟨F, hFm, hFL, hFeq⟩ :=
    hM d s bds β L hP hβI.1 hL μ inferInstance (fun hβ => (hR hβ).2.1) hI
  exact hC β hβI.1 hβI.2 μ hμ hR F hFm hFL hFeq

end RieszPoincare.Providers.BPLimit
