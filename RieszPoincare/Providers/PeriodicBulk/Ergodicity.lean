module

/-
`prop:periodic-bulk#replacement-ergodicity` (App. A, L4594–L4632), abstract `(Ω, σ)` form.

`P* = ρ σ^{⊗N}` (unnormalized density `ρ ≥ 0`), rates `b ≥ 0` with detailed balance
`ρ(X^{i→z}) b(X^{i→z}, x_i) = ρ(X) b(X, z)`. If from every configuration with `ρ > 0` the
proposals with zero rate `ρ b` have `σ`-mass at most `ε`, `2ε < 1`, and `J(f) = 0` in the form
`ρ(X) b(X,z) |f(X^{i→z}) - f(X)|² = 0` for `σ^{⊗N} ⊗ σ`-a.e. `(X, z)` and every `i`, then
`f` is `P*`-a.e. constant.

Proof-route note: the source phrases the a.e. invariance through the stationary Markov
completion; we use directly that `(X, Z) ↦ (X^{(k)}, z_{k+1})` pushes `σ^{⊗N} ⊗ σ^{⊗N}`
forward to `σ^{⊗N} ⊗ σ`, which is the same Fubini step.
-/
public import RieszPoincare.Providers.PeriodicBulk.CommonProposals

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The sweep-step map `(X, Z) ↦ (X^{(k)}, z_k)`. -/
def sweepStep (k : Fin N) (p : (Fin N → Ω) × (Fin N → Ω)) : (Fin N → Ω) × Ω :=
  (sweepCfg p.1 p.2 k, p.2 k)

lemma measurable_sweepStep (k : Fin N) : Measurable (sweepStep (Ω := Ω) k) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) ((measurable_pi_apply k).comp
    measurable_snd)
  simp only [sweepCfg]
  split_ifs
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

/-- `(X, Z) ↦ (X^{(k)}, z_k)` maps `σ^{⊗N} ⊗ σ^{⊗N}` to `σ^{⊗N} ⊗ σ`. -/
theorem measurePreserving_sweepStep (σ : Measure Ω) [IsProbabilityMeasure σ] (k : Fin N) :
    MeasurePreserving (sweepStep k)
      ((Measure.pi fun _ : Fin N => σ).prod (Measure.pi fun _ : Fin N => σ))
      ((Measure.pi fun _ : Fin N => σ).prod σ) := by
  refine ⟨measurable_sweepStep k, ?_⟩
  symm
  refine Measure.prod_eq_generateFrom generateFrom_pi MeasurableSpace.generateFrom_measurableSet
    isPiSystem_pi MeasurableSpace.isPiSystem_measurableSet
    (Measure.FiniteSpanningSetsIn.pi fun _ => σ.toFiniteSpanningSetsIn)
    σ.toFiniteSpanningSetsIn ?_
  rintro _ ⟨s, hs, rfl⟩ t ht
  have hs' : ∀ j, MeasurableSet (s j) := fun j => hs j (Set.mem_univ j)
  have hmeas : MeasurableSet (Set.univ.pi s ×ˢ t) := (MeasurableSet.univ_pi hs').prod ht
  set sX : Fin N → Set Ω := fun j => if (j : ℕ) < k then univ else s j
  set sZ : Fin N → Set Ω := fun j => if (j : ℕ) < k then s j else if j = k then t else univ
  have hpre : sweepStep k ⁻¹' (Set.univ.pi s ×ˢ t) = Set.univ.pi sX ×ˢ Set.univ.pi sZ := by
    ext ⟨X, Z⟩
    simp only [sweepStep, sweepCfg, Set.mem_preimage, mem_prod, mem_univ_pi, sX, sZ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := h1 j; split_ifs at this ⊢ <;> simp_all
      · have := h1 j
        split_ifs at this ⊢ with h h'
        · exact this
        · subst h'; exact h2
        · trivial
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, ?_⟩
      · have a1 := h1 j; have a2 := h2 j
        split_ifs at a1 a2 ⊢ <;> assumption
      · have := h2 k; simpa using this
  rw [Measure.map_apply (measurable_sweepStep k) hmeas, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  have hfac : ∀ j : Fin N, σ (sX j) * σ (sZ j) = σ (s j) * (if j = k then σ t else 1) := by
    intro j
    simp only [sX, sZ]
    by_cases h : (j : ℕ) < k
    · have : j ≠ k := fun e => by subst e; omega
      simp [h, this]
    · by_cases h' : j = k
      · simp [h']
      · simp [h, h']
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k (fun _ => σ t)]
  simp

/-- **Ergodicity of the replacement form** (`prop:periodic-bulk#replacement-ergodicity`). -/
theorem replacement_ergodicity (σ : Measure Ω) [IsProbabilityMeasure σ]
    (ρ : (Fin N → Ω) → ℝ) (b : (Fin N → Ω) × Ω → ℝ) (hρm : Measurable ρ) (hbm : Measurable b)
    (hbal : ∀ i : Fin N, ∀ p : (Fin N → Ω) × Ω,
      ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p)
    (hρ0 : ∀ X, 0 ≤ ρ X)
    (ε : ℝ≥0∞) (hε : 2 * ε < 1)
    (hmass : ∀ W, 0 < ρ W → σ {z | ¬ 0 < ρ W * b (W, z)} ≤ ε)
    (f : (Fin N → Ω) → ℝ)
    (hJ : ∀ i : Fin N, ∀ᵐ p ∂((Measure.pi fun _ : Fin N => σ).prod σ),
      ρ p.1 * b p * (f (exch i p).1 - f p.1) ^ 2 = 0) :
    ∃ κ : ℝ, ∀ᵐ X ∂(Measure.pi fun _ : Fin N => σ), 0 < ρ X → f X = κ := by
  set π := Measure.pi fun _ : Fin N => σ
  -- acceptance: strictly positive rate `ρ b`
  let acc : Fin N → Set ((Fin N → Ω) × Ω) := fun _ => {p | 0 < ρ p.1 * b p}
  have hacc_meas : ∀ i, MeasurableSet (acc i) := fun _ =>
    measurableSet_lt measurable_const ((hρm.comp measurable_fst).mul hbm)
  have hacc_adm : ∀ i, ∀ W ∈ {W | 0 < ρ W}, ∀ z, (W, z) ∈ acc i →
      Function.update W i z ∈ {W | 0 < ρ W} := by
    intro i W _ z hz
    simp only [acc, mem_ofPred_eq] at hz ⊢
    have := hbal i (W, z)
    simp only [exch_fst] at this
    rw [← this] at hz
    by_contra hneg
    have h0 : ρ (Function.update W i z) = 0 := le_antisymm (not_lt.1 hneg) (hρ0 _)
    rw [h0, zero_mul] at hz
    exact lt_irrefl _ hz
  -- along a.e. sweep, accepted steps preserve `f`
  have hstep : ∀ k : Fin N, ∀ᵐ q ∂(π.prod π),
      ρ (sweepStep k q).1 * b (sweepStep k q) * (f (exch k (sweepStep k q)).1 -
        f (sweepStep k q).1) ^ 2 = 0 :=
    fun k => (measurePreserving_sweepStep σ k).quasiMeasurePreserving.ae (hJ k)
  have hall := ae_all_iff.2 hstep
  have hchain : ∀ᵐ q ∂(π.prod π), q.2 ∈ sweepAccepted acc q.1 → f q.2 = f q.1 := by
    filter_upwards [hall] with q hq hacc
    obtain ⟨X, Z⟩ := q
    simp only at hacc ⊢
    have hk : ∀ k ≤ N, f (sweepCfg X Z k) = f X := by
      intro k
      induction k with
      | zero => intro _; congr 1
      | succ k ih =>
        intro hkN
        have hkN' : k < N := hkN
        set kk : Fin N := ⟨k, hkN'⟩
        have h1 := hq kk
        have h2 : (sweepCfg X Z kk, Z kk) ∈ acc kk := hacc kk
        simp only [acc, mem_ofPred_eq] at h2
        simp only [sweepStep, exch_fst] at h1
        have e := sweepCfg_succ X Z kk
        simp only [kk] at e h1 h2
        rw [← e] at h1
        have : (f (sweepCfg X Z (k + 1)) - f (sweepCfg X Z k)) ^ 2 = 0 := by
          rcases mul_eq_zero.1 h1 with h | h
          · exact absurd h h2.ne'
          · exact h
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
        rw [← ih hkN'.le]; linarith
    have hN := hk N le_rfl
    have : sweepCfg X Z N = Z := by funext j; simp [sweepCfg, j.2]
    rw [this] at hN; exact hN
  have hG := Measure.ae_ae_of_ae_prod hchain
  -- pick a reference configuration
  by_cases hex : ∃ X₀, 0 < ρ X₀ ∧ ∀ᵐ Z ∂π, Z ∈ sweepAccepted acc X₀ → f Z = f X₀
  · obtain ⟨X₀, hX₀, hZ₀⟩ := hex
    refine ⟨f X₀, ?_⟩
    filter_upwards [hG] with X hX hρX
    have hpos := common_replacement_proposals_pos σ {W | 0 < ρ W} acc hacc_meas hacc_adm ε hε
      (fun _ W hW => by simpa [acc] using hmass W hW) X X₀ hρX hX₀
    obtain ⟨Z, hZ, hZp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (hX.and hZ₀))
    rw [← hZp.1 hZ.1, hZp.2 hZ.2]
  · refine ⟨0, ?_⟩
    filter_upwards [hG] with X hX hρX
    exact absurd ⟨X, hρX, hX⟩ hex

end RieszPoincare.Providers.PeriodicBulk
