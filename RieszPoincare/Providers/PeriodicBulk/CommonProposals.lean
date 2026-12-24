module

/-
`eq:common-replacement-proposals` (App. A, L4601–L4617), abstract `(Ω, σ)` form.

For an admissible start `X` and proposals `Z = (z_1, …, z_N)` let
`X^{(k)} = (z_1, …, z_k, x_{k+1}, …, x_N)` (`sweepCfg X Z k`), and let `A_X` be the set of `Z`
for which every proposal `z_i` is accepted from `X^{(i-1)}` (`sweepAccepted`). If from every
admissible configuration the non-accepted proposals of each label have `σ`-mass at most `ε`
(forbidden mass `≤ C/K` plus the `σ`-null zero-rate set), and acceptance preserves
admissibility, then for admissible `X, Y`:
`σ^{⊗N}(A_X ∩ A_Y) ≥ (1 - 2ε)^N`, which is `> 0` when `2ε < 1`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Exchange

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Partial sweep `X^{(k)}`: the first `k` labels replaced by the proposals. -/
def sweepCfg (X Z : Fin N → Ω) (k : ℕ) : Fin N → Ω := fun j => if (j : ℕ) < k then Z j else X j

/-- `A_X`: every proposal `z_i` is accepted from `X^{(i-1)}`. -/
def sweepAccepted (acc : Fin N → Set ((Fin N → Ω) × Ω)) (X : Fin N → Ω) : Set (Fin N → Ω) :=
  {Z | ∀ i : Fin N, (sweepCfg X Z i, Z i) ∈ acc i}

omit [MeasurableSpace Ω] in
lemma sweepCfg_succ (X Z : Fin N → Ω) (i : Fin N) :
    sweepCfg X Z (i + 1) = Function.update (sweepCfg X Z i) i (Z i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [sweepCfg]
  · rw [Function.update_of_ne hj]
    have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp only [sweepCfg]
    by_cases h : (j : ℕ) < i
    · simp [h, show (j : ℕ) < i + 1 by omega]
    · simp [h, show ¬ (j : ℕ) < i + 1 by omega]

omit [MeasurableSpace Ω] in
lemma sweepCfg_update_ge (X Z : Fin N → Ω) (k : ℕ) (i : Fin N) (hi : k ≤ i) (z : Ω) :
    sweepCfg X (Function.update Z i z) k = sweepCfg X Z k := by
  funext j
  simp only [sweepCfg]
  split_ifs with h
  · rw [Function.update_of_ne]; intro hji; subst hji; omega
  · rfl

lemma measurable_sweepCfg (X : Fin N → Ω) (k : ℕ) :
    Measurable fun Z : Fin N → Ω => sweepCfg X Z k := by
  refine measurable_pi_iff.2 fun j => ?_
  simp only [sweepCfg]
  split_ifs
  · exact measurable_pi_apply j
  · exact measurable_const

/-- **Slice bound**: if `S` does not depend on coordinate `i` and, from each `Z ∈ S`, the
replacements `z` of coordinate `i` landing in `T` have `σ`-mass at least `1 - δ`, then
`σ^{⊗N}(S ∩ T) ≥ (1 - δ) σ^{⊗N}(S)`. -/
theorem slice_bound (σ : Measure Ω) [IsProbabilityMeasure σ] (i : Fin N)
    (S T : Set (Fin N → Ω)) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSi : ∀ Z z, Function.update Z i z ∈ S ↔ Z ∈ S) (δ : ℝ≥0∞)
    (hslice : ∀ Z ∈ S, 1 - δ ≤ σ {z | Function.update Z i z ∈ T}) :
    (1 - δ) * Measure.pi (fun _ => σ) S ≤ Measure.pi (fun _ => σ) (S ∩ T) := by
  set π := Measure.pi fun _ : Fin N => σ
  have hΦ : MeasurePreserving (fun p : (Fin N → Ω) × Ω => (exch i p).1) (π.prod σ) π :=
    (measurePreserving_fst (μ := π) (ν := σ)).comp (measurePreserving_exch σ i)
  have hST : MeasurableSet (S ∩ T) := hS.inter hT
  rw [← hΦ.measure_preimage hST.nullMeasurableSet, Measure.prod_apply (hΦ.measurable hST)]
  calc (1 - δ) * π S = ∫⁻ Z, S.indicator (fun _ => 1 - δ) Z ∂π := by
        rw [lintegral_indicator_const hS, mul_comm]
    _ ≤ ∫⁻ Z, σ (Prod.mk Z ⁻¹' ((fun p : (Fin N → Ω) × Ω => (exch i p).1) ⁻¹' (S ∩ T))) ∂π := by
        refine lintegral_mono fun Z => ?_
        by_cases hZ : Z ∈ S
        · rw [indicator_of_mem hZ]
          refine (hslice Z hZ).trans (measure_mono fun z hz => ?_)
          simp only [mem_preimage, exch_fst, mem_inter_iff, mem_ofPred_eq] at hz ⊢
          exact ⟨(hSi Z z).2 hZ, hz⟩
        · rw [indicator_of_notMem hZ]; exact bot_le

/-- **Common accepted replacement sweeps** (`eq:common-replacement-proposals`). -/
theorem common_replacement_proposals (σ : Measure Ω) [IsProbabilityMeasure σ]
    (Adm : Set (Fin N → Ω)) (acc : Fin N → Set ((Fin N → Ω) × Ω))
    (hacc_meas : ∀ i, MeasurableSet (acc i))
    (hacc_adm : ∀ i, ∀ W ∈ Adm, ∀ z, (W, z) ∈ acc i → Function.update W i z ∈ Adm)
    (ε : ℝ≥0∞) (hmass : ∀ i, ∀ W ∈ Adm, σ {z | (W, z) ∉ acc i} ≤ ε)
    (X Y : Fin N → Ω) (hX : X ∈ Adm) (hY : Y ∈ Adm) :
    (1 - 2 * ε) ^ N ≤ Measure.pi (fun _ => σ) (sweepAccepted acc X ∩ sweepAccepted acc Y) := by
  set π := Measure.pi fun _ : Fin N => σ
  -- `S k`: the first `k` proposals are accepted along both sweeps
  let S : ℕ → Set (Fin N → Ω) := fun k =>
    {Z | ∀ i : Fin N, (i : ℕ) < k → (sweepCfg X Z i, Z i) ∈ acc i ∧ (sweepCfg Y Z i, Z i) ∈ acc i}
  have hmeasS : ∀ k, MeasurableSet (S k) := by
    intro k
    have : S k = ⋂ i : Fin N, {Z | (i : ℕ) < k →
        (sweepCfg X Z i, Z i) ∈ acc i ∧ (sweepCfg Y Z i, Z i) ∈ acc i} := by
      ext Z; simp [S]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hik : (i : ℕ) < k
    · simp only [hik, true_implies]
      exact (((measurable_sweepCfg X i).prodMk (measurable_pi_apply i)) (hacc_meas i)).inter
        (((measurable_sweepCfg Y i).prodMk (measurable_pi_apply i)) (hacc_meas i))
    · simp only [hik, false_implies, ofPred_true, MeasurableSet.univ]
  -- admissibility along accepted prefixes
  have hadm : ∀ (W : Fin N → Ω), W ∈ Adm → ∀ k ≤ N, ∀ Z,
      (∀ i : Fin N, (i : ℕ) < k → (sweepCfg W Z i, Z i) ∈ acc i) → sweepCfg W Z k ∈ Adm := by
    intro W hW k
    induction k with
    | zero =>
      intro _ Z _
      have : sweepCfg W Z 0 = W := by funext j; simp [sweepCfg]
      rw [this]; exact hW
    | succ k ih =>
      intro hk Z hZ
      have hk' : k < N := hk
      have h1 := ih hk'.le Z fun i hi => hZ i (by omega)
      have := hacc_adm ⟨k, hk'⟩ _ h1 (Z ⟨k, hk'⟩) (hZ ⟨k, hk'⟩ (by simp))
      have e := sweepCfg_succ W Z ⟨k, hk'⟩
      simp only at e
      rwa [e]
  have hstep : ∀ k, (hk : k < N) → (1 - 2 * ε) * π (S k) ≤ π (S (k + 1)) := by
    intro k hk
    set i : Fin N := ⟨k, hk⟩
    let T : Set (Fin N → Ω) := {Z | (sweepCfg X Z k, Z i) ∈ acc i ∧ (sweepCfg Y Z k, Z i) ∈ acc i}
    have hT : MeasurableSet T :=
      (((measurable_sweepCfg X k).prodMk (measurable_pi_apply i)) (hacc_meas i)).inter
        (((measurable_sweepCfg Y k).prodMk (measurable_pi_apply i)) (hacc_meas i))
    have hSk1 : S (k + 1) = S k ∩ T := by
      ext Z
      simp only [S, T, mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun j hj => h j (by omega), h i (by simp [i])⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjk : (j : ℕ) < k
        · exact h1 j hjk
        · have : j = i := Fin.ext (by simp [i]; omega)
          subst this; exact h2
    have hSi : ∀ Z z, Function.update Z i z ∈ S k ↔ Z ∈ S k := by
      intro Z z
      simp only [S, mem_ofPred_eq]
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      have hji : j ≠ i := fun h => by subst h; simp [i] at hj
      rw [Function.update_of_ne hji, sweepCfg_update_ge X Z j i (by simp [i]; omega),
        sweepCfg_update_ge Y Z j i (by simp [i]; omega)]
    rw [hSk1]
    refine slice_bound σ i (S k) T (hmeasS k) hT hSi (2 * ε) fun Z hZ => ?_
    have hXa := hadm X hX k hk.le Z fun j hj => (hZ j hj).1
    have hYa := hadm Y hY k hk.le Z fun j hj => (hZ j hj).2
    have hset : {z | Function.update Z i z ∈ T} =
        ({z | (sweepCfg X Z k, z) ∉ acc i} ∪ {z | (sweepCfg Y Z k, z) ∉ acc i})ᶜ := by
      ext z
      simp only [T, mem_ofPred_eq, Function.update_self, mem_compl_iff, mem_union, not_or,
        not_not]
      rw [sweepCfg_update_ge X Z k i (le_refl _), sweepCfg_update_ge Y Z k i (le_refl _)]
    rw [hset]
    have hmU : MeasurableSet ({z | (sweepCfg X Z k, z) ∉ acc i} ∪
        {z | (sweepCfg Y Z k, z) ∉ acc i}) :=
      ((measurable_prodMk_left (hacc_meas i)).compl).union
        ((measurable_prodMk_left (hacc_meas i)).compl)
    rw [prob_compl_eq_one_sub hmU]
    gcongr
    calc σ ({z | (sweepCfg X Z k, z) ∉ acc i} ∪ {z | (sweepCfg Y Z k, z) ∉ acc i})
        ≤ σ {z | (sweepCfg X Z k, z) ∉ acc i} + σ {z | (sweepCfg Y Z k, z) ∉ acc i} :=
          measure_union_le _ _
      _ ≤ ε + ε := add_le_add (hmass i _ hXa) (hmass i _ hYa)
      _ = 2 * ε := (two_mul ε).symm
  have hind : ∀ k ≤ N, (1 - 2 * ε) ^ k ≤ π (S k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : S 0 = univ := by ext Z; simp [S]
      simp [this]
    | succ k ih =>
      intro hk
      calc (1 - 2 * ε) ^ (k + 1) = (1 - 2 * ε) * (1 - 2 * ε) ^ k := pow_succ' _ _
        _ ≤ (1 - 2 * ε) * π (S k) := by gcongr; exact ih (by omega)
        _ ≤ π (S (k + 1)) := hstep k (by omega)
  have hfin : S N = sweepAccepted acc X ∩ sweepAccepted acc Y := by
    ext Z
    simp only [S, sweepAccepted, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h; exact ⟨fun i => (h i i.2).1, fun i => (h i i.2).2⟩
    · rintro ⟨h1, h2⟩ i _; exact ⟨h1 i, h2 i⟩
  rw [← hfin]
  exact hind N le_rfl

/-- Positivity of the common accepted set when `2ε < 1`. -/
theorem common_replacement_proposals_pos (σ : Measure Ω) [IsProbabilityMeasure σ]
    (Adm : Set (Fin N → Ω)) (acc : Fin N → Set ((Fin N → Ω) × Ω))
    (hacc_meas : ∀ i, MeasurableSet (acc i))
    (hacc_adm : ∀ i, ∀ W ∈ Adm, ∀ z, (W, z) ∈ acc i → Function.update W i z ∈ Adm)
    (ε : ℝ≥0∞) (hε : 2 * ε < 1) (hmass : ∀ i, ∀ W ∈ Adm, σ {z | (W, z) ∉ acc i} ≤ ε)
    (X Y : Fin N → Ω) (hX : X ∈ Adm) (hY : Y ∈ Adm) :
    0 < Measure.pi (fun _ => σ) (sweepAccepted acc X ∩ sweepAccepted acc Y) := by
  refine lt_of_lt_of_le ?_ (common_replacement_proposals σ Adm acc hacc_meas hacc_adm ε hmass
    X Y hX hY)
  exact ENNReal.pow_pos (tsub_pos_of_lt hε) N

end RieszPoincare.Providers.PeriodicBulk
