module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.Interfaces
public import RieszPoincare.Providers.SmoothCase.MicroLevel.FibreReal
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.SlotCell

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#unconditioning`: integration of the fibre inequality over the data (L1515–L1521)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

* set lemmas for the mobile set and the permitted data under `blockMerge` (the data `S`,
  `X_{S^c}` are frozen, the mobile positions `Y_S` range over `J_w^S`);
* `perWidth_bound`: at a fixed width, if the unnormalised fibre inequality
  `∫_{E ∩ A} f² W ≤ ∫_E (K Gr_S + p f²) W` holds at all permitted data with `S ≠ ∅`, then
  `∫ 1_{perm} 1_A f² dP ≤ ∫ 1_{perm} (K Gr_{S(X)} + p f²) dP` (disintegration over the mobile set,
  `PeriodicBulk.Assembly3.lintegral_canonicalLaw_blockSel`).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

/-- The block squared gradient `∑_{k ∈ S} |∇_k f|²`. -/
noncomputable def grS (f : Configuration d N → ℝ) (S : Finset (Fin N)) (Z : Configuration d N) :
    ℝ :=
  ∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f Z (k, a)) ^ 2

lemma grS_nonneg (f : Configuration d N → ℝ) (S : Finset (Fin N)) (Z : Configuration d N) :
    0 ≤ grS f S Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma measurable_grS {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) (S : Finset (Fin N)) :
    Measurable (grS f S) :=
  Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun a _ =>
    (measurable_coordinateGradient_apply hf (k, a)).pow_const 2

lemma mem_mobileSet {c : UnitAddTorus (Fin d)} {ρ : ℝ} {X : Configuration d N} {k : Fin N} :
    k ∈ mobileSet c ρ X ↔ ‖X k - c‖ ≤ ρ := by
  unfold mobileSet
  simp

lemma mobileSet_blockMerge_eq_iff {S : Finset (Fin N)} {c : UnitAddTorus (Fin d)} {ρ : ℝ}
    {X : Configuration d N} (hext : ∀ k ∉ S, ρ < ‖X k - c‖) (Y : Configuration d N) :
    mobileSet c ρ (blockMerge S X Y) = S ↔ Y ∈ mobileEvent S c ρ := by
  constructor
  · intro h k hk
    have : k ∈ mobileSet c ρ (blockMerge S X Y) := by rw [h]; exact hk
    rwa [mem_mobileSet, blockMerge_of_mem _ _ hk] at this
  · intro hY
    ext k
    rw [mem_mobileSet]
    by_cases hk : k ∈ S
    · rw [blockMerge_of_mem _ _ hk]
      exact ⟨fun _ => hk, fun _ => hY k hk⟩
    · rw [blockMerge_of_not_mem _ _ hk]
      exact ⟨fun h => absurd h (not_le.2 (hext k hk)), fun h => absurd h hk⟩

lemma mobileSet_blockMerge_ne {S : Finset (Fin N)} {c : UnitAddTorus (Fin d)} {ρ : ℝ}
    {X : Configuration d N} (hext : ¬ ∀ k ∉ S, ρ < ‖X k - c‖) (Y : Configuration d N) :
    mobileSet c ρ (blockMerge S X Y) ≠ S := by
  push Not at hext
  obtain ⟨k, hk, hle⟩ := hext
  intro h
  have : k ∈ mobileSet c ρ (blockMerge S X Y) := by
    rw [mem_mobileSet, blockMerge_of_not_mem _ _ hk]; exact hle
  rw [h] at this
  exact hk this

lemma ext_of_mobileSet_eq {S : Finset (Fin N)} {c : UnitAddTorus (Fin d)} {ρ : ℝ}
    {X : Configuration d N} (h : mobileSet c ρ X = S) : ∀ k ∉ S, ρ < ‖X k - c‖ := by
  intro k hk
  by_contra h'
  push Not at h'
  exact hk (h ▸ mem_mobileSet.2 h')

lemma measurableSet_mobileSet_eq (c : UnitAddTorus (Fin d)) (ρ : ℝ) (S : Finset (Fin N)) :
    MeasurableSet {X : Configuration d N | mobileSet c ρ X = S} := by
  have e : {X : Configuration d N | mobileSet c ρ X = S} =
      ⋂ k : Fin N, {X | (‖X k - c‖ ≤ ρ ↔ k ∈ S)} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff, mem_mobileSet]
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have hm : MeasurableSet {X : Configuration d N | ‖X k - c‖ ≤ ρ} :=
    measurableSet_le ((continuous_norm.comp ((continuous_apply k).sub continuous_const)).measurable)
      measurable_const
  by_cases hk : k ∈ S
  · simpa [hk] using hm
  · have e' : {X : Configuration d N | (‖X k - c‖ ≤ ρ ↔ k ∈ S)} =
        {X | ‖X k - c‖ ≤ ρ}ᶜ := by
      ext X; simp [hk]
    rw [e']; exact hm.compl

lemma measurable_mobileSet (c : UnitAddTorus (Fin d)) (ρ : ℝ) :
    Measurable (mobileSet (N := N) c ρ) :=
  measurable_to_countable' fun S => measurableSet_mobileSet_eq c ρ S

/-- Permitted data depend only on the mobile set and the exterior: two configurations with the
same exterior (outside the ball of radius `ρ`) are simultaneously permitted. -/
lemma permitted_of_ext {K : ℝ} {M : ℕ} {u : ℝ} {j : ℕ} {c : UnitAddTorus (Fin d)}
    {ρ ρU δ nmax : ℝ} {Z Z' : Configuration d N}
    (hmob : mobileSet c ρ Z = mobileSet c ρ Z')
    (hout : ∀ k, ρ < ‖Z' k - c‖ ↔ ρ < ‖Z k - c‖)
    (hsame : ∀ k, ρ < ‖Z k - c‖ → Z' k = Z k)
    (h : permitted K M N u j c ρ ρU δ nmax Z) : permitted K M N u j c ρ ρU δ nmax Z' := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hmob ▸ h1, fun k hk hU => ?_, fun i hi κ => ?_⟩
  · have hk' := (hout k).1 hk
    rw [hsame k hk'] at hU ⊢
    exact h2 k hk' hU
  · have := h3 i hi κ
    convert this using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hk, hκ⟩
      have hk' := (hout k).1 hk
      exact ⟨hk', by rw [hsame k hk'] at hκ; exact hκ⟩
    · rintro ⟨hk, hκ⟩
      exact ⟨(hout k).2 hk, by rw [hsame k hk]; exact hκ⟩

lemma permitted_blockMerge {K : ℝ} {M : ℕ} {u : ℝ} {j : ℕ} {c : UnitAddTorus (Fin d)}
    {ρ ρU δ nmax : ℝ} {S : Finset (Fin N)} {X Y Y' : Configuration d N}
    (hext : ∀ k ∉ S, ρ < ‖X k - c‖) (hY : Y ∈ mobileEvent S c ρ)
    (hY' : Y' ∈ mobileEvent S c ρ)
    (h : permitted K M N u j c ρ ρU δ nmax (blockMerge S X Y)) :
    permitted K M N u j c ρ ρU δ nmax (blockMerge S X Y') := by
  have hout : ∀ (Y₀ : Configuration d N), Y₀ ∈ mobileEvent S c ρ →
      ∀ k, ρ < ‖blockMerge S X Y₀ k - c‖ ↔ k ∉ S := by
    intro Y₀ hY₀ k
    by_cases hk : k ∈ S
    · rw [blockMerge_of_mem _ _ hk]
      exact ⟨fun h' => absurd (hY₀ k hk) (not_le.2 h'), fun h' => absurd hk h'⟩
    · rw [blockMerge_of_not_mem _ _ hk]
      exact ⟨fun _ => hk, fun _ => hext k hk⟩
  refine permitted_of_ext ?_ (fun k => (hout Y' hY' k).trans (hout Y hY k).symm) ?_ h
  · rw [(mobileSet_blockMerge_eq_iff hext Y).2 hY, (mobileSet_blockMerge_eq_iff hext Y').2 hY']
  · intro k hk
    have hk' := (hout Y hY k).1 hk
    rw [blockMerge_of_not_mem _ _ hk', blockMerge_of_not_mem _ _ hk']

/-- A labelled point of the tile `x` is mobile once `2^{-i} ≤ ρ`. -/
lemma exists_mobile_of_tileViol {K : ℝ} {M : ℕ} {u : ℝ} {j i : ℕ} {x : Fin d → Fin (2 ^ i)}
    {Z : Configuration d N} {ρ : ℝ} (hρ : ((2 : ℝ) ^ i)⁻¹ ≤ ρ)
    (h : tileViol K M N u j i x Z) :
    (mobileSet (cen i fun a => (x a : ℕ)) ρ Z).Nonempty := by
  classical
  obtain ⟨κ, hκ⟩ := h
  have hpos : 0 < (univ.filter fun k => torusIdx d j (Z k) = κ ∧
      cellN i (Z k) = fun a => (x a : ℕ)).card := by
    convert lt_of_le_of_lt (Nat.zero_le _) hκ using 2
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  refine ⟨k, mem_mobileSet.2 ?_⟩
  exact (norm_sub_cen_lt (fun a => (x a).2) hk.2).le.trans hρ

lemma measurable_card_filter {α : Type*} [MeasurableSpace α] (P : Fin N → α → Prop)
    [∀ k, DecidablePred (P k)] (hP : ∀ k, MeasurableSet {z | P k z}) :
    Measurable fun z => (univ.filter fun k => P k z).card := by
  have e : (fun z => (univ.filter fun k => P k z).card) =
      fun z => ∑ k : Fin N, if P k z then 1 else 0 := by
    funext z
    rw [Finset.card_filter]
  rw [e]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite (hP k) measurable_const measurable_const

lemma measurableSet_tileViol (K : ℝ) (M N : ℕ) (u : ℝ) (j i : ℕ) (x : Fin d → Fin (2 ^ i)) :
    MeasurableSet {Z : Configuration d N | tileViol K M N u j i x Z} := by
  classical
  have e : {Z : Configuration d N | tileViol K M N u j i x Z} = ⋃ κ : Fin d → ℤ,
      {Z | torusCap K M N u j < (univ.filter fun k =>
        torusIdx d j (Z k) = κ ∧ cellN i (Z k) = fun a => (x a : ℕ)).card} := by
    ext Z
    simp only [tileViol, Set.mem_setOf_eq, Set.mem_iUnion]
  rw [e]
  refine MeasurableSet.iUnion fun κ => ?_
  refine measurableSet_lt measurable_const (measurable_card_filter _ fun k => ?_)
  exact ((measurable_torusIdx d j).comp (measurable_pi_apply k) (measurableSet_singleton κ)).inter
    ((measurable_cellN i).comp (measurable_pi_apply k) (measurableSet_singleton _))

end RieszPoincare.Providers.SmoothCase.MicroLevel
