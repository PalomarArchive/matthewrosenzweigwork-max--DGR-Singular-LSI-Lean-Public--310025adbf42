module

/-
Block selection and exterior field for `prop:periodic-bulk#local-block-gradient`
(App. A, L4823–L4833).

> By `eq:periodic-bulk-field`, there is a first `j ≤ m_*` such that `3Q_j ∖ Q_j` contains no site
> of `Y`. ... Write `Q = Q_j`, and let `S` contain tag `i` and all other labels in `Q`, so
> `|S| ≤ m_*+1`. All labels of `S^c` lie outside `3Q`. Their interaction field is bounded uniformly
> on `Q`. Indeed their distances from `Q` are at least `l`, so
> `|z-y|^{-s} ≤ D₁^s (|z-y| ∨ h_N)^{-s}` for `z ∈ Q`, and their configuration is admissible.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `compEnum S`: the increasing enumeration of `S^c`;
* `extEvent J K M u S c ρ`: the exterior event "all labels of `S^c` lie outside the sup-ball of
  radius `3ρ` about `c`, and `X_{S^c}` is admissible"; measurable (`measurableSet_extEvent`) and a
  function of `X_{S^c}` only (`blockMerge_mem_extEvent`, `update_mem_extEvent`);
* `select` (route deviation for item (iii)): for an admissible exterior `X_{-i}` with an empty
  annulus at some `j ≤ m_*`, the label set `S = {i} ∪ {k : ‖x_k - c‖ < 3^j r}` satisfies
  `|S| ≤ m_* + 1`, `X ∈ extEvent S c (3^j r)` and `‖x_k - c‖ < 3^j r` for `k ∈ S`. The selection is
  used pointwise against a sum over all `(j, S)`, so no measurable selector is needed;
* `cross_le_of_ext` (items (v), `hΓ`/`hF`): on `X ∈ extEvent S c ρ`, for every `y` in the lifted
  box of `cubeAt c ρ`, `|β N⁻¹ crossSum| ≤ B |S| C_g (1 + T^s C_{K,M})` when `l₀ ≤ 2ρ`,
  `h_N ≤ T l₀`, `T ≥ 1`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.CubeStep
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.BlockPieces

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly3
  RieszPoincare.Providers.BulkCube

variable {d N : ℕ}

/-- The increasing enumeration of `S^c`. -/
noncomputable def compEnum (S : Finset (Fin N)) (l : Fin Sᶜ.card) : Fin N :=
  ((blockEquiv Sᶜ).symm l : Fin N)

lemma compEnum_injective (S : Finset (Fin N)) : Function.Injective (compEnum S) := by
  intro a b h
  exact (blockEquiv Sᶜ).symm.injective (Subtype.ext h)

lemma compEnum_not_mem (S : Finset (Fin N)) (l : Fin Sᶜ.card) : compEnum S l ∉ S :=
  Finset.mem_compl.1 ((blockEquiv Sᶜ).symm l).2

/-- The exterior event. -/
def extEvent (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) (S : Finset (Fin N)) (c : UnitAddTorus (Fin d))
    (ρ : ℝ) : Set (Configuration d N) :=
  {X | (∀ k ∉ S, 3 * ρ ≤ ‖X k - c‖) ∧ torusAdm d J K M N u Sᶜ.card (X ∘ compEnum S)}

lemma measurableSet_torusAdm_comp (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) {m : ℕ}
    (e : Fin m → Fin N) :
    MeasurableSet {X : Configuration d N | torusAdm d J K M N u m (X ∘ e)} := by
  classical
  have h : {X : Configuration d N | torusAdm d J K M N u m (X ∘ e)} =
      ⋂ j : ℕ, ⋂ (_ : j ≤ J), ⋂ κ : Fin d → ℤ,
        {X | cellCount (torusIdx d) j (X ∘ e) κ ≤ torusCap K M N u j} := by
    ext X
    simp [torusAdm, occAdm]
  rw [h]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun κ => ?_
  have hm : Measurable fun X : Configuration d N => cellCount (torusIdx d) j (X ∘ e) κ := by
    unfold cellCount
    refine Finset.measurable_sum _ fun l _ => Measurable.ite ?_ measurable_const measurable_const
    exact ((measurable_torusIdx d j).comp (measurable_pi_apply (e l))) (measurableSet_singleton κ)
  exact hm measurableSet_Iic

lemma measurableSet_extEvent (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) (S : Finset (Fin N))
    (c : UnitAddTorus (Fin d)) (ρ : ℝ) : MeasurableSet (extEvent J K M u S c ρ) := by
  have h : extEvent (d := d) J K M u S c ρ =
      (⋂ k, {X : Configuration d N | k ∉ S → 3 * ρ ≤ ‖X k - c‖}) ∩
        {X | torusAdm d J K M N u Sᶜ.card (X ∘ compEnum S)} := by
    ext X
    simp only [extEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun k => ?_)
    (measurableSet_torusAdm_comp J K M u _)
  have hc : Continuous fun X : Configuration d N => ‖X k - c‖ :=
    ((continuous_apply k).sub continuous_const).norm
  by_cases hk : k ∈ S
  · have : {X : Configuration d N | k ∉ S → 3 * ρ ≤ ‖X k - c‖} = Set.univ := by
      ext X; simp [hk]
    rw [this]; exact MeasurableSet.univ
  · have : {X : Configuration d N | k ∉ S → 3 * ρ ≤ ‖X k - c‖} = {X | 3 * ρ ≤ ‖X k - c‖} := by
      ext X; simp [hk]
    rw [this]
    exact measurableSet_le measurable_const hc.measurable

lemma blockMerge_mem_extEvent (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) (S : Finset (Fin N))
    (c : UnitAddTorus (Fin d)) (ρ : ℝ) (X Y : Configuration d N) :
    blockMerge S X Y ∈ extEvent J K M u S c ρ ↔ X ∈ extEvent J K M u S c ρ := by
  have h1 : ∀ k ∉ S, blockMerge S X Y k = X k := fun k hk => blockMerge_of_not_mem X Y hk
  have h2 : blockMerge S X Y ∘ compEnum S = X ∘ compEnum S :=
    funext fun l => h1 _ (compEnum_not_mem S l)
  simp only [extEvent, Set.mem_ofPred_eq, h2]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨fun k hk => (h1 k hk) ▸ h k hk, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨fun k hk => (h1 k hk).symm ▸ h k hk, h'⟩

lemma update_mem_extEvent (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) {S : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ S) (c : UnitAddTorus (Fin d)) (ρ : ℝ) (X : Configuration d N)
    (y : UnitAddTorus (Fin d)) :
    Function.update X i y ∈ extEvent J K M u S c ρ ↔ X ∈ extEvent J K M u S c ρ := by
  have e : Function.update X i y = blockMerge S X (Function.update X i y) := by
    funext k
    unfold blockMerge
    split_ifs with hk
    · rfl
    · rw [Function.update_of_ne (by rintro rfl; exact hk hi)]
  rw [e, blockMerge_mem_extEvent]

/-- **Selection of the block** (L4823–L4831). -/
theorem select {n : ℕ} {J : ℕ} {K : ℝ} {M : ℕ} {u : ℝ} (i : Fin (n + 1))
    (X : Configuration d (n + 1))
    (hadm : torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l)))
    (c : UnitAddTorus (Fin d)) {r : ℝ} (hr : 0 < r) (mS : ℕ)
    (hcount : (univ.filter fun l => ‖X (i.succAbove l) - c‖ < 3 ^ mS * r).card ≤ mS)
    (hann : ∃ j ≤ mS, ∀ l, ‖X (i.succAbove l) - c‖ < 3 ^ (j + 1) * r →
      ‖X (i.succAbove l) - c‖ < 3 ^ j * r)
    (hxi : ‖X i - c‖ < r) :
    ∃ j ≤ mS, ∃ S : Finset (Fin (n + 1)), i ∈ S ∧ S.card ≤ mS + 1 ∧
      X ∈ extEvent J K M u S c (3 ^ j * r) ∧ ∀ k ∈ S, ‖X k - c‖ < 3 ^ j * r := by
  classical
  obtain ⟨j, hj, hann⟩ := hann
  set ρ : ℝ := 3 ^ j * r with hρ
  have hρr : r ≤ ρ := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
  have hρm : ρ ≤ 3 ^ mS * r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hr.le
  set S : Finset (Fin (n + 1)) := univ.filter fun k => k = i ∨ ‖X k - c‖ < ρ with hS
  have hiS : i ∈ S := by simp [hS]
  refine ⟨j, hj, S, hiS, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- `|S| ≤ m_* + 1`
    have hcard : S.card = (if i = i ∨ ‖X i - c‖ < ρ then 1 else 0) +
        ∑ l : Fin n, if i.succAbove l = i ∨ ‖X (i.succAbove l) - c‖ < ρ then 1 else 0 := by
      rw [hS, card_filter, Fin.sum_univ_succAbove _ i]
    have h2 : (∑ l : Fin n, if i.succAbove l = i ∨ ‖X (i.succAbove l) - c‖ < ρ then 1 else 0) ≤
        (univ.filter fun l => ‖X (i.succAbove l) - c‖ < 3 ^ mS * r).card := by
      rw [card_filter]
      refine sum_le_sum fun l _ => ?_
      by_cases h : ‖X (i.succAbove l) - c‖ < ρ
      · simp [h, h.trans_le hρm]
      · simp [h, Fin.succAbove_ne]
    rw [hcard]
    simp only [true_or, if_true]
    omega
  · -- labels of `S^c` lie outside `3Q`
    intro k hk
    simp only [hS, mem_filter, mem_univ, true_and, not_or] at hk
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk.1
    by_contra hlt
    push Not at hlt
    have : ‖X (i.succAbove l) - c‖ < 3 ^ (j + 1) * r := by
      rw [pow_succ]; linarith
    exact hk.2 (hann l this)
  · -- admissibility of `X_{S^c}`
    have hne : ∀ l, compEnum S l ≠ i := fun l h => compEnum_not_mem S l (h ▸ hiS)
    choose e he using fun l => Fin.exists_succAbove_eq (hne l)
    have hinj : Function.Injective e := by
      intro a b hab
      apply compEnum_injective S
      rw [← he a, ← he b, hab]
    have := Assembly4.torusAdm_comp e hinj hadm
    have hcomp : (X ∘ compEnum S) = (fun l => X (i.succAbove l)) ∘ e :=
      funext fun l => by simp only [Function.comp, he]
    rw [hcomp]
    exact this
  · intro k hk
    simp only [hS, mem_filter, mem_univ, true_and] at hk
    rcases hk with rfl | hk
    · exact hxi.trans_le hρr
    · exact hk

/-- **Bounded exterior field** (L4830–L4833): discharge of `hΓ` of `block_poincare_torus`. -/
theorem cross_le_of_ext {s κ u K Cg B β : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K)
    (hCg : 0 ≤ Cg) (hgb : ∀ z : UnitAddTorus (Fin d), |RieszKernel d s κ 0 z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    {M : ℕ} (hN : 0 < N) {J : ℕ} (hJ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹)
    (hβ0 : 0 ≤ β) (hβB : β ≤ B) (S : Finset (Fin N)) (X : Configuration d N)
    (c : UnitAddTorus (Fin d)) {ρ l₀ T : ℝ} (hX : X ∈ extEvent J K M u S c ρ) (hl₀ : 0 < l₀)
    (hT : 1 ≤ T) (hhT : ((2 : ℝ) ^ J)⁻¹ ≤ T * l₀) (hρ : l₀ ≤ 2 * ρ)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d))
    (hy : y ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ)) :
    |β * (N : ℝ)⁻¹ * crossSum (RieszKernel d s κ 0) S X y| ≤
      B * S.card * (Cg * (1 + T ^ s * Assembly2.fieldConst d s u K M)) := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hh : (0 : ℝ) < ((2 : ℝ) ^ J)⁻¹ := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hTs : 0 ≤ T ^ s := Real.rpow_nonneg (by linarith) _
  refine abs_cross_le hCg hgb hN hβ0 hβB S X y fun a => ?_
  set z := TorusLift d (particle y a)
  have hz : ‖z - c‖ ≤ ρ :=
    norm_sub_le_of_mem_cubeAt hρ0 (torusLift_particle_mem_cubeAt c ρ hy a)
  have hsep : ∀ k ∉ S, l₀ ≤ ‖z - X k‖ := by
    intro k hk
    have h3 := hX.1 k hk
    have : ‖X k - c‖ ≤ ‖z - X k‖ + ‖z - c‖ := by
      calc ‖X k - c‖ = ‖(z - c) - (z - X k)‖ := by congr 1; abel
        _ ≤ ‖z - c‖ + ‖z - X k‖ := norm_sub_le _ _
        _ = ‖z - X k‖ + ‖z - c‖ := add_comm _ _
    linarith
  have hterm : ∀ k ∈ Sᶜ, ‖z - X k‖ ^ (-s) ≤ T ^ s * (max ‖z - X k‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s) :=
    fun k hk => Assembly4.rpow_neg_le_max hs hl₀ (hsep k (mem_compl.1 hk)) hT hh hhT
  have hfield := Assembly2.periodic_bulk_field_sum hs hsu hK hN hJ hX.2 z
  have hsum : ∑ k ∈ Sᶜ, (max ‖z - X k‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s) =
      ∑ l, (max ‖z - (X ∘ compEnum S) l‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s) :=
    sum_mem_eq_sum_blockEquiv Sᶜ _
  calc (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, ‖z - X k‖ ^ (-s)
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, T ^ s * (max ‖z - X k‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s) := by
        gcongr with k hk; exact hterm k hk
    _ = T ^ s * ((N : ℝ)⁻¹ *
          ∑ l, (max ‖z - (X ∘ compEnum S) l‖ ((2 : ℝ) ^ J)⁻¹) ^ (-s)) := by
        rw [← Finset.mul_sum, hsum]; ring
    _ ≤ T ^ s * Assembly2.fieldConst d s u K M := mul_le_mul_of_nonneg_left hfield hTs

end RieszPoincare.Providers.PeriodicBulk.Assembly5
