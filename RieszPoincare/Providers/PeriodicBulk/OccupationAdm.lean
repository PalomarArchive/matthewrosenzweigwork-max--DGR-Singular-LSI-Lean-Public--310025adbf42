module

/-
Occupation-limit admissibility (App. A, L4336–L4345 and L4403–L4454), on an abstract space
with finitely many levels of cells.

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart):
* `idx j : Ω → ι` labels the level-`j` cell of a point (for the torus, the dyadic cube of side
  `2^{-j}`, `TorusCells.lean`); levels `j = 0, …, J` (the grid down to `h_N = 2^{-J}`, L4339);
* `cellCount idx j Y κ` = number of sites of `Y` in the cell `κ` of level `j`;
* `occAdm idx J kcap n Y` : all occupation limits `#(Y ∩ Q) ≤ k(r)` hold (L4340–L4341, the
  event `𝒢_N`), `kcap j` playing `k(2^{-j})`.

We prove that `occAdm` is invariant under relabeling, inherited by sub-configurations, has
measurable level sets, and the two geometric inputs of the conditional gap:
* forbidden insertions (L4421–L4432): if `Y = X_{-i}` is admissible, the set of `z` with
  `Y + z` not admissible lies in the union over levels of at most `(N-1)/k_j` cells;
* joint-insertion failure (L4446–L4451): if `Y + x`, `Y + z` are admissible but `Y + x + z` is
  not, then `z` lies in the level-`j` cell of `x` for a level with `k_j ≤ N`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Diagonal

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset

variable {Ω : Type*} {ι : Type*} [DecidableEq ι]

section Comb

variable (idx : ℕ → Ω → ι)

/-- Number of sites of `Y` in the level-`j` cell `κ`. -/
def cellCount {n : ℕ} (j : ℕ) (Y : Fin n → Ω) (κ : ι) : ℕ :=
  ∑ l, if idx j (Y l) = κ then 1 else 0

variable (J : ℕ) (kcap : ℕ → ℕ)

/-- Occupation-limit admissibility: `#(Y ∩ Q) ≤ k_j` for every cell `Q` of every level
`j ≤ J`. -/
def occAdm (n : ℕ) (Y : Fin n → Ω) : Prop :=
  ∀ j ≤ J, ∀ κ, cellCount idx j Y κ ≤ kcap j

lemma cellCount_perm {n : ℕ} (j : ℕ) (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)) (κ : ι) :
    cellCount idx j (Y ∘ e) κ = cellCount idx j Y κ :=
  Equiv.sum_comp e (fun l => if idx j (Y l) = κ then 1 else 0)

lemma cellCount_addPt {n : ℕ} (j : ℕ) (Y : Fin n → Ω) (z : Ω) (κ : ι) :
    cellCount idx j (addPt Y z) κ = cellCount idx j Y κ + if idx j z = κ then 1 else 0 := by
  simp only [cellCount, addPt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

lemma occAdm_perm (n : ℕ) (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)) :
    occAdm idx J kcap n (Y ∘ e) ↔ occAdm idx J kcap n Y := by
  simp only [occAdm, cellCount_perm]

lemma occAdm_mono (n : ℕ) (Y : Fin n → Ω) (z : Ω) :
    occAdm idx J kcap (n + 1) (addPt Y z) → occAdm idx J kcap n Y := by
  intro h j hj κ
  have := h j hj κ
  rw [cellCount_addPt] at this
  omega

/-- Count of the other labels, `#(X_{-i} ∩ Q)`. -/
def cntm {N : ℕ} (i : Fin N) (j : ℕ) (X : Fin N → Ω) (κ : ι) : ℕ :=
  ∑ l ∈ univ.erase i, if idx j (X l) = κ then 1 else 0

lemma cellCount_update {N : ℕ} (i : Fin N) (j : ℕ) (X : Fin N → Ω) (x : Ω) (κ : ι) :
    cellCount idx j (Function.update X i x) κ =
      cntm idx i j X κ + if idx j x = κ then 1 else 0 := by
  unfold cellCount cntm
  rw [← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

lemma cntm_le_card {N : ℕ} (i : Fin N) (j : ℕ) (X : Fin N → Ω) (κ : ι) :
    cntm idx i j X κ ≤ N - 1 := by
  unfold cntm
  calc (∑ l ∈ univ.erase i, if idx j (X l) = κ then 1 else 0)
      ≤ ∑ l ∈ univ.erase i, (1 : ℕ) := Finset.sum_le_sum fun l _ => by split_ifs <;> omega
    _ = N - 1 := by simp [Finset.card_erase_of_mem (mem_univ i)]

/-- The saturated cells of level `j` for `Y = X_{-i}`: cells meeting `Y` with `k_j` sites. -/
def satCells {N : ℕ} (i : Fin N) (j : ℕ) (X : Fin N → Ω) : Finset ι :=
  ((univ.erase i).image fun l => idx j (X l)).filter fun κ => kcap j ≤ cntm idx i j X κ

/-- At most `(N-1)/k_j` saturated cells: `#sat · k_j ≤ N - 1`. -/
lemma card_satCells_mul_le {N : ℕ} (i : Fin N) (j : ℕ) (X : Fin N → Ω) :
    (satCells idx kcap i j X).card * kcap j ≤ N - 1 := by
  set s := univ.erase i
  set T := s.image fun l => idx j (X l)
  have hfib : s.card = ∑ κ ∈ T, (s.filter fun l => idx j (X l) = κ).card :=
    card_eq_sum_card_fiberwise fun l hl => mem_image_of_mem _ hl
  have hc : ∀ κ, cntm idx i j X κ = (s.filter fun l => idx j (X l) = κ).card := by
    intro κ; unfold cntm; rw [Finset.sum_boole]; simp [s]
  calc (satCells idx kcap i j X).card * kcap j = ∑ κ ∈ satCells idx kcap i j X, kcap j := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ κ ∈ satCells idx kcap i j X, cntm idx i j X κ :=
        Finset.sum_le_sum fun κ hκ => (Finset.mem_filter.1 hκ).2
    _ ≤ ∑ κ ∈ T, cntm idx i j X κ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = s.card := by rw [hfib]; exact Finset.sum_congr rfl fun κ _ => hc κ
    _ = N - 1 := by simp [s, Finset.card_erase_of_mem (mem_univ i)]

/-- **Forbidden insertions** (L4421–L4428). -/
lemma forbidden_subset {N : ℕ} (hk : ∀ j, 0 < kcap j) (i : Fin N) (X : Fin N → Ω)
    (hY : ∀ j ≤ J, ∀ κ, cntm idx i j X κ ≤ kcap j) :
    {z | ¬ occAdm idx J kcap N (Function.update X i z)} ⊆
      ⋃ j ∈ range (J + 1), ⋃ κ ∈ satCells idx kcap i j X, idx j ⁻¹' {κ} := by
  intro z hz
  simp only [Set.mem_ofPred_eq, occAdm, not_forall, not_le] at hz
  obtain ⟨j, hj, κ, hlt⟩ := hz
  rw [cellCount_update] at hlt
  have h1 := hY j hj κ
  have hzκ : idx j z = κ := by by_contra h; rw [if_neg h] at hlt; omega
  rw [if_pos hzκ] at hlt
  have hge : kcap j ≤ cntm idx i j X κ := by omega
  have hpos : 0 < cntm idx i j X κ := lt_of_lt_of_le (hk j) hge
  obtain ⟨l, hl, hlκ⟩ : ∃ l ∈ univ.erase i, idx j (X l) = κ := by
    by_contra h
    push Not at h
    have : cntm idx i j X κ = 0 := Finset.sum_eq_zero fun l hl => if_neg (h l hl)
    omega
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
  exact ⟨j, by omega, κ, Finset.mem_filter.2 ⟨mem_image.2 ⟨l, hl, hlκ⟩, hge⟩, hzκ⟩

/-- **Joint-insertion failure** (L4446–L4451): the failing cell contains `x` and `z` and
has `k_j ≤ N`. -/
lemma pairfail_subset {N : ℕ} (i : Fin N) (X : Fin N → Ω) (x : Ω)
    (hx : occAdm idx J kcap N (Function.update X i x)) :
    {z | occAdm idx J kcap N (Function.update X i z) ∧
        ¬ occAdm idx J kcap (N + 1) (addPt (Function.update X i x) z)} ⊆
      ⋃ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), idx j ⁻¹' {idx j x} := by
  rintro z ⟨hz, hxz⟩
  simp only [occAdm, not_forall, not_le] at hxz
  obtain ⟨j, hj, κ, hlt⟩ := hxz
  rw [cellCount_addPt, cellCount_update] at hlt
  have h1 := hx j hj κ
  have h2 := hz j hj κ
  rw [cellCount_update] at h1 h2
  have hc := cntm_le_card idx i j X κ
  have key : idx j x = κ ∧ idx j z = κ := by
    by_cases hxκ : idx j x = κ <;> by_cases hzκ : idx j z = κ <;>
      simp only [hxκ, hzκ, if_true, if_false] at hlt h1 h2 <;>
      first | exact ⟨hxκ, hzκ⟩ | omega
  rw [if_pos key.1, if_pos key.2] at hlt
  rw [if_pos key.1] at h1
  have hN : 1 ≤ N := Fin.pos_iff_nonempty.2 ⟨i⟩
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop, Finset.mem_filter,
    Finset.mem_range]
  exact ⟨j, ⟨by omega, by omega⟩, key.2.trans key.1.symm⟩

end Comb

section Meas

variable [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  (idx : ℕ → Ω → ι) (hidx : ∀ j, Measurable (idx j)) (J : ℕ) (kcap : ℕ → ℕ)

omit [Countable ι] in
include hidx in
lemma measurable_cellCount (n : ℕ) (j : ℕ) (κ : ι) :
    Measurable fun Y : Fin n → Ω => cellCount idx j Y κ := by
  unfold cellCount
  refine Finset.measurable_sum _ fun l _ => Measurable.ite ?_ measurable_const measurable_const
  exact ((hidx j).comp (measurable_pi_apply l)) (measurableSet_singleton κ)

include hidx in
lemma measurableSet_occAdm (n : ℕ) : MeasurableSet {Y : Fin n → Ω | occAdm idx J kcap n Y} := by
  have : {Y : Fin n → Ω | occAdm idx J kcap n Y} =
      ⋂ j ∈ range (J + 1), ⋂ κ : ι, {Y | cellCount idx j Y κ ≤ kcap j} := by
    ext Y
    simp only [occAdm, Set.mem_ofPred_eq, mem_iInter, Finset.mem_range]
    exact ⟨fun h j hj κ => h j (by omega) κ, fun h j hj κ => h j (by omega) κ⟩
  rw [this]
  refine Finset.measurableSet_biInter _ fun j _ => MeasurableSet.iInter fun κ => ?_
  exact (measurable_cellCount idx hidx n j κ) (Set.to_countable {m : ℕ | m ≤ kcap j}).measurableSet

end Meas

end RieszPoincare.Providers.PeriodicBulk
