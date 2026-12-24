module

/-
The joint-failure kernel `H_X` for occupation-limit admissibility (App. A, L4500–L4511 and
L4547–L4552): "`H_X(z,v) = ∑_Q 1_Q(z) 1_Q(v)`, with the sum over maximal cells whose
occupation in `X` equals `k(r) - 1`. These cells are disjoint, hence `H_X` is positive
semidefinite. For individually allowed proposals it detects joint failure."

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), for a configuration `X` of `N` sites:
* `nearSat X j w`: the level-`j` cell of `w` holds at least `k_j - 1` sites of `X`;
* `fcell X j κ`: the points of the level-`j` cell `κ` whose cell is near-saturated at level `j`
  and at no coarser level `j' < j` — the maximal near-saturated cells (disjoint);
* `failK X z v = ∑_{(j,κ)} 1_{fcell X j κ}(z) 1_{fcell X j κ}(v)`, the sum over the finitely
  many `(j, κ)`, `j ≤ J`, with `κ` meeting `X`.

Proved, with nested levels (`idx j z = idx j v → idx j' z = idx j' v` for `j' ≤ j`) and
`k_j ≥ 2`:
* `failK_eq_of_adm`: if `X + z` and `X + v` are admissible, `failK X z v = 1{X+z+v not adm}`;
* `failK_mem`, `failK_symm`, `measurable_failK`;
* `failK_cell`: `failK X z v ≠ 0` forces a common level-`j` cell with `k_j ≤ N + 1`;
* `kform_failK_nonneg`: `⟨F, H_X F⟩ ≥ 0`.
-/
public import RieszPoincare.Providers.PeriodicBulk.OccupationAdm
public import RieszPoincare.Providers.PeriodicBulk.RemainderKernel

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset

variable {Ω : Type*} {ι : Type*} [DecidableEq ι] (idx : ℕ → Ω → ι) (J : ℕ) (kcap : ℕ → ℕ)
  {N : ℕ}

/-- The level-`j` cell of `w` already holds `≥ k_j - 1` sites of `X`. -/
def nearSat (X : Fin N → Ω) (j : ℕ) (w : Ω) : Prop :=
  kcap j < cellCount idx j X (idx j w) + 2

/-- Maximal near-saturated cell `(j, κ)`: points of the level-`j` cell `κ`, near-saturated at
level `j` and at no level `j' < j`. -/
def fcell (X : Fin N → Ω) (j : ℕ) (κ : ι) : Set Ω :=
  {w | idx j w = κ ∧ nearSat idx kcap X j w ∧ ∀ j' < j, ¬ nearSat idx kcap X j' w}

/-- Index set: levels `j ≤ J` and cells meeting `X`. -/
def fcellIdx (X : Fin N → Ω) : Finset (ℕ × ι) :=
  univ.biUnion fun l : Fin N => (range (J + 1)).image fun j => (j, idx j (X l))

/-- **Joint-failure kernel** `H_X(z,v) = ∑ 1_Q(z) 1_Q(v)` over maximal near-saturated cells. -/
noncomputable def failK (X : Fin N → Ω) (z v : Ω) : ℝ :=
  ∑ c ∈ fcellIdx idx J X, (fcell idx kcap X c.1 c.2).indicator 1 z *
    (fcell idx kcap X c.1 c.2).indicator 1 v

lemma cellCount_le_card {n : ℕ} (j : ℕ) (Y : Fin n → Ω) (κ : ι) : cellCount idx j Y κ ≤ n := by
  unfold cellCount
  calc (∑ l, if idx j (Y l) = κ then 1 else 0) ≤ ∑ _l : Fin n, (1 : ℕ) :=
        Finset.sum_le_sum fun l _ => by split_ifs <;> omega
    _ = n := by simp

lemma fcell_unique (X : Fin N → Ω) {j j' : ℕ} {κ κ' : ι} {w : Ω}
    (h : w ∈ fcell idx kcap X j κ) (h' : w ∈ fcell idx kcap X j' κ') : j = j' ∧ κ = κ' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hj : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd h2 (h3' j hlt)
    · exact heq
    · exact absurd h2' (h3 j' hgt)
  subst hj
  exact ⟨rfl, h1.symm.trans h1'⟩

lemma cellCount_addPt_addPt (j : ℕ) (X : Fin N → Ω) (z v : Ω) (κ : ι) :
    cellCount idx j (addPt (addPt X z) v) κ =
      cellCount idx j X κ + (if idx j z = κ then 1 else 0) + (if idx j v = κ then 1 else 0) := by
  rw [cellCount_addPt, cellCount_addPt]

/-- Two points of a common maximal near-saturated cell fail jointly. -/
lemma not_adm_of_fcell (X : Fin N → Ω) {j : ℕ} (hj : j ≤ J) {κ : ι} {z v : Ω}
    (hz : z ∈ fcell idx kcap X j κ) (hv : v ∈ fcell idx kcap X j κ) :
    ¬ occAdm idx J kcap (N + 2) (addPt (addPt X z) v) := by
  intro h
  have := h j hj κ
  rw [cellCount_addPt_addPt, if_pos hz.1, if_pos hv.1] at this
  have h2 := hz.2.1
  unfold nearSat at h2
  rw [hz.1] at h2
  omega

/-- **Joint failure lies in a maximal near-saturated cell** (L4446–L4451, L4507–L4510). -/
lemma fcell_of_not_adm (hnest : ∀ j j' (z v : Ω), j' ≤ j → idx j z = idx j v → idx j' z = idx j' v)
    (hk2 : ∀ j, 2 ≤ kcap j) (X : Fin N → Ω) {z v : Ω}
    (hz : occAdm idx J kcap (N + 1) (addPt X z)) (hv : occAdm idx J kcap (N + 1) (addPt X v))
    (hzv : ¬ occAdm idx J kcap (N + 2) (addPt (addPt X z) v)) :
    ∃ c ∈ fcellIdx idx J X, z ∈ fcell idx kcap X c.1 c.2 ∧ v ∈ fcell idx kcap X c.1 c.2 := by
  classical
  simp only [occAdm, not_forall, not_le] at hzv
  obtain ⟨j, hjJ, κ, hlt⟩ := hzv
  rw [cellCount_addPt_addPt] at hlt
  have h1 := hz j hjJ κ
  have h2 := hv j hjJ κ
  rw [cellCount_addPt] at h1 h2
  have key : idx j z = κ ∧ idx j v = κ := by
    by_cases hzκ : idx j z = κ <;> by_cases hvκ : idx j v = κ <;>
      simp only [hzκ, hvκ, if_true, if_false] at hlt h1 h2 <;>
      first | exact ⟨hzκ, hvκ⟩ | omega
  have hsz : nearSat idx kcap X j z := by
    unfold nearSat; rw [key.1]; rw [if_pos key.1, if_pos key.2] at hlt; omega
  have hex : ∃ j', nearSat idx kcap X j' z := ⟨j, hsz⟩
  set j₀ := Nat.find hex
  have hj₀ : nearSat idx kcap X j₀ z := Nat.find_spec hex
  have hj₀j : j₀ ≤ j := Nat.find_min' hex hsz
  have hmin : ∀ j' < j₀, ¬ nearSat idx kcap X j' z := fun j' h => Nat.find_min hex h
  have hsame : ∀ j' ≤ j, idx j' z = idx j' v := fun j' hj' =>
    hnest j j' z v hj' (key.1.trans key.2.symm)
  have hsat_iff : ∀ j' ≤ j, (nearSat idx kcap X j' z ↔ nearSat idx kcap X j' v) := by
    intro j' hj'; unfold nearSat; rw [hsame j' hj']
  refine ⟨(j₀, idx j₀ z), ?_, ⟨rfl, hj₀, hmin⟩, ⟨(hsame j₀ hj₀j).symm, (hsat_iff j₀ hj₀j).1 hj₀,
    fun j' hj' => fun hs => hmin j' hj' ((hsat_iff j' (by omega)).2 hs)⟩⟩
  -- the cell meets `X` because `k_{j₀} ≥ 2`
  have hpos : 0 < cellCount idx j₀ X (idx j₀ z) := by
    have := hk2 j₀; unfold nearSat at hj₀; omega
  obtain ⟨l, hl⟩ : ∃ l, idx j₀ (X l) = idx j₀ z := by
    by_contra h
    push Not at h
    have : cellCount idx j₀ X (idx j₀ z) = 0 :=
      Finset.sum_eq_zero fun l _ => if_neg (h l)
    omega
  simp only [fcellIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  exact ⟨l, j₀, by omega, rfl, hl⟩

/-- `failK X z v = 1` when `z`, `v` share a maximal near-saturated cell. -/
lemma failK_eq_one (X : Fin N → Ω) {z v : Ω} (h : ∃ c ∈ fcellIdx idx J X,
      z ∈ fcell idx kcap X c.1 c.2 ∧ v ∈ fcell idx kcap X c.1 c.2) :
    failK idx J kcap X z v = 1 := by
  classical
  obtain ⟨c, hc, hz, hv⟩ := h
  unfold failK
  rw [Finset.sum_eq_single c]
  · simp [Set.indicator_of_mem hz, Set.indicator_of_mem hv]
  · intro c' _ hne
    by_cases hz' : z ∈ fcell idx kcap X c'.1 c'.2
    · exfalso
      obtain ⟨e1, e2⟩ := fcell_unique idx kcap X hz hz'
      exact hne (Prod.ext e1.symm e2.symm)
    · simp [Set.indicator_of_notMem hz']
  · intro h'; exact absurd hc h'

/-- `failK X z v = 0` otherwise. -/
lemma failK_eq_zero (X : Fin N → Ω) {z v : Ω} (h : ¬ ∃ c ∈ fcellIdx idx J X,
      z ∈ fcell idx kcap X c.1 c.2 ∧ v ∈ fcell idx kcap X c.1 c.2) :
    failK idx J kcap X z v = 0 := by
  push Not at h
  refine Finset.sum_eq_zero fun c hc => ?_
  by_cases hz : z ∈ fcell idx kcap X c.1 c.2
  · simp [Set.indicator_of_notMem (h c hc hz)]
  · simp [Set.indicator_of_notMem hz]

lemma failK_mem (X : Fin N → Ω) (z v : Ω) :
    0 ≤ failK idx J kcap X z v ∧ failK idx J kcap X z v ≤ 1 := by
  by_cases h : ∃ c ∈ fcellIdx idx J X, z ∈ fcell idx kcap X c.1 c.2 ∧ v ∈ fcell idx kcap X c.1 c.2
  · rw [failK_eq_one idx J kcap X h]; norm_num
  · rw [failK_eq_zero idx J kcap X h]; norm_num

lemma failK_symm (X : Fin N → Ω) (z v : Ω) : failK idx J kcap X z v = failK idx J kcap X v z := by
  unfold failK
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma fst_le_of_mem_fcellIdx (X : Fin N → Ω) {c : ℕ × ι} (hc : c ∈ fcellIdx idx J X) :
    c.1 ≤ J := by
  simp only [fcellIdx, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hc
  obtain ⟨l, -, j, hj, rfl⟩ := hc
  simp only; omega

/-- **`H_X` detects joint failure** for individually allowed proposals (L4507–L4510):
if `X+z`, `X+v` are admissible and `X+z+v` is admissible, `H_X(z,v) = 0`. -/
lemma failK_eq_zero_of_adm (X : Fin N → Ω) {z v : Ω}
    (hzv : occAdm idx J kcap (N + 2) (addPt (addPt X z) v)) : failK idx J kcap X z v = 0 := by
  refine failK_eq_zero idx J kcap X ?_
  rintro ⟨c, hc, h1, h2⟩
  exact not_adm_of_fcell idx J kcap X (fst_le_of_mem_fcellIdx idx J X hc) h1 h2 hzv

/-- ... and if `X+z+v` is not admissible, `H_X(z,v) = 1`. -/
lemma failK_eq_one_of_not_adm
    (hnest : ∀ j j' (z v : Ω), j' ≤ j → idx j z = idx j v → idx j' z = idx j' v)
    (hk2 : ∀ j, 2 ≤ kcap j) (X : Fin N → Ω) {z v : Ω}
    (hz : occAdm idx J kcap (N + 1) (addPt X z)) (hv : occAdm idx J kcap (N + 1) (addPt X v))
    (hzv : ¬ occAdm idx J kcap (N + 2) (addPt (addPt X z) v)) : failK idx J kcap X z v = 1 :=
  failK_eq_one idx J kcap X (fcell_of_not_adm idx J kcap hnest hk2 X hz hv hzv)

/-- `failK X z v ≠ 0` forces a common level-`j` cell, `j ≤ J`, with `k_j ≤ N + 1`. -/
lemma failK_cell (X : Fin N → Ω) {z v : Ω} (h : failK idx J kcap X z v ≠ 0) :
    ∃ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N + 1), idx j v = idx j z := by
  by_cases hc : ∃ c ∈ fcellIdx idx J X, z ∈ fcell idx kcap X c.1 c.2 ∧ v ∈ fcell idx kcap X c.1 c.2
  · obtain ⟨c, hc, h1, h2⟩ := hc
    have hcJ := fst_le_of_mem_fcellIdx idx J X hc
    have hk : kcap c.1 ≤ N + 1 := by
      have := h1.2.1
      unfold nearSat at this
      have := cellCount_le_card idx c.1 X (idx c.1 z)
      omega
    exact ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk⟩, h2.1.trans h1.1.symm⟩
  · exact absurd (failK_eq_zero idx J kcap X hc) h

section Meas

variable [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  (hidx : ∀ j, Measurable (idx j))

include hidx in
lemma measurableSet_fcell (X : Fin N → Ω) (j : ℕ) (κ : ι) :
    MeasurableSet (fcell idx kcap X j κ) := by
  have hpre : ∀ (j' : ℕ) (P : ι → Prop), MeasurableSet {w | P (idx j' w)} := fun j' P =>
    hidx j' (Set.to_countable {κ' | P κ'}).measurableSet
  have : fcell idx kcap X j κ = {w | idx j w = κ} ∩ {w | nearSat idx kcap X j w} ∩
      ⋂ j' ∈ range j, {w | ¬ nearSat idx kcap X j' w} := by
    ext w
    simp only [fcell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    tauto
  rw [this]
  refine ((hpre j fun κ' => κ' = κ).inter (hpre j fun κ' =>
    kcap j < cellCount idx j X κ' + 2)).inter (Finset.measurableSet_biInter _ fun j' _ => ?_)
  exact hpre j' fun κ' => ¬ kcap j' < cellCount idx j' X κ' + 2

include hidx in
lemma measurable_failK (X : Fin N → Ω) :
    Measurable fun q : Ω × Ω => failK idx J kcap X q.1 q.2 := by
  unfold failK
  refine Finset.measurable_sum _ fun c _ => ?_
  exact ((measurable_const.indicator (measurableSet_fcell idx kcap hidx X c.1 c.2)).comp
    measurable_fst).mul
    ((measurable_const.indicator (measurableSet_fcell idx kcap hidx X c.1 c.2)).comp measurable_snd)

include hidx in
/-- **`H_X` is positive semidefinite** (L4547–L4552). -/
theorem kform_failK_nonneg (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Fin N → Ω)
    (F : Ω → ℝ) (hF : Integrable F ν) : 0 ≤ kform ν (failK idx J kcap X) F F := by
  set S := fcellIdx idx J X
  set e := S.equivFin
  set Qc : Fin S.card → Set Ω := fun k => fcell idx kcap X (e.symm k).1.1 (e.symm k).1.2
  have hQ : ∀ k, MeasurableSet (Qc k) := fun k => measurableSet_fcell idx kcap hidx X _ _
  have heq : failK idx J kcap X = fun z v => ∑ k, (Qc k).indicator 1 z * (Qc k).indicator 1 v := by
    funext z v
    unfold failK
    rw [← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e.symm (fun c : S => (fcell idx kcap X c.1.1 c.1.2).indicator 1 z *
      (fcell idx kcap X c.1.1 c.1.2).indicator 1 v)).symm
  rw [heq]
  exact (kform_cells_nonneg ν Qc hQ F hF).2

end Meas

end RieszPoincare.Providers.PeriodicBulk
