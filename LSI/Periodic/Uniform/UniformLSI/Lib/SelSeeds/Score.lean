module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Cutoff
public import UniformLSI.Lib.Seeds.Rows

/-!
# The capped retained score

`seedScore` equals `rowAfter` of the transformed capped values (the transform is monotone), and
`rowAfter` is monotone, shift-equivariant and Lipschitz in the values.  Consequences: possible
seeds have `t_i^{(k)} > T` (`lt_rowTail_of_seedProb_pos`), forced seeds `t_i^{(k)} ≥ 2T` have
`p_i = 1` (`seedProb_eq_one`), and the score is the minimum of finitely many branch sums
(`seedScore_le_branchVal`, `exists_branchVal_eq`).
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.Seeds

noncomputable section

/-! ### Sorting and monotone maps -/

theorem sort_map_of_monotone (M : Multiset ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    (M.map φ).sort (· ≥ ·) = (M.sort (· ≥ ·)).map φ := by
  have hp : ((M.map φ).sort (· ≥ ·)).Perm ((M.sort (· ≥ ·)).map φ) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq]
  exact hp.eq_of_pairwise' (Multiset.pairwise_sort _ _)
    (List.pairwise_map.2 ((Multiset.pairwise_sort _ _).imp fun h => hφ h))

variable {ι : Type*}

theorem rowAfter_comp (k : ℕ) (S : Finset ι) (v : ι → ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    rowAfter k S (fun j => φ (v j)) = ((((S.val.map v).sort (· ≥ ·)).drop k).map φ).sum := by
  unfold rowAfter
  rw [show S.val.map (fun j => φ (v j)) = (S.val.map v).map φ from (Multiset.map_map _ _ _).symm,
    sort_map_of_monotone _ hφ, ← List.map_drop]

theorem length_drop_sort (k : ℕ) (S : Finset ι) (v : ι → ℝ) :
    (((S.val.map v).sort (· ≥ ·)).drop k).length = S.card - k := by
  rw [List.length_drop, Multiset.length_sort, Multiset.card_map, Finset.card_val]

theorem list_sum_map_add_const (l : List ℝ) (c : ℝ) :
    (l.map (· + c)).sum = l.sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    push_cast
    ring

theorem rowAfter_add_const (k : ℕ) (S : Finset ι) (v : ι → ℝ) (c : ℝ) :
    rowAfter k S (fun j => v j + c) = rowAfter k S v + ((S.card - k : ℕ) : ℝ) * c := by
  rw [rowAfter_comp k S v (φ := (· + c)) (fun _ _ h => by simpa using h),
    list_sum_map_add_const, length_drop_sort]
  rfl

theorem rowAfter_mul_const (k : ℕ) (S : Finset ι) (v : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    rowAfter k S (fun j => v j * a) = rowAfter k S v * a := by
  rw [rowAfter_comp k S v (φ := (· * a)) (fun _ _ h => mul_le_mul_of_nonneg_right h ha),
    List.sum_map_mul_right, List.map_id']
  rfl

variable [DecidableEq ι]

/-- `rowAfter` is monotone in the values (no sign condition). -/
theorem rowAfter_mono (k : ℕ) (S : Finset ι) {u v : ι → ℝ} (h : ∀ j ∈ S, u j ≤ v j) :
    rowAfter k S u ≤ rowAfter k S v := by
  set c : ℝ := ∑ j ∈ S, (|u j| + |v j|) with hc
  have hcu : ∀ j ∈ S, 0 ≤ u j + c := fun j hj => by
    have : |u j| + |v j| ≤ c := Finset.single_le_sum (f := fun j => |u j| + |v j|)
      (fun _ _ => by positivity) hj
    have := neg_abs_le (u j)
    linarith [abs_nonneg (v j)]
  have hcv : ∀ j ∈ S, 0 ≤ v j + c := fun j hj => (hcu j hj).trans (by linarith [h j hj])
  set u' : ι → ℝ := fun j => max (u j + c) 0
  set v' : ι → ℝ := fun j => max (v j + c) 0
  have hu' : rowAfter k S u' = rowAfter k S (fun j => u j + c) :=
    rowAfter_congr k fun j hj => max_eq_left (hcu j hj)
  have hv' : rowAfter k S v' = rowAfter k S (fun j => v j + c) :=
    rowAfter_congr k fun j hj => max_eq_left (hcv j hj)
  have hle : rowAfter k S u' ≤ rowAfter k S v' := by
    obtain ⟨T, hTS, hTk, hT⟩ := rowAfter_exists k S v'
    rw [hT]
    refine (rowAfter_le_sum_sdiff k S u' (fun _ => le_max_right _ _) T hTS hTk).trans ?_
    refine Finset.sum_le_sum fun j hj => ?_
    have hjS := (Finset.mem_sdiff.1 hj).1
    exact max_le_max (by linarith [h j hjS]) le_rfl
  rw [hu', hv', rowAfter_add_const, rowAfter_add_const] at hle
  linarith

/-- `rowAfter` is Lipschitz in the values. -/
theorem abs_rowAfter_sub_le (k : ℕ) (S : Finset ι) {u v : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j ∈ S, |u j - v j| ≤ δ) :
    |rowAfter k S u - rowAfter k S v| ≤ S.card * δ := by
  have hm : ((S.card - k : ℕ) : ℝ) * δ ≤ S.card * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hδ
  have h1 : rowAfter k S u ≤ rowAfter k S v + ((S.card - k : ℕ) : ℝ) * δ := by
    rw [← rowAfter_add_const]
    exact rowAfter_mono k S fun j hj => by linarith [(abs_le.1 (h j hj)).2]
  have h2 : rowAfter k S v ≤ rowAfter k S u + ((S.card - k : ℕ) : ℝ) * δ := by
    rw [← rowAfter_add_const]
    exact rowAfter_mono k S fun j hj => by linarith [(abs_le.1 (h j hj)).1]
  rw [abs_le]
  constructor <;> linarith

/-- `1 - e^{-∑ a_j} ≤ ∑ (1 - e^{-a_j})` for `a_j ≥ 0`. -/
theorem one_sub_exp_neg_sum_le (A : Finset ι) (a : ι → ℝ) (ha : ∀ j ∈ A, 0 ≤ a j) :
    1 - Real.exp (-∑ j ∈ A, a j) ≤ ∑ j ∈ A, (1 - Real.exp (-a j)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have ih' := ih fun l hl => ha l (Finset.mem_insert_of_mem hl)
    have haj := ha j (Finset.mem_insert_self j A)
    have hs : 0 ≤ ∑ l ∈ A, a l := Finset.sum_nonneg fun l hl => ha l (Finset.mem_insert_of_mem hl)
    have hx : Real.exp (-a j) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hy : Real.exp (-∑ l ∈ A, a l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hx0 := Real.exp_pos (-a j)
    have hy0 := Real.exp_pos (-∑ l ∈ A, a l)
    rw [neg_add, Real.exp_add]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]

/-! ### The seed score -/

section Score

variable {d N : ℕ}

/-- The transform `c ↦ 1 - e^{-c/(2T)}`. -/
def phiT (T c : ℝ) : ℝ := 1 - Real.exp (-(c / (2 * T)))

theorem phiT_mono {T : ℝ} (hT : 0 < T) : Monotone (phiT T) := fun a b h => by
  unfold phiT
  have : a / (2 * T) ≤ b / (2 * T) := div_le_div_of_nonneg_right h (by linarith)
  have := Real.exp_le_exp.2 (neg_le_neg this)
  linarith

theorem phiT_nonneg {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) : 0 ≤ phiT T c := by
  unfold phiT
  have : 0 ≤ c / (2 * T) := div_nonneg hc (by linarith)
  have := Real.exp_le_one_iff.2 (neg_nonpos.2 this)
  linarith

theorem phiT_le {T c : ℝ} : phiT T c ≤ c / (2 * T) := by
  unfold phiT
  have := Real.add_one_le_exp (-(c / (2 * T)))
  linarith

/-- The seed score as `rowAfter` of the transformed capped values. -/
theorem seedScore_eq (G : Torus d → ℝ) (lam L : ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (X : Config d N) (i : Fin N) :
    seedScore G lam L T k X i =
      rowAfter k (Finset.univ.erase i) fun j => phiT T (min (lam * G (X i - X j)) L) := by
  rw [rowAfter_comp k _ (fun j => min (lam * G (X i - X j)) L) (phiT_mono hT)]
  rfl

theorem rowTail_eq (G : Torus d → ℝ) (lam : ℝ) (k : ℕ) (X : Config d N) (i : Fin N) :
    rowTail G lam k Finset.univ X i =
      rowAfter k (Finset.univ.erase i) fun j => lam * G (X i - X j) := rfl

/-- `R_i ≤ t_i^{(k)} / (2T)`. -/
theorem seedScore_le_rowTail (G : Torus d → ℝ) (lam L : ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (X : Config d N) (i : Fin N) :
    seedScore G lam L T k X i ≤ rowTail G lam k Finset.univ X i * (1 / (2 * T)) := by
  rw [seedScore_eq G lam L hT, rowTail_eq, ← rowAfter_mul_const _ _ _ (by positivity)]
  refine rowAfter_mono k _ fun j _ => ?_
  calc phiT T (min (lam * G (X i - X j)) L) ≤ min (lam * G (X i - X j)) L / (2 * T) := phiT_le
    _ ≤ lam * G (X i - X j) / (2 * T) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
    _ = lam * G (X i - X j) * (1 / (2 * T)) := by ring

/-- **Possible seeds**: `p_i > 0` forces `t_i^{(k)} > T`. -/
theorem lt_rowTail_of_seedProb_pos {d N : ℕ} {θ : ℝ → ℝ} {Cθ : ℝ} (hθ : IsSelCutoff θ Cθ)
    {G : Torus d → ℝ} {lam L T : ℝ} (hT : 0 < T) {k : ℕ} (X : Config d N) (i : Fin N)
    (h : 0 < seedProb θ G lam L T k X i) :
    T < rowTail G lam k Finset.univ X i := by
  have h1 := hθ.half_lt h
  have h2 := seedScore_le_rowTail G lam L hT k X i
  have h3 : 1 / 2 < rowTail G lam k Finset.univ X i * (1 / (2 * T)) := h1.trans_le h2
  rw [mul_one_div, lt_div_iff₀ (by linarith)] at h3
  linarith

/-- `R_i ≥ 1 - e^{-V_i/(2T)}`, `V_i` the capped retained sum. -/
theorem one_sub_exp_le_seedScore (G : Torus d → ℝ) (hG0 : ∀ x, 0 ≤ G x) {lam L T : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hT : 0 < T) (k : ℕ) (X : Config d N) (i : Fin N) :
    1 - Real.exp (-(rowAfter k (Finset.univ.erase i)
        (fun j => min (lam * G (X i - X j)) L) / (2 * T))) ≤ seedScore G lam L T k X i := by
  set S := Finset.univ.erase i
  set c : Fin N → ℝ := fun j => min (lam * G (X i - X j)) L with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => le_min (mul_nonneg hlam (hG0 _)) hL
  rw [seedScore_eq G lam L hT]
  obtain ⟨T₂, hT₂S, hT₂k, hR⟩ := rowAfter_exists k S fun j => phiT T (c j)
  rw [hR]
  have hV := rowAfter_le_sum_sdiff k S c hc0 T₂ hT₂S hT₂k
  have hprod := one_sub_exp_neg_sum_le (S \ T₂) (fun j => c j / (2 * T))
    (fun j _ => div_nonneg (hc0 j) (by linarith))
  have e : ∑ j ∈ S \ T₂, c j / (2 * T) = (∑ j ∈ S \ T₂, c j) / (2 * T) := by
    rw [Finset.sum_div]
  rw [e] at hprod
  refine le_trans ?_ hprod
  have : rowAfter k S c / (2 * T) ≤ (∑ j ∈ S \ T₂, c j) / (2 * T) :=
    div_le_div_of_nonneg_right hV (by linarith)
  have := Real.exp_le_exp.2 (neg_le_neg this)
  linarith

/-- `V_i ≥ min(L, t_i^{(k)})`. -/
theorem min_le_cappedRow (G : Torus d → ℝ) (hG0 : ∀ x, 0 ≤ G x) {lam L : ℝ} (hlam : 0 ≤ lam)
    (hL : 0 ≤ L) (k : ℕ) (X : Config d N) (i : Fin N) :
    min L (rowTail G lam k Finset.univ X i) ≤
      rowAfter k (Finset.univ.erase i) (fun j => min (lam * G (X i - X j)) L) := by
  set S := Finset.univ.erase i
  set v : Fin N → ℝ := fun j => lam * G (X i - X j) with hv
  have hv0 : ∀ j, 0 ≤ v j := fun j => mul_nonneg hlam (hG0 _)
  have hc0 : ∀ j, 0 ≤ min (v j) L := fun j => le_min (hv0 j) hL
  obtain ⟨T₁, hT₁S, hT₁k, hV⟩ := rowAfter_exists k S fun j => min (v j) L
  show min L (rowAfter k S v) ≤ rowAfter k S fun j => min (v j) L
  rw [hV]
  by_cases hex : ∃ j ∈ S \ T₁, L ≤ v j
  · obtain ⟨j, hj, hjL⟩ := hex
    have h1 : min (v j) L ≤ ∑ l ∈ S \ T₁, min (v l) L :=
      Finset.single_le_sum (f := fun l => min (v l) L) (fun l _ => hc0 l) hj
    rw [min_eq_right hjL] at h1
    exact (min_le_left _ _).trans h1
  · push Not at hex
    have e : ∑ l ∈ S \ T₁, min (v l) L = ∑ l ∈ S \ T₁, v l :=
      Finset.sum_congr rfl fun l hl => min_eq_left (hex l hl).le
    rw [e]
    exact (min_le_right _ _).trans (rowAfter_le_sum_sdiff k S v hv0 T₁ hT₁S hT₁k)

/-- **Forced seeds**: for `L ≥ 2T`, `t_i^{(k)} ≥ 2T` forces `p_i = 1`. -/
theorem seedProb_eq_one {d N : ℕ} {θ : ℝ → ℝ} {Cθ : ℝ} (hθ : IsSelCutoff θ Cθ)
    {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {lam L T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T)
    (hL : 2 * T ≤ L) {k : ℕ} (X : Config d N) (i : Fin N)
    (h : 2 * T ≤ rowTail G lam k Finset.univ X i) :
    seedProb θ G lam L T k X i = 1 := by
  have hL0 : 0 ≤ L := by linarith
  have h1 := min_le_cappedRow G hG0 hlam hL0 k X i
  have h2 : 2 * T ≤ rowAfter k (Finset.univ.erase i) (fun j => min (lam * G (X i - X j)) L) :=
    (le_min hL h).trans h1
  have h3 := one_sub_exp_le_seedScore G hG0 hlam hL0 hT k X i
  have h4 : 1 ≤ rowAfter k (Finset.univ.erase i)
      (fun j => min (lam * G (X i - X j)) L) / (2 * T) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h5 := Real.exp_le_exp.2 (neg_le_neg h4)
  exact hθ.2.2.2.1 _ (by linarith)

/-! ### Branches -/

/-- A branch: a deletion set and a cap choice; its value is the retained transformed sum. -/
def branchVal (G : Torus d → ℝ) (lam L T : ℝ) (X : Config d N) (i : Fin N)
    (b : Finset (Fin N) × (Fin N → Bool)) : ℝ :=
  ∑ j ∈ (Finset.univ.erase i) \ b.1,
    (if b.2 j then phiT T L else phiT T (lam * G (X i - X j)))

/-- The admissible branches (at most `k` deletions among the other labels). -/
def branches (N k : ℕ) (i : Fin N) : Finset (Finset (Fin N) × (Fin N → Bool)) :=
  Finset.univ.filter fun b => b.1 ⊆ Finset.univ.erase i ∧ b.1.card ≤ k

theorem seedScore_le_branchVal (G : Torus d → ℝ) (hG0 : ∀ x, 0 ≤ G x) {lam L T : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hT : 0 < T) {k : ℕ} (X : Config d N) (i : Fin N)
    {b : Finset (Fin N) × (Fin N → Bool)} (hb : b ∈ branches N k i) :
    seedScore G lam L T k X i ≤ branchVal G lam L T X i b := by
  rw [branches, Finset.mem_filter] at hb
  rw [seedScore_eq G lam L hT]
  refine (rowAfter_le_sum_sdiff k _ _ (fun j => phiT_nonneg hT
    (le_min (mul_nonneg hlam (hG0 _)) hL)) b.1 hb.2.1 hb.2.2).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact phiT_mono hT (min_le_right _ _)
  · exact phiT_mono hT (min_le_left _ _)

theorem exists_branchVal_eq (G : Torus d → ℝ) {lam L T : ℝ} (hT : 0 < T) (k : ℕ) (X : Config d N) (i : Fin N) :
    ∃ b ∈ branches N k i, seedScore G lam L T k X i = branchVal G lam L T X i b := by
  rw [seedScore_eq G lam L hT]
  obtain ⟨T₁, hT₁S, hT₁k, hR⟩ := rowAfter_exists k (Finset.univ.erase i)
    fun j => phiT T (min (lam * G (X i - X j)) L)
  refine ⟨(T₁, fun j => decide (L ≤ lam * G (X i - X j))), ?_, ?_⟩
  · rw [branches, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hT₁S, hT₁k⟩
  · rw [hR, branchVal]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : L ≤ lam * G (X i - X j)
    · simp [hj]
    · simp [hj, min_eq_left (le_of_not_ge hj)]

end Score

end

end UniformLSI.Lib.SelSeeds

end
