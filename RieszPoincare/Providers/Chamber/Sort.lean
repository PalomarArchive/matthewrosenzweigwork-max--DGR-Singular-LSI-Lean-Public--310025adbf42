module

public import Mathlib
public import RieszPoincare.Providers.Misc.Rearrangement

@[expose] public section

/-!
# The scalar sorting map on particle configurations (`lem:dilute#chamber-poincare`, L1346–L1361)

Configurations of `n` particles in `ℝ^d` are written in flat coordinates `x : Fin n × Fin d → ℝ`
(`x (i, j)` is coordinate `j` of particle `i`); `j0` is the distinguished first coordinate.
`sortMap j0` sorts the first coordinates increasingly (stable `Tuple.sort`) and keeps every
transverse coordinate in its slot, i.e. transverse coordinates are indexed by rank (L1344–L1346,
footnote L1357–L1360).
-/

set_option autoImplicit false

open MeasureTheory Function Set Filter Topology

namespace RieszPoincare.Providers.Chamber

variable {n d : ℕ} (j0 : Fin d)

/-- The first coordinates `t_i = x (i, j0)`. -/
def firstCoords (x : Fin n × Fin d → ℝ) : Fin n → ℝ := fun i => x (i, j0)

/-- A permutation of the particles acting on the first coordinates only. -/
def liftPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n × Fin d) where
  toFun p := (if p.2 = j0 then σ p.1 else p.1, p.2)
  invFun p := (if p.2 = j0 then σ.symm p.1 else p.1, p.2)
  left_inv p := by
    obtain ⟨a, b⟩ := p
    by_cases h : b = j0
    · subst h; simp
    · simp [h]
  right_inv p := by
    obtain ⟨a, b⟩ := p
    by_cases h : b = j0
    · subst h; simp
    · simp [h]

/-- The sorting permutation of the first coordinates. -/
noncomputable def sortPerm (x : Fin n × Fin d → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (firstCoords j0 x)

/-- The scalar sorting map: first coordinates sorted, transverse coordinates unchanged. -/
noncomputable def sortMap (x : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  x ∘ liftPerm j0 (sortPerm j0 x)

lemma liftPerm_apply (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin d) :
    liftPerm j0 σ p = (if p.2 = j0 then σ p.1 else p.1, p.2) := rfl

lemma firstCoords_comp_liftPerm (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) :
    firstCoords j0 (x ∘ liftPerm j0 σ) = firstCoords j0 x ∘ σ := by
  funext i; simp [firstCoords, liftPerm_apply]

/-- `Tuple.sort` only depends on the order pattern of the tuple. -/
lemma sort_eq_of_le_iff {f g : Fin n → ℝ} (h : ∀ a b, f a ≤ f b ↔ g a ≤ g b) :
    Tuple.sort f = Tuple.sort g := by
  have hg := (Tuple.eq_sort_iff (σ := Tuple.sort g) (f := g)).1 rfl
  have heq : ∀ a b, f a = f b ↔ g a = g b := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, h a b, h b a]
  symm
  refine Tuple.eq_sort_iff.2 ⟨fun a b hab => (h _ _).2 (hg.1 hab), fun i j hij hf => ?_⟩
  exact hg.2 i j hij ((heq _ _).1 hf)

lemma sort_eq_of_strictMono {f : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} (h : StrictMono (f ∘ σ)) :
    Tuple.sort f = σ := by
  symm
  refine Tuple.eq_sort_iff.2 ⟨h.monotone, fun i j hij hf => ?_⟩
  exact absurd hf (h hij).ne

lemma sortMap_apply (x : Fin n × Fin d → ℝ) (p : Fin n × Fin d) :
    sortMap j0 x p = x (liftPerm j0 (sortPerm j0 x) p) := rfl

/-- Each sorted first coordinate is continuous (sorting is `1`-Lipschitz in `ℓ²`). -/
lemma continuous_sorted (r : Fin n) : Continuous fun a : Fin n → ℝ => a (Tuple.sort a r) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨ε / ((n : ℝ) + 1), div_pos hε hn, fun b hb => ?_⟩
  have key := RieszPoincare.Providers.Misc.sum_sq_sort_sub_le b a
  have h1 : (b (Tuple.sort b r) - a (Tuple.sort a r)) ^ 2 ≤
      ∑ j, (b (Tuple.sort b j) - a (Tuple.sort a j)) ^ 2 :=
    Finset.single_le_sum (f := fun j => (b (Tuple.sort b j) - a (Tuple.sort a j)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ r)
  have h2 : ∑ j, (b j - a j) ^ 2 ≤ ∑ _j : Fin n, (ε / ((n : ℝ) + 1)) ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have : |b j - a j| ≤ ε / ((n : ℝ) + 1) := by
      have := dist_le_pi_dist b a j
      rw [Real.dist_eq] at this
      exact this.trans hb.le
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  have h3 : ∑ _j : Fin n, (ε / ((n : ℝ) + 1)) ^ 2 < ε ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hε]
  rw [Real.dist_eq]
  have := lt_of_le_of_lt (h1.trans (key.trans h2)) h3
  exact abs_lt_of_sq_lt_sq this hε.le

lemma continuous_sortMap : Continuous (sortMap (n := n) j0) := by
  refine continuous_pi fun p => ?_
  by_cases hp : p.2 = j0
  · have : (fun x => sortMap j0 x p) =
        (fun a : Fin n → ℝ => a (Tuple.sort a p.1)) ∘ firstCoords j0 := by
      funext x; simp [sortMap_apply, liftPerm_apply, hp, firstCoords, sortPerm]
    rw [this]
    exact (continuous_sorted p.1).comp (continuous_pi fun i => continuous_apply _)
  · have : (fun x => sortMap j0 x p) = fun x => x p := by
      funext x; simp [sortMap_apply, liftPerm_apply, hp]
    rw [this]; exact continuous_apply _

lemma measurableSet_sortPerm_eq (τ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n × Fin d → ℝ | sortPerm j0 x = τ} := by
  have : {x : Fin n × Fin d → ℝ | sortPerm j0 x = τ} =
      {x | (∀ a b, a ≤ b → x (τ a, j0) ≤ x (τ b, j0)) ∧
        ∀ i j, i < j → x (τ i, j0) = x (τ j, j0) → τ i < τ j} := by
    ext x
    simp only [mem_ofPred_eq, sortPerm, eq_comm (a := Tuple.sort _), Tuple.eq_sort_iff]
    rfl
  rw [this]
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · refine Measurable.forall fun a => Measurable.forall fun b => Measurable.imp measurable_const ?_
    exact measurableSet_setOfPred.1 (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
  · refine Measurable.forall fun a => Measurable.forall fun b =>
      Measurable.imp measurable_const (Measurable.imp ?_ measurable_const)
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))

/-- A function of `(sortPerm x, x)` that is measurable for each fixed permutation is measurable. -/
lemma measurable_of_sortPerm {β : Type*} [MeasurableSpace β]
    {G : Equiv.Perm (Fin n) → (Fin n × Fin d → ℝ) → β} (hG : ∀ τ, Measurable (G τ)) :
    Measurable fun x => G (sortPerm j0 x) x := by
  intro s hs
  have : (fun x => G (sortPerm j0 x) x) ⁻¹' s =
      ⋃ τ, {x | sortPerm j0 x = τ} ∩ G τ ⁻¹' s := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun τ => (measurableSet_sortPerm_eq j0 τ).inter (hG τ hs)

/-- Off the other particles' first coordinates, the sorting permutation is locally constant
along a coordinate line. -/
lemma sortPerm_update_eventually (y : Fin n × Fin d → ℝ) (p : Fin n × Fin d) (r : ℝ)
    (hr : ∀ k, k ≠ p.1 → y (k, j0) ≠ r) :
    ∀ᶠ r' in 𝓝 r, sortPerm j0 (update y p r') = sortPerm j0 (update y p r) := by
  by_cases hp : p.2 = j0
  · obtain ⟨i, j⟩ := p
    simp only at hp; subst hp
    have hfc : ∀ s, firstCoords j (update y (i, j) s) = update (firstCoords j y) i s := by
      intro s; funext k
      by_cases hk : k = i
      · subst hk; simp [firstCoords]
      · simp [firstCoords, hk]
    have hloc : ∀ k, k ≠ i → ∀ᶠ r' in 𝓝 r,
        (r' ≤ y (k, j) ↔ r ≤ y (k, j)) ∧ (y (k, j) ≤ r' ↔ y (k, j) ≤ r) := by
      intro k hk
      rcases lt_or_gt_of_ne (hr k hk).symm with h | h
      · filter_upwards [eventually_lt_nhds h] with r' hr'
        exact ⟨⟨fun _ => h.le, fun _ => hr'.le⟩,
          ⟨fun h' => absurd h' (not_le.2 hr'), fun h' => absurd h' (not_le.2 h)⟩⟩
      · filter_upwards [eventually_gt_nhds h] with r' hr'
        exact ⟨⟨fun h' => absurd h' (not_le.2 hr'), fun h' => absurd h' (not_le.2 h)⟩,
          ⟨fun _ => h.le, fun _ => hr'.le⟩⟩
    have hall : ∀ᶠ r' in 𝓝 r, ∀ k, k ≠ i →
        (r' ≤ y (k, j) ↔ r ≤ y (k, j)) ∧ (y (k, j) ≤ r' ↔ y (k, j) ≤ r) := by
      rw [eventually_all]; intro k
      by_cases hk : k = i
      · exact Eventually.of_forall fun _ h => absurd hk h
      · filter_upwards [hloc k hk] with r' h _ using h
    filter_upwards [hall] with r' hr'
    unfold sortPerm
    rw [hfc, hfc]
    refine sort_eq_of_le_iff fun a b => ?_
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; simp
    · subst ha; simp only [update_self, update_of_ne hb]
      exact (hr' b hb).1
    · subst hb; simp only [update_self, update_of_ne ha]
      exact (hr' a ha).2
    · simp [update_of_ne ha, update_of_ne hb]
  · have : ∀ s, firstCoords j0 (update y p s) = firstCoords j0 y := by
      intro s; funext k
      have : (k, j0) ≠ p := fun h => hp (by rw [← h])
      simp [firstCoords, update_of_ne this]
    exact Eventually.of_forall fun r' => by simp only [sortPerm, this]

end RieszPoincare.Providers.Chamber
