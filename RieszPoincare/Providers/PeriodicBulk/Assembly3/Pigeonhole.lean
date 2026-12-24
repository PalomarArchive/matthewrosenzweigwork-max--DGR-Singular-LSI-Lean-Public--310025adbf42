module

/-
The empty annulus (App. A, L4825–L4829):

> For each oriented cell pair take cubes `Q_j` of side `4·3^j l` about the center of `C`. Both
> cells lie in `Q_0`, and all cubes up to `j = m_*+1` lie in the `h_N`-ball about the center. By
> `eq:periodic-bulk-field`, there is a first `j ≤ m_*` such that `3Q_j ∖ Q_j` contains no site
> of `Y`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `exists_empty_annulus`: for an increasing family of sets `Q_0 ⊆ Q_1 ⊆ …` and `n` sites of
  which at most `m` lie in `Q_{m+1}`, some annulus `Q_{j+1} ∖ Q_j`, `j ≤ m`, contains no site;
* `exists_empty_annulus_torus`: the same for the open sup-norm cubes `‖x - c‖ < 3^j r` of `𝕋^d`
  (side `2·3^j r`; `3Q_j = Q_{j+1}`);
* `exists_empty_annulus_adm`: with the count of `eq:periodic-bulk-field`
  (`periodic_bulk_field_count`): for an occupation-admissible `Y` and `3^{m_*+1} r ≤ h_N`,
  `m_* = 9^d max(M, ⌈K 2^u⌉)`, there is `j ≤ m_*` with an empty annulus.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.Field

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open Finset

/-- **Pigeonhole for nested sets**: `m + 1` disjoint annuli `Q_{j+1} ∖ Q_j` inside `Q_{m+1}`,
which contains at most `m` sites, cannot all be occupied. -/
theorem exists_empty_annulus {α : Type*} {n : ℕ} (Y : Fin n → α) (Q : ℕ → Set α)
    (hmono : ∀ j, Q j ⊆ Q (j + 1)) (m : ℕ) [DecidablePred fun l => Y l ∈ Q (m + 1)]
    (hcount : (univ.filter fun l => Y l ∈ Q (m + 1)).card ≤ m) :
    ∃ j ≤ m, ∀ l, Y l ∈ Q (j + 1) → Y l ∈ Q j := by
  classical
  have hmon : Monotone Q := monotone_nat_of_le_succ hmono
  by_contra hcon
  push Not at hcon
  have hex : ∀ j : Fin (m + 1), ∃ l, Y l ∈ Q (j + 1) ∧ Y l ∉ Q j :=
    fun j => hcon j (Nat.lt_succ_iff.1 j.2)
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    intro j j' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hφ j
      have h2 := hφ j'
      rw [h] at h1
      exact h2.2 (hmon (Nat.succ_le_of_lt hlt) h1.1)
    · have h1 := hφ j
      have h2 := hφ j'
      rw [h] at h1
      exact h1.2 (hmon (Nat.succ_le_of_lt hlt) h2.1)
  have hsub : univ.image φ ⊆ univ.filter fun l => Y l ∈ Q (m + 1) := by
    intro l hl
    obtain ⟨j, -, rfl⟩ := mem_image.1 hl
    exact mem_filter.2 ⟨mem_univ _, hmon (Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)) (hφ j).1⟩
  have := (card_le_card hsub).trans hcount
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
  omega

variable {d : ℕ}

/-- **Empty annulus on the torus**: for the open sup-norm cubes `Q_j = {‖x - c‖ < 3^j r}`. -/
theorem exists_empty_annulus_torus {n : ℕ} (Y : Fin n → UnitAddTorus (Fin d))
    (c : UnitAddTorus (Fin d)) {r : ℝ} (hr : 0 ≤ r) (m : ℕ)
    (hcount : (univ.filter fun l => ‖Y l - c‖ < 3 ^ (m + 1) * r).card ≤ m) :
    ∃ j ≤ m, ∀ l, ‖Y l - c‖ < 3 ^ (j + 1) * r → ‖Y l - c‖ < 3 ^ j * r := by
  refine exists_empty_annulus Y (fun j => {x | ‖x - c‖ < 3 ^ j * r}) (fun j x hx => ?_) m hcount
  change ‖x - c‖ < 3 ^ (j + 1) * r
  change ‖x - c‖ < 3 ^ j * r at hx
  calc ‖x - c‖ < 3 ^ j * r := hx
    _ ≤ 3 ^ (j + 1) * r := by
      gcongr
      · norm_num
      · omega

/-- **Empty annulus under the occupation limits** (L4825–L4829): for admissible `Y` and
`3^{m_*+1} r ≤ h_N = 2^{-J}`, `m_* = 9^d max(M, ⌈K 2^u⌉)`, some `j ≤ m_*` has
`3Q_j ∖ Q_j` free of sites. -/
theorem exists_empty_annulus_adm {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K)
    {M N : ℕ} (hN : 0 < N) {J : ℕ} (hJ : ((2 : ℝ) ^ J)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s)))
    {n : ℕ} {Y : Fin n → UnitAddTorus (Fin d)}
    (hY : torusAdm d J K M N u n Y) (c : UnitAddTorus (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (hrJ : 3 ^ (9 ^ d * max M ⌈K * 2 ^ u⌉₊ + 1) * r ≤ ((2 : ℝ) ^ J)⁻¹) :
    ∃ j ≤ 9 ^ d * max M ⌈K * 2 ^ u⌉₊,
      ∀ l, ‖Y l - c‖ < 3 ^ (j + 1) * r → ‖Y l - c‖ < 3 ^ j * r := by
  refine exists_empty_annulus_torus Y c hr _ ?_
  refine le_trans (card_le_card fun l hl => ?_)
    (Assembly2.periodic_bulk_field_count hs hsu hK hN hJ hY c)
  simp only [mem_filter, mem_univ, true_and] at hl ⊢
  exact hl.trans_le hrJ

end RieszPoincare.Providers.PeriodicBulk.Assembly3
