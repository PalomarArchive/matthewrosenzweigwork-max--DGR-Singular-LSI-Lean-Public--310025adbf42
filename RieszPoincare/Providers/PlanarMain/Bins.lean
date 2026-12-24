module

public import RieszPoincare.Providers.PlanarMain.Defs
public import RieszPoincare.Providers.PeriodicBulk.TorusDiagonal

@[expose] public section

/-!
# Projected bins versus dyadic cells (`th:planar#count-to-escape`, L5151–L5156)

"If a dyadic `d`-cube of side `r` violates its occupation limit, all its particles lie in the
same projected bin." The dyadic cells of `prop:periodic-bulk` are half-open on the left
(`(n-1) r < t ≤ n r`, `TorusCells.lean`) while the bins `I_ℓ = [(ℓ-1) r, ℓ r)` of `lm:count` are
half-open on the right, so a level-`j` cell meets at most two bins of width `2^{-j}`:
`cellCount ≤ 2 n_*` (`cellCount_le_two_binMax`). This factor `2` is absorbed in the choice of
`K, M` in `Escape.lean`.
-/

set_option autoImplicit false

open MeasureTheory

namespace RieszPoincare.Providers.PlanarMain

open RieszPoincare.Providers.PeriodicBulk

lemma binIdx_nonneg (J : ℕ) (θ : UnitAddCircle) : 0 ≤ binIdx J θ := by
  unfold binIdx
  have h := (AddCircle.equivIco (1 : ℝ) 0 θ).2.1
  exact Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg J) h)

lemma binIdx_lt (J : ℕ) (hJ : 1 ≤ J) (θ : UnitAddCircle) : binIdx J θ < J := by
  unfold binIdx
  have h := (AddCircle.equivIco (1 : ℝ) 0 θ).2.2
  simp only [zero_add] at h
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [Int.floor_lt]
  push_cast
  calc (J : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) < J * 1 := by gcongr
    _ = J := mul_one _

/-- Every bin occupation (indexed in `ℤ`) is at most `n_*`. -/
lemma card_bin_le_binMax {d N : ℕ} (J : ℕ) (hJ : 1 ≤ J) (k₀ : Fin d) (X : Configuration d N)
    (z : ℤ) :
    (Finset.univ.filter fun i : Fin N => binIdx J (X i k₀) = z).card ≤ binMax J k₀ X := by
  by_cases hz : 0 ≤ z ∧ z < J
  · have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.1
    have hmem : z.toNat ∈ Finset.range J := by
      rw [Finset.mem_range]; omega
    have := Finset.le_sup (f := fun ℓ => binCount J k₀ X ℓ) hmem
    simp only [binCount, hzn] at this
    exact this
  · have : (Finset.univ.filter fun i : Fin N => binIdx J (X i k₀) = z) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact hz ⟨h ▸ binIdx_nonneg J _, h ▸ binIdx_lt J hJ _⟩
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

lemma binMax_le {d N : ℕ} (J : ℕ) (k₀ : Fin d) (X : Configuration d N) : binMax J k₀ X ≤ N := by
  unfold binMax
  refine Finset.sup_le fun ℓ _ => ?_
  unfold binCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma measurable_binMax {d N : ℕ} (J : ℕ) (k₀ : Fin d) :
    Measurable fun X : Configuration d N => (binMax J k₀ X : ℝ) := by
  have hb : Measurable fun θ : UnitAddCircle => binIdx J θ := by
    unfold binIdx
    exact (measurable_const.mul (measurable_subtype_coe.comp
      (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)).floor
  have hφ : Measurable fun X : Configuration d N => fun i : Fin N => binIdx J (X i k₀) :=
    measurable_pi_lambda _ fun i => hb.comp ((measurable_pi_apply k₀).comp (measurable_pi_apply i))
  have hψ : Measurable fun b : Fin N → ℤ =>
      (((Finset.range J).sup fun ℓ =>
        (Finset.univ.filter fun i : Fin N => b i = (ℓ : ℤ)).card : ℕ) : ℝ) :=
    measurable_of_countable _
  exact hψ.comp hφ

/-- The `[0,1)`-bin of a point versus its `(0,1]`-cell: `⌊2^j t⌋ ∈ {c - 1, c mod 2^j}`,
`c = ⌈2^j t'⌉`. -/
lemma binIdx_cases (j : ℕ) (θ : UnitAddCircle) :
    binIdx (2 ^ j) θ = circIdx j θ - 1 ∨
      binIdx (2 ^ j) θ = if circIdx j θ = 2 ^ j then 0 else circIdx j θ := by
  have hrep := (AddCircle.equivIoc (1 : ℝ) 0 θ).2
  simp only [zero_add] at hrep
  set t' : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ) with ht'
  have hθ : ((t' : ℝ) : UnitAddCircle) = θ := AddCircle.coe_equivIoc
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rcases hrep.2.lt_or_eq with hlt | heq
  · -- `t' < 1`: both representatives agree
    have hco : (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) = t' := by
      rw [← hθ]; exact AddCircle.equivIco_coe_of_mem ⟨hrep.1.le, by simpa using hlt⟩
    have hc : circIdx j θ = ⌈(2 : ℝ) ^ j * t'⌉ := rfl
    have hb : binIdx (2 ^ j) θ = ⌊(2 : ℝ) ^ j * t'⌋ := by
      simp only [binIdx, hco]; push_cast; rfl
    rw [hb, hc]
    set x : ℝ := (2 : ℝ) ^ j * t'
    have hx1 : x < 2 ^ j := by
      have : (2 : ℝ) ^ j * t' < 2 ^ j * 1 := by gcongr
      simpa [x] using this
    have hfl : ⌊x⌋ ≤ ⌈x⌉ := Int.floor_le_ceil x
    have hcl : ⌈x⌉ ≤ ⌊x⌋ + 1 := Int.ceil_le_floor_add_one x
    by_cases hfc : ⌊x⌋ = ⌈x⌉
    · right
      have hne : ⌈x⌉ ≠ 2 ^ j := by
        intro h
        have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
        rw [hfc, h] at h1
        push_cast at h1
        linarith
      rw [if_neg hne, hfc]
    · left; omega
  · -- `t' = 1`: the `[0,1)` representative is `0`
    have hco : (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) = 0 := by
      rw [← hθ, heq, show ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by
        simpa using AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)]
      exact AddCircle.equivIco_coe_of_mem ⟨le_rfl, by norm_num⟩
    have hc : circIdx j θ = 2 ^ j := by
      show ⌈(2 : ℝ) ^ j * t'⌉ = 2 ^ j
      rw [heq, mul_one]
      exact_mod_cast Int.ceil_natCast (2 ^ j)
    right
    rw [if_pos hc]
    simp only [binIdx, hco, mul_zero, Int.floor_zero]

/-- **A violated cell forces a crowded bin**: the occupation of a level-`j` dyadic cell is at
most `2 n_*` for bins of width `2^{-j}` in any coordinate `k₀`. -/
lemma cellCount_le_two_binMax {d N : ℕ} (j : ℕ) (k₀ : Fin d) (X : Configuration d N)
    (κ : Fin d → ℤ) :
    cellCount (torusIdx d) j X κ ≤ 2 * binMax (2 ^ j) k₀ X := by
  classical
  have hJ : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  set c := κ k₀
  set e : ℤ := if c = 2 ^ j then 0 else c
  have hcc : cellCount (torusIdx d) j X κ =
      (Finset.univ.filter fun l : Fin N => torusIdx d j (X l) = κ).card := by
    unfold cellCount
    rw [Finset.card_filter]
  rw [hcc]
  have hsub : (Finset.univ.filter fun l : Fin N => torusIdx d j (X l) = κ) ⊆
      (Finset.univ.filter fun i : Fin N => binIdx (2 ^ j) (X i k₀) = c - 1) ∪
        (Finset.univ.filter fun i : Fin N => binIdx (2 ^ j) (X i k₀) = e) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hcl : circIdx j (X l k₀) = c := by
      have := congrFun hl k₀
      simpa [torusIdx] using this
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := binIdx_cases j (X l k₀)
    rw [hcl] at this
    exact this
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ binMax (2 ^ j) k₀ X + binMax (2 ^ j) k₀ X := by
        gcongr
        · exact_mod_cast card_bin_le_binMax (2 ^ j) hJ k₀ X (c - 1)
        · exact_mod_cast card_bin_le_binMax (2 ^ j) hJ k₀ X e
    _ = 2 * binMax (2 ^ j) k₀ X := by ring

end RieszPoincare.Providers.PlanarMain
