module

public import Mathlib.Data.Real.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Choice of the regularity exponent `t` (`sec:pair#exponent-t`, manuscript L493–L498)

With `u = (d+s)/2`: if `b₃ ≠ 0` (and `0 ≤ α ≤ 1`, `s + 1 - α < d`) choose
`max{u, s+1-α} < t < d`; if `b₃ = 0` choose `u < t < d`.  Then `ξ = 2 + s - t ∈ (0,2)`
and `s < t` (so the displayed powers `s`, `s+1-α` are below `t`).
-/

namespace RieszPoincare.Providers.TorusPair

/-- **sec:pair#exponent-t** (case `b₃ ≠ 0`): a witness `t` with
`max{(d+s)/2, s+1-α} < t < d` and `ξ = 2+s-t ∈ (0,2)`, `s < t`. -/
theorem exponent_t (d s α : ℝ) (hs : d - 2 < s) (hsd : s < d) (hα : s + 1 - α < d) :
    ∃ t : ℝ, max ((d + s) / 2) (s + 1 - α) < t ∧ t < d ∧ s < t ∧
      0 < 2 + s - t ∧ 2 + s - t < 2 := by
  set m := max ((d + s) / 2) (s + 1 - α)
  have hm : m < d := max_lt (by linarith) hα
  have hsm : s < m := lt_max_of_lt_left (by linarith)
  refine ⟨(m + d) / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **sec:pair#exponent-t** (case `b₃ = 0`): a witness `t` with `(d+s)/2 < t < d` and
`ξ = 2+s-t ∈ (0,2)`, `s < t`. -/
theorem exponent_t_of_b3_zero (d s : ℝ) (hs : d - 2 < s) (hsd : s < d) :
    ∃ t : ℝ, (d + s) / 2 < t ∧ t < d ∧ s < t ∧ 0 < 2 + s - t ∧ 2 + s - t < 2 :=
  ⟨(3 * d + s) / 4, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end RieszPoincare.Providers.TorusPair
