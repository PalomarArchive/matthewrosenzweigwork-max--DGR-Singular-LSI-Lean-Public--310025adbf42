import Mathlib
set_option autoImplicit false

/-!
# Continuous midpoint-concave functions are concave

A continuous `g : ℝ → ℝ` with `g (t + h) + g (t - h) ≤ 2 g t` for all `t, h` is concave; the same
then holds on any real normed space by restriction to lines.
-/

open Set

namespace RieszPoincare.Providers.Well

/-- One-dimensional case: nonnegativity of `g - chord` on `[x, y]`. -/
theorem chord_le_of_midpoint {g : ℝ → ℝ} (hg : Continuous g)
    (hmid : ∀ t h, g (t + h) + g (t - h) ≤ 2 * g t) {x y : ℝ} (hxy : x < y) {z : ℝ}
    (hz : z ∈ Icc x y) :
    g x + (g y - g x) / (y - x) * (z - x) ≤ g z := by
  set k : ℝ → ℝ := fun t => g t - (g x + (g y - g x) / (y - x) * (t - x)) with hk
  have hkc : Continuous k := by rw [hk]; fun_prop
  have hkmid : ∀ t h, k (t + h) + k (t - h) ≤ 2 * k t := by
    intro t h; simp only [hk]; nlinarith [hmid t h]
  have hkx : k x = 0 := by simp [hk]
  have hky : k y = 0 := by
    have : y - x ≠ 0 := by linarith
    simp only [hk]; field_simp; ring
  by_contra hcon
  have hkz : k z < 0 := by simp only [hk]; linarith
  obtain ⟨c0, hc0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy.le)
    hkc.continuousOn
  set m := k c0
  have hm : m < 0 := lt_of_le_of_lt (hmin hz) hkz
  set S := Icc x y ∩ k ⁻¹' {m} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hkc)
  have hSne : S.Nonempty := ⟨c0, hc0, rfl⟩
  set c := sInf S
  have hcS : c ∈ S := hSc.sInf_mem hSne
  have hcm : k c = m := hcS.2
  have hcx : x < c := by
    rcases eq_or_lt_of_le hcS.1.1 with h | h
    · rw [← h, hkx] at hcm; linarith
    · exact h
  have hcy : c < y := by
    rcases eq_or_lt_of_le hcS.1.2 with h | h
    · rw [h, hky] at hcm; linarith
    · exact h
  set h := min (c - x) (y - c)
  have hh : 0 < h := lt_min (by linarith) (by linarith)
  have hh1 : h ≤ c - x := min_le_left _ _
  have hh2 : h ≤ y - c := min_le_right _ _
  have hplus : m ≤ k (c + h) := hmin ⟨by linarith, by linarith⟩
  have hminus : m < k (c - h) := by
    have hmem : c - h ∈ Icc x y := ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le (show m ≤ k (c - h) from hmin hmem) with heq | hlt
    · have : c - h ∈ S := ⟨hmem, heq.symm⟩
      have := csInf_le hSc.bddBelow this
      linarith
    · exact hlt
  have := hkmid c h
  linarith

theorem concaveOn_univ_of_midpoint_real {g : ℝ → ℝ} (hg : Continuous g)
    (hmid : ∀ t h, g (t + h) + g (t - h) ≤ 2 * g t) : ConcaveOn ℝ univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have hz : a * x + b * y ∈ Icc x y := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; constructor <;> nlinarith
    have := chord_le_of_midpoint hg hmid hxy hz
    have hb' : b = 1 - a := by linarith
    have hyx : (y - x) ≠ 0 := by linarith
    have : a * x + b * y - x = b * (y - x) := by rw [hb']; ring
    calc a * g x + b * g y = g x + (g y - g x) / (y - x) * (a * x + b * y - x) := by
          rw [this, hb']; field_simp; ring
      _ ≤ _ := by assumption
  · have : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
    rw [this, ← add_mul, hab, one_mul]
  · have hz : b * y + a * x ∈ Icc y x := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; constructor <;> nlinarith
    have := chord_le_of_midpoint hg hmid hxy hz
    have ha' : a = 1 - b := by linarith
    have hyx : (x - y) ≠ 0 := by linarith
    have hh : b * y + a * x - y = a * (x - y) := by rw [ha']; ring
    calc a * g x + b * g y = g y + (g x - g y) / (x - y) * (b * y + a * x - y) := by
          rw [hh, ha']; field_simp; ring
      _ ≤ g (b * y + a * x) := by assumption
      _ = g (a * x + b * y) := by rw [add_comm]

/-- Continuous midpoint-concave functions on a real normed space are concave. -/
theorem concaveOn_univ_of_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} (hW : Continuous W) (hmid : ∀ x h, W (x + h) + W (x - h) ≤ 2 * W x) :
    ConcaveOn ℝ univ W := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  set g : ℝ → ℝ := fun t => W (x + t • (y - x)) with hgdef
  have hgc : Continuous g := by rw [hgdef]; fun_prop
  have hgmid : ∀ t h, g (t + h) + g (t - h) ≤ 2 * g t := by
    intro t h
    have := hmid (x + t • (y - x)) (h • (y - x))
    simp only [hgdef, add_smul, sub_smul]
    convert this using 3 <;> abel
  have hconc := (concaveOn_univ_of_midpoint_real hgc hgmid).2 (mem_univ (0 : ℝ))
    (mem_univ (1 : ℝ)) ha hb hab
  simp only [hgdef, smul_eq_mul, zero_smul, add_zero, one_smul, add_sub_cancel, mul_zero,
    mul_one, zero_add] at hconc
  have hpt : x + b • (y - x) = a • x + b • y := by
    rw [show a = 1 - b by linarith, smul_sub, sub_smul, one_smul]; abel
  rw [hpt] at hconc
  simpa [smul_eq_mul] using hconc

end RieszPoincare.Providers.Well
