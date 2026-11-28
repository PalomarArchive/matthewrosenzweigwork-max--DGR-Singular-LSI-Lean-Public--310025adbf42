import RieszPoincare.Providers.WholeRmesoDrift.Assembly

set_option autoImplicit false

/-!
# Gain-retaining pair bound and bounded-gradient one-body bound (ingredients of C1)

* `Fo_add` — the one-sided pair majorant `Fo` of `WholeRmesoDrift/Drift2.lean` is additive in its
  three constants.
* `pair_pointwise_gain` — **gain-retaining pointwise pair bound** (source L3061–L3066, L3622):
  `∇G(x−y)·(W_x − W_y) + b₀ r^{2−ξ} pairLoc(x,y) + 1_{ρ ≤ c₀/λ} b₀ r^{2−ξ} (c₁/2) χ_x ρ^{−t}
     ≤ Fo(x,y) + Fo(y,x)`
  when `s C_W 17^{d/2} ≤ (b₀/2) c₁`: half of the `eq:Rlocalpair` gain absorbs the first-order
  pair term, the other half is kept.  Proof by two applications of the integrated
  `WholeRmesoDrift.pair_pointwise` with `b₀/2` (the second with the zero field), plus
  `eq:Rlocalpair` on close pairs; no copied code.
* `well_first_le_cc`, `one_body_gain` — copy-adaptations of `WholeRmesoDrift.well_first_le` and
  of the first-order and divergence parts of `WholeRmesoDrift.one_body_le`
  (source `WholeRmesoDrift/Drift1.lean`, sha256
  `cc1f15c572b29776201ef99f4fcf74d5f46cf6785f65fd095e6e627348640c78`, and
  `WholeRmesoDrift/Assembly.lean`, sha256
  `42f4c253fcfa9c95e6401b32914f8747e38e5d5c2c283d9bb18526d0b560c024`).  Substitutions:
  `RlocalWell Λ V` (`|∇V(x)| ≤ Λ⟨x⟩`, `⟨x⟩ ≤ 1 + |c| + R_x`) ↦ the hypothesis
  `|∇V(x)| ≤ Λ(cc + R_x)` with a free `cc ≥ 1` (so `cc = 1` for a bounded gradient);
  `1 + ‖c‖` ↦ `cc`; the second-order confinement term `a(χΔV + h∇h·∇V)` is removed from the
  one-body bound (it is an explicit output of C1).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.BPDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan
open RieszPoincare.Providers.WholeRmesoDrift

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma Fo_add (M1 M2 M3 M1' M2' M3' K s : ℝ) (j : ℕ) (c x y : E n) :
    Fo M1 M2 M3 K s j c x y + Fo M1' M2' M3' K s j c x y =
      Fo (M1 + M1') (M2 + M2') (M3 + M3') K s j c x y := by
  unfold Fo
  split_ifs <;> ring

lemma fieldProps_zero (j : ℕ) (c : E n) : FieldProps 0 j c (fun _ : E n => (0 : E n)) :=
  ⟨contDiff_const, fun x => by simp, fun x => by simp⟩

/-- **Gain-retaining pointwise pair bound.** -/
lemma pair_pointwise_gain {s ξ c₀ c₁ Cp CW b₀ K : ℝ} (hs : 0 < s) (hξ0 : 0 < ξ) (hξ2 : ξ < 2)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hc₁ : 0 < c₁) (hCp : 0 ≤ Cp) (hb₀ : 0 < b₀) (hK : 1 ≤ K)
    (hRP : ∀ (lam : ℝ) (j : ℕ) (c x y : E n), 1 / side j ≤ lam → x ≠ y → ‖x - y‖ ≤ c₀ / lam →
      pairLoc n ξ s lam j c x y ≤ -(c₁ * chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ))))
    (hPB : ∀ (lam : ℝ) (j : ℕ) (c x y : E n), 0 < lam → x ≠ y →
      |pairLoc n ξ s lam j c x y| ≤ Cp * lam ^ (-ξ) * (chiP j c x + chiP j c y) *
        (‖x - y‖ ^ (-s - 2) + ‖x - y‖ ^ (-s - 1) / side j))
    (hb₀c : s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ b₀ / 2 * c₁)
    {j : ℕ} {c : E n} {W : (E n) → E n} (hW : FieldProps CW j c W) {x y : E n} (hxy : x ≠ y) :
    fderiv ℝ (fun z : E n => ‖z‖ ^ (-s)) (x - y) (W x - W y) +
        b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y +
        (if ‖x - y‖ ≤ c₀ / (K / side j) then
          b₀ * side j ^ (2 - ξ) * (c₁ / 2) * (chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ))) else 0) ≤
      Fo ((s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)) +
            (s * 0 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)))
          (2 * (b₀ / 2) * Cp + 2 * (b₀ / 2) * Cp)
          (s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + s * 0 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
          K s j c x y +
        Fo ((s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)) +
            (s * 0 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)))
          (2 * (b₀ / 2) * Cp + 2 * (b₀ / 2) * Cp)
          (s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + s * 0 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
          K s j c y x := by
  have hb2 : 0 < b₀ / 2 := by positivity
  have hCW := fieldProps_CW_nonneg hW
  have he17 : 0 ≤ (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  -- the two halves
  have hA := pair_pointwise hs hξ0 hξ2 hc₀ hc₀1 hc₁ hCp hb2 hK hRP hPB hb₀c hW hxy
  have hB := pair_pointwise hs hξ0 hξ2 hc₀ hc₀1 hc₁ hCp hb2 hK hRP hPB
    (by simp only [mul_zero, zero_mul]; positivity) (fieldProps_zero j c) hxy
  simp only [sub_self, map_zero, zero_add] at hB
  rw [← Fo_add, ← Fo_add]
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hM1B : 0 ≤ (s * 0 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) + 2 * (b₀ / 2) * Cp) *
      c₀ ^ (-(s + 2)) := by
    simp only [mul_zero, zero_mul, zero_add]; positivity
  have hM2B : 0 ≤ 2 * (b₀ / 2) * Cp := by positivity
  have hM3B : 0 ≤ s * 0 * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by simp
  have hFoB1 := Fo_nonneg hM1B hM2B hM3B hK0 (s := s) j c x y
  have hFoB2 := Fo_nonneg hM1B hM2B hM3B hK0 (s := s) j c y x
  have hr := side_pos j
  have hρ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  split_ifs with hclose
  · -- close pair: the second half of the pair term is the kept gain
    have hlam : 1 / side j ≤ K / side j := div_le_div_of_nonneg_right hK hr.le
    have h2 := hRP (K / side j) j c x y hlam hxy hclose
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ b₀ / 2 * side j ^ (2 - ξ))
    have e : b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y =
        b₀ / 2 * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y +
          b₀ / 2 * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y := by ring
    have e2 : b₀ / 2 * side j ^ (2 - ξ) * -(c₁ * chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ))) =
        -(b₀ * side j ^ (2 - ξ) * (c₁ / 2) * (chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ)))) := by ring
    rw [e2] at h3
    linarith
  · have e : b₀ * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y =
        b₀ / 2 * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y +
          b₀ / 2 * side j ^ (2 - ξ) * pairLoc n ξ s (K / side j) j c x y := by ring
    linarith

/-- First-order confinement term for `|∇V(x)| ≤ Λ(cc + R_x)` (copy-adapted `well_first_le`). -/
lemma well_first_le_cc {Lam cc : ℝ} {V : OneParticle (n + 1) → ℝ} (hLam : 0 ≤ Lam)
    (hcc : 1 ≤ cc) {CW : ℝ} {j : ℕ} {c : E n} {W : (E n) → E n} (hW : FieldProps CW j c W)
    (hgrad : ∀ x, ‖gradient V x‖ ≤ Lam * (cc + RX j c x)) (x : E n) :
    fderiv ℝ V x (W x) ≤ Lam * CW * cc * (chiP j c x * RX j c x) +
      Lam * CW * cc * (chiP j c x * RX j c x ^ 2) := by
  have hCW := fieldProps_CW_nonneg hW
  have hR := RX_pos j c x
  have hχ := chiP_nonneg j c x
  rw [← inner_gradient_eq_fderiv]
  refine (real_inner_le_norm _ _).trans ?_
  have h1 := hgrad x
  have h2 := hW.2.1 x
  calc ‖gradient V x‖ * ‖W x‖ ≤ (Lam * (cc + RX j c x)) * (CW * RX j c x * chiP j c x) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Lam * CW * cc * (chiP j c x * RX j c x) +
          Lam * CW * (chiP j c x * RX j c x ^ 2) := by ring
    _ ≤ _ := by
        have h0 : 0 ≤ Lam * CW * (chiP j c x * RX j c x ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_left hcc h0
        nlinarith

/-- One-body first-order and divergence terms (copy-adapted from `one_body_le`; the
second-order confinement term is not included). -/
lemma one_body_gain {ξ Lam CW Ca b₀ K cc : ℝ} (hLam : 0 ≤ Lam) (hb₀ : 0 ≤ b₀) (hK1 : 1 ≤ K)
    (hcc : 1 ≤ cc) {V : OneParticle (n + 1) → ℝ} {j : ℕ} {c : E n} {W : (E n) → E n}
    (hW : FieldProps CW j c W) (hgrad : ∀ x, ‖gradient V x‖ ≤ Lam * (cc + RX j c x))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ Ca * (K / side j) ^ (-ξ)) (y : E n) :
    fderiv ℝ V y (W y) -
      b₀ * side j ^ (2 - ξ) * (a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single q 1)) ≤
      Lam * CW * cc * (chiP j c y * RX j c y) + Lam * CW * cc * (chiP j c y * RX j c y ^ 2) +
        b₀ * Ca * ((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) * K ^ (-ξ) * chiP j c y := by
  set D : ℝ := ((n + 1 : ℕ) : ℝ)
  have hr := side_pos j
  have hK0 : 0 < K := by linarith
  set χ := chiP j c y
  have hrl : side j ^ (2 - ξ) * (K / side j) ^ (-ξ) = side j ^ 2 * K ^ (-ξ) := by
    rw [side_rpow_lam j hK0, Real.rpow_two]
  have hbr : 0 ≤ b₀ * side j ^ (2 - ξ) := by positivity
  have t1 := well_first_le_cc hLam hcc hW hgrad y
  -- divergence (copied from `one_body_le`)
  have t3 := neg_div_le ha0 j c y
  have t3' : -(b₀ * side j ^ (2 - ξ) * (a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single q 1))) ≤
      b₀ * Ca * (D ^ 2 + D) * K ^ (-ξ) * χ := by
    have h1 := mul_le_mul_of_nonneg_left t3 hbr
    have s1 : b₀ * side j ^ (2 - ξ) * (a * (D ^ 2 + D) * χ / side j ^ 2) ≤
        b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) * ((D ^ 2 + D) * χ / side j ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hbr
      have h0 : 0 ≤ (D ^ 2 + D) * χ / side j ^ 2 := by
        have := chiP_nonneg j c y; positivity
      have e1 : a * (D ^ 2 + D) * χ / side j ^ 2 = a * ((D ^ 2 + D) * χ / side j ^ 2) := by ring
      rw [e1]; exact mul_le_mul_of_nonneg_right ha1 h0
    have s2 : b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) * ((D ^ 2 + D) * χ / side j ^ 2)) =
        b₀ * Ca * (D ^ 2 + D) * K ^ (-ξ) * χ := by
      have : b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) * ((D ^ 2 + D) * χ / side j ^ 2)) =
          b₀ * Ca * (D ^ 2 + D) * χ * (side j ^ (2 - ξ) * (K / side j) ^ (-ξ)) / side j ^ 2 := by
        ring
      rw [this, hrl]; field_simp
    have e0 : -(b₀ * side j ^ (2 - ξ) * (a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single q 1))) =
        b₀ * side j ^ (2 - ξ) * -(a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single q 1)) := by ring
    rw [e0]
    linarith
  linarith

end RieszPoincare.Providers.BPDrift
