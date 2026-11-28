import RieszPoincare.Providers.WholeMicro.Widths

set_option autoImplicit false

/-!
# Scalar bookkeeping for `MicroLevelStep` (L3238–L3317)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

Elementary real inequalities used in the assembly of `microLevel`:
* `winRad_le`: the window radius is `≤ C_T J` (L3238–L3239);
* `lam_le`: `λ n^{2s+4} ≤ w^s` from `m_ℓ^{2s+4}/(N ℓ^s)` small (L3276–L3278);
* `mBef_le`: `m_ℓ ×` (one-label field oscillation) `≤ C (2 + M) m_ℓ^{2s+4}/(N ℓ^s)`
  (L3270–L3273);
* `mBv_le`: `m_ℓ ×` (one-body oscillation) `≤ C J m_ℓ ℓ` (L3274–L3275).
-/

open Real

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.WholeRmeso

lemma winRad_le (d : ℕ) {u a : ℝ} (T : ℝ) (hu : 0 ≤ u) (ha : 0 < a) (j : ℕ) :
    |winRad d u a T j| + 1 ≤ (|T| + Real.sqrt d + u / a + 2) * JJ j := by
  have hua : 0 ≤ u / a := div_nonneg hu ha.le
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl0 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hX0 : 0 ≤ u / a * (j * Real.log 2) := mul_nonneg hua (mul_nonneg hj hl0)
  have hX1 : u / a * (j * Real.log 2) ≤ u / a * j :=
    mul_le_mul_of_nonneg_left (by nlinarith) hua
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have h1 : |winRad d u a T j| ≤ |T| + Real.sqrt d + u / a * j + 1 := by
    unfold winRad
    rw [abs_le]
    constructor
    · linarith [neg_abs_le T]
    · linarith [le_abs_self T]
  have e : (|T| + Real.sqrt d + u / a + 2) * JJ j =
      |T| + Real.sqrt d + u / a + 2 + (|T| + Real.sqrt d + 2) * j + u / a * j := by
    rw [JJ]; ring
  have h2 : 0 ≤ (|T| + Real.sqrt d + 2) * j := mul_nonneg (by positivity) hj
  rw [e]; linarith

lemma lam_le {b β B' N C₁ m ℓ w s n : ℝ} (hb : 0 < b) (hβ : 0 ≤ β) (hβB : β ≤ B')
    (hN : 0 < N) (hC₁ : 0 ≤ C₁) (hm : 1 ≤ m) (hℓ : 0 < ℓ) (hw : ℓ ≤ w) (hs : 0 < s)
    (hn0 : 0 ≤ n) (hn : n ≤ C₁ * m)
    (hQ : b * B' * C₁ ^ (2 * s + 4) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) ≤ 1) :
    b * β / N * n ^ (2 * s + 4) ≤ w ^ s := by
  have hm0 : 0 ≤ m := by linarith
  have hB' : 0 ≤ B' := hβ.trans hβB
  have h1 : n ^ (2 * s + 4) ≤ C₁ ^ (2 * s + 4) * m ^ (2 * s + 4) := by
    rw [← Real.mul_rpow hC₁ hm0]
    exact Real.rpow_le_rpow hn0 hn (by linarith)
  have h2 : b * β / N ≤ b * B' / N := by
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_left hβB hb.le
  have hℓs : 0 < ℓ ^ s := Real.rpow_pos_of_pos hℓ s
  have e : b * B' / N * (C₁ ^ (2 * s + 4) * m ^ (2 * s + 4)) =
      b * B' * C₁ ^ (2 * s + 4) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) * ℓ ^ s := by
    field_simp
  have hC0 : 0 ≤ C₁ ^ (2 * s + 4) * m ^ (2 * s + 4) :=
    mul_nonneg (Real.rpow_nonneg hC₁ _) (Real.rpow_nonneg hm0 _)
  calc b * β / N * n ^ (2 * s + 4)
      ≤ b * B' / N * (C₁ ^ (2 * s + 4) * m ^ (2 * s + 4)) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg hn0 _) (div_nonneg (mul_nonneg hb.le hB') hN.le)
    _ = b * B' * C₁ ^ (2 * s + 4) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) * ℓ ^ s := e
    _ ≤ 1 * ℓ ^ s := mul_le_mul_of_nonneg_right hQ hℓs.le
    _ ≤ w ^ s := by rw [one_mul]; exact Real.rpow_le_rpow hℓ.le hw hs.le

lemma mBef_le {N m ℓ s u Cef : ℝ} (M : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hℓ : 0 < ℓ)
    (hs : 0 < s) (hCef : 0 ≤ Cef) (hmu : N * ℓ ^ u ≤ m) :
    m * (Cef * (m ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s)) ≤
      Cef * (2 + M) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) := by
  have hm0 : 0 < m := by linarith
  have hNℓ : 0 < N * ℓ ^ s := mul_pos hN (Real.rpow_pos_of_pos hℓ s)
  set Q := m ^ (2 * s + 4) / (N * ℓ ^ s) with hQ
  have hQle : ∀ q : ℝ, q ≤ 2 * s + 4 → m ^ q / (N * ℓ ^ s) ≤ Q := fun q hq =>
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hm hq) hNℓ.le
  have a1 : m * m ^ (s + 1) / (N * ℓ ^ s) ≤ Q := by
    have e : m * m ^ (s + 1) = m ^ (s + 1 + 1) := by
      rw [Real.rpow_add_one hm0.ne' (s + 1), mul_comm]
    rw [e]; exact hQle _ (by linarith)
  have a2 : m / (N * ℓ ^ s) ≤ Q := by
    have := hQle 1 (by linarith); rwa [Real.rpow_one] at this
  have a3 : m * ℓ ^ (u - s) ≤ Q := by
    have h1 : ℓ ^ (u - s) = N * ℓ ^ u / (N * ℓ ^ s) := by
      rw [Real.rpow_sub hℓ]; field_simp
    have h3 : m ^ (2 : ℝ) / (N * ℓ ^ s) ≤ Q := hQle 2 (by linarith)
    rw [Real.rpow_two] at h3
    rw [h1, mul_div_assoc']
    refine le_trans ?_ h3
    apply div_le_div_of_nonneg_right _ hNℓ.le
    rw [sq]; exact mul_le_mul_of_nonneg_left hmu hm0.le
  have e : m * (Cef * (m ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s)) =
      Cef * (m * m ^ (s + 1) / (N * ℓ ^ s)) + Cef * M * (m / (N * ℓ ^ s)) +
        Cef * (m * ℓ ^ (u - s)) := by
    field_simp
  rw [e]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have b1 := mul_le_mul_of_nonneg_left a1 hCef
  have b2 := mul_le_mul_of_nonneg_left a2 (mul_nonneg hCef hM0)
  have b3 := mul_le_mul_of_nonneg_left a3 hCef
  have e2 : Cef * (2 + M) * Q = Cef * Q + Cef * M * Q + Cef * Q := by ring
  rw [e2]; linarith

lemma mBv_le {Lam cn R Cw J w ℓ m sd : ℝ} (hLam : 0 ≤ Lam) (hsd : 0 ≤ sd) (hcn0 : 0 ≤ cn) (hcn : cn ≤ sd * (R + 3))
    (hR : R ≤ Cw * J) (hJ : 1 ≤ J) (hw0 : 0 ≤ w) (hw : w ≤ 4 * ℓ) (hℓ1 : ℓ ≤ 1) (hm : 0 ≤ m) :
    m * (Lam * (1 + cn + sd * (w / 2)) * (2 * sd * (w / 2))) ≤
      Lam * (1 + sd * (Cw + 5)) * (4 * sd) * (J * (m * ℓ)) := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have h1 : 1 + cn + sd * (w / 2) ≤ (1 + sd * (Cw + 5)) * J := by
    have a : sd * (w / 2) ≤ sd * 2 := mul_le_mul_of_nonneg_left (by linarith) hsd
    have b : sd * (R + 3) ≤ sd * (Cw * J + 3 * J) := mul_le_mul_of_nonneg_left (by linarith) hsd
    have e : (1 + sd * (Cw + 5)) * J = J + sd * (Cw * J + 3 * J) + 2 * sd * J := by ring
    have c : sd * 2 ≤ 2 * sd * J := by nlinarith
    rw [e]; linarith
  have h2 : 2 * sd * (w / 2) ≤ 4 * sd * ℓ := by nlinarith
  have hA : 0 ≤ 1 + cn + sd * (w / 2) := by
    have := mul_nonneg hsd (div_nonneg hw0 (by norm_num : (0 : ℝ) ≤ 2)); linarith
  calc m * (Lam * (1 + cn + sd * (w / 2)) * (2 * sd * (w / 2)))
      = m * Lam * ((1 + cn + sd * (w / 2)) * (2 * sd * (w / 2))) := by ring
    _ ≤ m * Lam * ((1 + sd * (Cw + 5)) * J * (4 * sd * ℓ)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm hLam)
        exact mul_le_mul h1 h2 (by positivity) (by have := mul_nonneg hsd hℓ0; have := one_le_JJ 0; nlinarith)
    _ = _ := by ring

end RieszPoincare.Providers.WholeMicroLevel
