module

public import RieszPoincare.Providers.SmoothCase.Middle.Reduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

set_option autoImplicit false

/-!
# Final assembly of `eq:middle` (source L1293–L1305)

`MiddleIntegratedStmt` is the source's integrated occupation bound with the test-derivative costs
already substituted (nodes `eq:middle#integrated-occupation-bound` and
`eq:middle#test-derivative-costs`, L1251–L1292), for the concrete weights of `Select.lean`:

  `∑_Q E[f² w_Q n_Q] ≤ C[N r^d + m_r(r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u-s})]`
  `                  + C(r² √(m_r E) + r J³) + C(r √(m_r E) + J³) + C(r² m_r E + J⁶)`,

`K_j = J^m` with `m ξ > 2` (L1041).  `core_of_integrated` performs the final assembly of the
source (Young absorption, `r J³ ≤ J⁶`, `N r^d / m_r = r^{d-u} ≤ r^δ`, `K_j^{-ξ} ≤ J^{-2}`,
`B K_j^{s+2} r^{u-s} = B J^{m(s+2)} 2^{-jθ} ≤ C r^δ`), giving `MiddleCoreStmt`; with
`middle_of_core`, `middle_of_integrated : MiddleIntegratedStmt → MiddleStmt`.
-/

open MeasureTheory Finset Real Filter Topology

namespace RieszPoincare.Providers.SmoothCase.Middle

open RieszPoincare.Providers.SmoothCase

/-- **Residual of `eq:middle` in source form** (L1251–L1292 after substituting the
test-derivative costs).  Conditional interface; not proved here. -/
def MiddleIntegratedStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ mexp : ℕ, 2 < mexp * ξ ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
          SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
        ∀ f ∈ SmoothCore d N, ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1 →
        ∀ j : ℕ, j ≤ hLevel s N → (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ → ((2 : ℝ) ^ j)⁻¹ ≤ r₀ →
          ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wQ d ((d + s) / 2) j X κ' * nQ d j κ' X)
              ∂(smoothLaw d s a N β b) ≤
            C * ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ (d : ℝ) + mr N ((d + s) / 2) j *
                ((((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
                  ((1 + (j : ℝ)) ^ mexp) ^ (-ξ) +
                  B * ((1 + (j : ℝ)) ^ mexp) ^ (s + 2) * (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2 - s))) +
            C * ((((2 : ℝ) ^ j)⁻¹) ^ 2 *
                  √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
                ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3) +
            C * (((2 : ℝ) ^ j)⁻¹ *
                  √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
                (1 + (j : ℝ)) ^ 3) +
            C * ((((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N ((d + s) / 2) j *
                  energy f (smoothLaw d s a N β b) + (1 + (j : ℝ)) ^ 6)

/-- Polynomial times dyadic decay is bounded: `(1+j)^p 2^{-jb} ≤ C`. -/
theorem poly_mul_dyadic_bounded (p : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, (1 + (j : ℝ)) ^ p * (((2 : ℝ) ^ j)⁻¹) ^ b ≤ C := by
  set c := b * Real.log 2 with hc
  have hc0 : 0 < c := mul_pos hb (Real.log_pos (by norm_num))
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc0
  obtain ⟨X₀, hX₀⟩ := (eventually_atTop.1 (ht.eventually (ge_mem_nhds zero_lt_one)))
  set X₁ := max X₀ 1
  refine ⟨Real.exp c + X₁ ^ |p|, by positivity, fun j => ?_⟩
  have hx1 : (1 : ℝ) ≤ 1 + j := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hdy : (((2 : ℝ) ^ j)⁻¹) ^ b = Real.exp c * Real.exp (-c * (1 + j)) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow]
    congr 1; rw [hc]; ring
  have hdy1 : (((2 : ℝ) ^ j)⁻¹) ^ b ≤ 1 :=
    Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hb.le
  rcases le_or_gt X₀ (1 + j) with h | h
  · have := hX₀ (1 + j) h
    rw [hdy]
    have hE := Real.exp_pos c
    have hX : (0 : ℝ) ≤ X₁ ^ |p| := by positivity
    calc (1 + (j : ℝ)) ^ p * (Real.exp c * Real.exp (-c * (1 + j)))
        = Real.exp c * ((1 + (j : ℝ)) ^ p * Real.exp (-c * (1 + j))) := by ring
      _ ≤ Real.exp c * 1 := mul_le_mul_of_nonneg_left this hE.le
      _ ≤ _ := by linarith
  · have hle : (1 + (j : ℝ)) ^ p ≤ X₁ ^ |p| := by
      calc (1 + (j : ℝ)) ^ p ≤ (1 + (j : ℝ)) ^ |p| :=
            Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self p)
        _ ≤ X₁ ^ |p| :=
            Real.rpow_le_rpow (by positivity) (h.le.trans (le_max_left _ _)) (abs_nonneg p)
    have h0 : 0 ≤ (1 + (j : ℝ)) ^ p := by positivity
    calc (1 + (j : ℝ)) ^ p * (((2 : ℝ) ^ j)⁻¹) ^ b ≤ X₁ ^ |p| * 1 :=
          mul_le_mul hle hdy1 (by positivity) (by positivity)
      _ ≤ _ := by linarith [Real.exp_pos c]

lemma sqrt_le_self_add_one {x : ℝ} (hx : 0 ≤ x) : √x ≤ x + 1 := by
  have h := Real.sq_sqrt hx
  nlinarith [Real.sqrt_nonneg x, sq_nonneg (√x - 1)]

/-- The final elementary combination (pure arithmetic in the atoms). -/
lemma assembly_arith {C Cb m NR Rδ Kξ BK Bj J3 J6 r sq E : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (hRδ : 0 ≤ Rδ) (hBj : 0 ≤ Bj) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hE : 0 ≤ E) (hsq0 : 0 ≤ sq)
    (h1 : NR ≤ m * Rδ) (h2 : Kξ ≤ Bj) (h3 : BK ≤ Cb * Rδ) (hsq : r * sq ≤ m * r ^ 2 * E + 1)
    (hJ3 : J3 ≤ J6) (hJ1 : 1 ≤ J6) (hJ30 : 0 ≤ J3) :
    C * (NR + m * (Rδ + Kξ + BK)) + C * (r ^ 2 * sq + r * J3) + C * (r * sq + J3) +
        C * (r ^ 2 * m * E + J6) ≤
      (C * (6 + |Cb|)) * m * (Bj + Rδ + J6 / m + r ^ 2 * E) := by
  have hr2 : r ^ 2 * sq ≤ r * sq := by
    have : r ^ 2 ≤ r := by nlinarith
    exact mul_le_mul_of_nonneg_right this hsq0
  have hrJ : r * J3 ≤ J3 := by nlinarith
  have hJm : m * (J6 / m) = J6 := by field_simp
  have hBK : m * BK ≤ |Cb| * (m * Rδ) := by
    have : BK ≤ |Cb| * Rδ := h3.trans (mul_le_mul_of_nonneg_right (le_abs_self Cb) hRδ)
    nlinarith
  have hKξ : m * Kξ ≤ m * Bj := mul_le_mul_of_nonneg_left h2 hm.le
  have hinner : (NR + m * (Rδ + Kξ + BK)) + (r ^ 2 * sq + r * J3) + (r * sq + J3) +
      (r ^ 2 * m * E + J6) ≤ (6 + |Cb|) * m * (Bj + Rδ + J6 / m + r ^ 2 * E) := by
    have e : (6 + |Cb|) * m * (Bj + Rδ + J6 / m + r ^ 2 * E) =
        6 * (m * Bj) + 6 * (m * Rδ) + 6 * (m * (J6 / m)) + 6 * (m * r ^ 2 * E) +
          |Cb| * (m * Bj) + |Cb| * (m * Rδ) + |Cb| * (m * (J6 / m)) +
          |Cb| * (m * r ^ 2 * E) := by ring
    rw [e, hJm]
    have hA : 0 ≤ |Cb| * (m * Bj) := by positivity
    have hB : 0 ≤ |Cb| * J6 := by positivity
    have hD : 0 ≤ |Cb| * (m * r ^ 2 * E) := by positivity
    have hmB : 0 ≤ m * Bj := by positivity
    have hmR : 0 ≤ m * Rδ := by positivity
    have hmE : 0 ≤ m * r ^ 2 * E := by positivity
    nlinarith
  calc C * (NR + m * (Rδ + Kξ + BK)) + C * (r ^ 2 * sq + r * J3) + C * (r * sq + J3) +
        C * (r ^ 2 * m * E + J6)
      = C * ((NR + m * (Rδ + Kξ + BK)) + (r ^ 2 * sq + r * J3) + (r * sq + J3) +
          (r ^ 2 * m * E + J6)) := by ring
    _ ≤ C * ((6 + |Cb|) * m * (Bj + Rδ + J6 / m + r ^ 2 * E)) :=
        mul_le_mul_of_nonneg_left hinner hC
    _ = _ := by ring

/-- **Final assembly of `eq:middle`** (L1293–L1305): `MiddleIntegratedStmt → MiddleCoreStmt`. -/
theorem core_of_integrated (h : MiddleIntegratedStmt) : MiddleCoreStmt := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu
  obtain ⟨ξ, hξ, mexp, hmξ, r₀, hr₀, C, hC, hc⟩ := h d hd s a B L κ α hs hsd ha hL η hη hηu
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set u : ℝ := (d + s) / 2 with hudef
  set δ : ℝ := ((d : ℝ) - (d + s) / 2) / 2 with hδdef
  have hs0 : 0 < s := by linarith
  have hu : 0 < u := by rw [hudef]; linarith
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨Cp, hCp0, hCp⟩ := poly_mul_dyadic_bounded ((mexp : ℝ) * (s + 2)) hδ
  have hηu' : η * u ≤ 1 := by
    have h1 : η < 1 / u := hηu
    have := (lt_div_iff₀ hu).1 h1
    linarith
  refine ⟨r₀, hr₀, C * (6 + |B * Cp|), by positivity, ?_⟩
  intro N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hnorm j hj hrN hrr₀
  have hraw := hc N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hnorm j hj hrN hrr₀
  have hB0 : 0 ≤ B := hβ.trans hβB
  set P := smoothLaw d s a N β b
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hrdef
  set J : ℝ := 1 + (j : ℝ) with hJdef
  set m := mr N u j with hmdef
  set E := energy f P with hEdef
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hJ1 : 1 ≤ J := by rw [hJdef]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hm : 1 ≤ m := one_le_mr (by omega) hu hηu' hrN
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hE : 0 ≤ E := integral_nonneg fun X => by positivity
  -- `N r^d ≤ m_r r^δ`
  have h1 : (N : ℝ) * r ^ (d : ℝ) ≤ m * r ^ δ := by
    have hsplit : r ^ (d : ℝ) = r ^ u * r ^ ((d : ℝ) - u) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    have hle : r ^ ((d : ℝ) - u) ≤ r ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by rw [hδdef, hudef]; linarith)
    rw [hsplit, hmdef, mr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  -- `K_j^{-ξ} ≤ J^{-2}`
  have h2 : (J ^ mexp) ^ (-ξ) ≤ (J ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast_mul hJ0.le, ← Real.rpow_natCast J 2, ← Real.rpow_neg hJ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by push_cast; linarith)
  -- `B K_j^{s+2} r^{u-s} ≤ (B C_p) r^δ`
  have h3 : B * (J ^ mexp) ^ (s + 2) * r ^ (u - s) ≤ (B * Cp) * r ^ δ := by
    have hus : u - s = δ + δ := by rw [hudef, hδdef]; ring
    rw [hus, Real.rpow_add hr0, ← Real.rpow_natCast_mul hJ0.le]
    have := hCp j
    have hrδ : 0 ≤ r ^ δ := by positivity
    calc B * J ^ ((mexp : ℝ) * (s + 2)) * (r ^ δ * r ^ δ)
        = B * (J ^ ((mexp : ℝ) * (s + 2)) * r ^ δ) * r ^ δ := by ring
      _ ≤ B * Cp * r ^ δ := by gcongr
  -- Young
  have hsq : r * √(m * E) ≤ m * r ^ 2 * E + 1 := by
    have h := sqrt_le_self_add_one (x := m * r ^ 2 * E) (by positivity)
    have hrs : r * √(m * E) = √(m * r ^ 2 * E) := by
      rw [show m * r ^ 2 * E = r ^ 2 * (m * E) by ring, Real.sqrt_mul (sq_nonneg r) (m * E),
        Real.sqrt_sq hr0.le]
    rw [hrs]; exact h
  have hJ3 : J ^ 3 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
  have hJ6 : 1 ≤ J ^ 6 := one_le_pow₀ hJ1
  refine hraw.trans ?_
  have key := assembly_arith (C := C) (Cb := B * Cp) (m := m) (NR := (N : ℝ) * r ^ (d : ℝ))
    (Rδ := r ^ δ) (Kξ := (J ^ mexp) ^ (-ξ)) (BK := B * (J ^ mexp) ^ (s + 2) * r ^ (u - s))
    (Bj := (J ^ 2)⁻¹) (J3 := J ^ 3) (J6 := J ^ 6) (r := r) (sq := √(m * E)) (E := E)
    hC hm0 (by positivity) (by positivity) hr0.le hr1 hE (Real.sqrt_nonneg _) h1 h2 h3 hsq
    hJ3 hJ6 (by positivity)
  convert key using 2

/-- **`eq:middle` from its source-form residual.** -/
theorem middle_of_integrated (h : MiddleIntegratedStmt) : MiddleStmt :=
  middle_of_core (core_of_integrated h)

end RieszPoincare.Providers.SmoothCase.Middle
