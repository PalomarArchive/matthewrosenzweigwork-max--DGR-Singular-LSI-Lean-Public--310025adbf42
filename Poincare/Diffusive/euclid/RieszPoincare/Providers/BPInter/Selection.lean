import RieszPoincare.Providers.BPInter.Interfaces
import RieszPoincare.Providers.BPInter.Basic
import RieszPoincare.Providers.WholeRmeso.Selection

set_option autoImplicit false

/-!
# I-A. Selection without a spatial cutoff (`thm:boundedprofile#selection-without-cutoff`)

`bpSelection : BPSelectionStep` (source L4032–L4057).

Route (source): weights `a_Q = θ(t_Q)² e^{λ(t_Q−3)}` over the box family plus one dummy state of
weight `1`; `D = 1 + ∑ a_Q`, `p_Q = a_Q/D`.
* **Counting** (L4041): every point lies in the support of at most `(2d+5)^d` bumps `ψ_Q`
  (`sum_psiQ_le`), so `∑_Q n_Q ≤ (2d+5)^d N` and `#{Q : t_Q > 1} ≤ (2d+5)^d N/m_r = (2d+5)^d r^{-u}`.
* **Entropy with the dummy state** (L4043–L4044): with `n = 1 + #{t_Q > 1}`, Gibbs' inequality
  `∑ p log(n p) ≥ 0` (from `log y ≥ 1 − 1/y`) over the dummy and the cells with `t_Q > 1` gives
  `log D ≤ log n + λ ∑_Q p_Q t_Q`; `log n ≤ c_{d,u} J`.
* **Lower bound** (L4042–L4043): on a first violation the violating cell `Q*` meets the box,
  `t_{Q*} > K ≥ 2`, so `θ(t_{Q*}) = 1` and `log D ≥ λ(K − 3) ≥ 2λ` (this is where `K > 5` enters).
* Hence `∑_Q p_Q t_Q ≥ 2 − c/J²`, and `L̃ ≤ C_{K,M} + 1` on `F(r)` (the integrated
  `occupationEnvelope`, `Lsm_le_Locc_add_one`) converts `p_Q` into `w_Q = e^{−L̃}p_Q`.
The constant `C = c_{d,u} + e^{C_{K,M}+1}` does not depend on `R` or `N`.
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.BPInter

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-! ### Bounded overlap of the bumps -/

lemma mem_Icc_of_psiQ_ne_zero {j : ℕ} {κ : Fin d → ℤ} {x : OneParticle d}
    (h : psiQ j κ x ≠ 0) :
    κ ∈ Finset.Icc (fun k => ⌊(2 : ℝ) ^ j * x k⌋ - ((d : ℤ) + 2))
      (fun k => ⌊(2 : ℝ) ^ j * x k⌋ + ((d : ℤ) + 2)) := by
  have hlt : ‖cellCoord j κ x - halfPt d‖ ^ 2 < ((d : ℝ) + 2) ^ 2 := by
    by_contra hge
    exact h (bumpProfile_eq_zero (not_lt.1 hge))
  have hn : ‖cellCoord j κ x - halfPt d‖ < (d : ℝ) + 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  rw [Finset.mem_Icc]
  constructor
  · intro k
    have hk := (abs_apply_le_norm (cellCoord j κ x - halfPt d) k).trans_lt hn
    simp only [cellCoord, halfPt, PiLp.sub_apply, PiLp.toLp_apply] at hk
    have hfl := Int.floor_le ((2 : ℝ) ^ j * x k)
    have h1 : ((⌊(2 : ℝ) ^ j * x k⌋ - ((d : ℤ) + 2) - 1 : ℤ) : ℝ) < κ k := by
      push_cast
      have := Int.lt_floor_add_one ((2 : ℝ) ^ j * x k)
      rw [abs_lt] at hk
      linarith
    have h2 : ⌊(2 : ℝ) ^ j * x k⌋ - ((d : ℤ) + 2) - 1 < κ k := by exact_mod_cast h1
    show ⌊(2 : ℝ) ^ j * x k⌋ - ((d : ℤ) + 2) ≤ κ k
    omega
  · intro k
    have hk := (abs_apply_le_norm (cellCoord j κ x - halfPt d) k).trans_lt hn
    simp only [cellCoord, halfPt, PiLp.sub_apply, PiLp.toLp_apply] at hk
    have h1 : (κ k : ℝ) < ((⌊(2 : ℝ) ^ j * x k⌋ + ((d : ℤ) + 2) + 1 : ℤ) : ℝ) := by
      push_cast
      have := Int.lt_floor_add_one ((2 : ℝ) ^ j * x k)
      rw [abs_lt] at hk
      linarith
    have h2 : κ k < ⌊(2 : ℝ) ^ j * x k⌋ + ((d : ℤ) + 2) + 1 := by exact_mod_cast h1
    show κ k ≤ ⌊(2 : ℝ) ^ j * x k⌋ + ((d : ℤ) + 2)
    omega

lemma card_Icc_shift (b : Fin d → ℤ) :
    (Finset.Icc (fun k => b k - ((d : ℤ) + 2)) (fun k => b k + ((d : ℤ) + 2))).card =
      (2 * d + 5) ^ d := by
  rw [Pi.card_Icc]
  have : ∀ k, (Finset.Icc (b k - ((d : ℤ) + 2)) (b k + ((d : ℤ) + 2))).card = 2 * d + 5 := by
    intro k
    rw [Int.card_Icc]
    have e : b k + ((d : ℤ) + 2) + 1 - (b k - ((d : ℤ) + 2)) = ((2 * d + 5 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, Int.toNat_natCast]
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every point lies in the support of at most `(2d+5)^d` cell bumps. -/
lemma sum_psiQ_le (S : Finset (Fin d → ℤ)) (j : ℕ) (x : OneParticle d) :
    ∑ κ ∈ S, psiQ j κ x ≤ ((2 * d + 5 : ℕ) : ℝ) ^ d := by
  classical
  set T := Finset.Icc (fun k => ⌊(2 : ℝ) ^ j * x k⌋ - ((d : ℤ) + 2))
    (fun k => ⌊(2 : ℝ) ^ j * x k⌋ + ((d : ℤ) + 2))
  rw [← Finset.sum_filter_ne_zero]
  calc ∑ κ ∈ S.filter (fun κ => psiQ j κ x ≠ 0), psiQ j κ x
      ≤ ∑ _κ ∈ S.filter (fun κ => psiQ j κ x ≠ 0), (1 : ℝ) :=
        Finset.sum_le_sum fun κ _ => psiQ_le_one j κ x
    _ = ((S.filter (fun κ => psiQ j κ x ≠ 0)).card : ℝ) := by simp
    _ ≤ (T.card : ℝ) := by
        have : S.filter (fun κ => psiQ j κ x ≠ 0) ⊆ T := fun κ hκ =>
          mem_Icc_of_psiQ_ne_zero (Finset.mem_filter.1 hκ).2
        exact_mod_cast Finset.card_le_card this
    _ = ((2 * d + 5 : ℕ) : ℝ) ^ d := by rw [card_Icc_shift]; push_cast; ring

lemma sum_nQ_le {N : ℕ} (S : Finset (Fin d → ℤ)) (j : ℕ) (X : ParticleConfig d N) :
    ∑ κ ∈ S, nQ j κ X ≤ N * ((2 * d + 5 : ℕ) : ℝ) ^ d := by
  unfold nQ
  rw [Finset.sum_comm]
  calc ∑ i, ∑ κ ∈ S, psiQ j κ (ParticlePosition X i)
      ≤ ∑ _i : Fin N, ((2 * d + 5 : ℕ) : ℝ) ^ d :=
        Finset.sum_le_sum fun i _ => sum_psiQ_le S j _
    _ = N * ((2 * d + 5 : ℕ) : ℝ) ^ d := by simp

/-! ### Membership of the violating cell -/

lemma mem_boxCells {R : ℝ} {j : ℕ} {x : OneParticle d} (hx : ∀ k, |x k| ≤ R) :
    dyadicIndex j x ∈ boxCells d R j := by
  unfold boxCells boxIdx
  rw [Finset.mem_Icc]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  constructor
  · intro k
    have hxk := abs_le.1 ((hx k).trans (le_abs_self R))
    have hc := Int.le_ceil (|R| * (2 : ℝ) ^ j)
    have hf := Int.lt_floor_add_one ((2 : ℝ) ^ j * x k)
    have hm : -(|R| * (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ j * x k := by nlinarith
    have h1 : ((-(⌈|R| * (2 : ℝ) ^ j⌉ + 1) : ℤ) : ℝ) < ((⌊(2 : ℝ) ^ j * x k⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have h3 : -(⌈|R| * (2 : ℝ) ^ j⌉ + 1) < ⌊(2 : ℝ) ^ j * x k⌋ + 1 := by exact_mod_cast h1
    show -(⌈|R| * (2 : ℝ) ^ j⌉ + 1) ≤ dyadicIndex j x k
    simp only [dyadicIndex]
    omega
  · intro k
    have hxk := abs_le.1 ((hx k).trans (le_abs_self R))
    have hc := Int.le_ceil (|R| * (2 : ℝ) ^ j)
    have hfl := Int.floor_le ((2 : ℝ) ^ j * x k)
    have hm : (2 : ℝ) ^ j * x k ≤ |R| * (2 : ℝ) ^ j := by nlinarith
    have h1 : ((⌊(2 : ℝ) ^ j * x k⌋ : ℤ) : ℝ) ≤ ((⌈|R| * (2 : ℝ) ^ j⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have h3 : ⌊(2 : ℝ) ^ j * x k⌋ ≤ ⌈|R| * (2 : ℝ) ^ j⌉ + 1 := by exact_mod_cast h1
    show dyadicIndex j x k ≤ ⌈|R| * (2 : ℝ) ^ j⌉ + 1
    simpa only [dyadicIndex] using h3

/-! ### Gibbs' inequality with a dummy state -/

lemma sub_inv_le_mul_log {x n : ℝ} (hx : 0 ≤ x) (hn : 0 < n) :
    x - n⁻¹ ≤ x * Real.log (n * x) := by
  rcases hx.eq_or_lt with h | h
  · subst h; rw [zero_mul]; linarith [inv_pos.2 hn]
  · have hl := Real.one_sub_inv_le_log_of_pos (mul_pos hn h)
    have := mul_le_mul_of_nonneg_left hl h.le
    have e : x * (1 - (n * x)⁻¹) = x - n⁻¹ := by field_simp
    linarith

/-- Entropy bound with the dummy state: `log D ≤ log n + λ ∑_{t_Q > 1} p_Q t_Q`,
`n = 1 + #{t_Q > 1}`. -/
lemma log_DBP_le (u R : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) :
    Real.log (DBP u R j X) ≤
      Real.log (((boxCells d R j).filter fun κ => 1 < tQ u j κ X).card + 1) +
        lamSel j * ∑ κ ∈ (boxCells d R j).filter (fun κ => 1 < tQ u j κ X),
          pBP u R j κ X * tQ u j κ X := by
  classical
  set S' := (boxCells d R j).filter fun κ => 1 < tQ u j κ X
  set n : ℝ := (S'.card : ℝ) + 1
  set D := DBP u R j X
  have hD := DBP_pos u R j X
  have hn : 0 < n := by positivity
  have hlam : 0 ≤ lamSel j := pow_nonneg (JJ_pos j).le 3
  -- `a_Q = 0` off `S'`
  have ha0 : ∀ κ ∈ boxCells d R j, κ ∉ S' → aBP u j κ X = 0 := by
    intro κ hκ hS
    have : tQ u j κ X ≤ 1 := by
      by_contra h; exact hS (Finset.mem_filter.2 ⟨hκ, not_le.1 h⟩)
    unfold aBP; rw [selTheta_eq_zero this]; ring
  have hDsum : D = 1 + ∑ κ ∈ S', aBP u j κ X := by
    have e : ∑ κ ∈ boxCells d R j, aBP u j κ X = ∑ κ ∈ S', aBP u j κ X := by
      show _ = ∑ κ ∈ (boxCells d R j).filter (fun κ => 1 < tQ u j κ X), aBP u j κ X
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun κ hκ => ?_
      split_ifs with h
      · rfl
      · exact ha0 κ hκ fun hm => h (Finset.mem_filter.1 hm).2
    show DBP u R j X = _
    unfold DBP; rw [e]
  have hsum1 : ∑ κ ∈ S', pBP u R j κ X + D⁻¹ = 1 := by
    have e : ∀ κ, pBP u R j κ X = aBP u j κ X / D := fun κ => rfl
    simp_rw [e]
    rw [← Finset.sum_div, ← one_div, ← add_div, div_eq_one_iff_eq hD.ne']
    linarith [hDsum]
  -- per-cell upper bound
  have hcell : ∀ κ ∈ S', pBP u R j κ X * Real.log (n * pBP u R j κ X) ≤
      pBP u R j κ X * (Real.log n + lamSel j * (tQ u j κ X - 3) - Real.log D) := by
    intro κ _
    rcases (pBP_nonneg u R j κ X).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · refine mul_le_mul_of_nonneg_left ?_ hp.le
      have ha : 0 < aBP u j κ X := by
        have := mul_pos hp hD
        unfold pBP at this; rwa [div_mul_cancel₀ _ hD.ne'] at this
      have hae : aBP u j κ X ≤ Real.exp (lamSel j * (tQ u j κ X - 3)) := by
        unfold aBP
        have h1 := selTheta_nonneg (tQ u j κ X)
        have h2 := selTheta_le_one (tQ u j κ X)
        have h3 : selTheta (tQ u j κ X) ^ 2 ≤ 1 := by nlinarith
        exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans (by rw [one_mul])
      have e : n * pBP u R j κ X = n * aBP u j κ X / D := by unfold pBP; ring
      rw [e, Real.log_div (by positivity) hD.ne', Real.log_mul hn.ne' ha.ne']
      have := Real.log_le_log ha hae
      rw [Real.log_exp] at this
      linarith
  have hdum : D⁻¹ * Real.log (n * D⁻¹) = D⁻¹ * (Real.log n - Real.log D) := by
    rw [Real.log_mul hn.ne' (inv_pos.2 hD).ne', Real.log_inv]; ring
  -- Gibbs: `0 ≤ ∑ (p log(n p) − p + 1/n)`
  have hgibbs : ∑ κ ∈ S', (pBP u R j κ X - n⁻¹) + (D⁻¹ - n⁻¹) ≤
      ∑ κ ∈ S', pBP u R j κ X * Real.log (n * pBP u R j κ X) + D⁻¹ * Real.log (n * D⁻¹) :=
    add_le_add (Finset.sum_le_sum fun κ _ => sub_inv_le_mul_log (pBP_nonneg u R j κ X) hn)
      (sub_inv_le_mul_log (inv_pos.2 hD).le hn)
  have hlhs : ∑ κ ∈ S', (pBP u R j κ X - n⁻¹) + (D⁻¹ - n⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have : (S'.card : ℝ) * n⁻¹ + n⁻¹ = 1 := by
      simp only [n]; field_simp
    linarith
  have hrhs : ∑ κ ∈ S', pBP u R j κ X * Real.log (n * pBP u R j κ X) +
      D⁻¹ * Real.log (n * D⁻¹) ≤ Real.log n - Real.log D +
        lamSel j * ∑ κ ∈ S', pBP u R j κ X * tQ u j κ X := by
    have h1 := Finset.sum_le_sum hcell
    rw [hdum]
    have e : ∑ κ ∈ S', pBP u R j κ X * (Real.log n + lamSel j * (tQ u j κ X - 3) -
        Real.log D) = (∑ κ ∈ S', pBP u R j κ X) * (Real.log n - Real.log D) +
        lamSel j * ∑ κ ∈ S', pBP u R j κ X * tQ u j κ X -
          3 * lamSel j * ∑ κ ∈ S', pBP u R j κ X := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun κ _ => by ring
    rw [e] at h1
    have hp0 : 0 ≤ ∑ κ ∈ S', pBP u R j κ X :=
      Finset.sum_nonneg fun κ _ => pBP_nonneg u R j κ X
    have hpt : ((∑ κ ∈ S', pBP u R j κ X) + D⁻¹) * (Real.log n - Real.log D) =
        Real.log n - Real.log D := by rw [hsum1, one_mul]
    have h3 : 0 ≤ 3 * lamSel j * ∑ κ ∈ S', pBP u R j κ X := by positivity
    have h4 : (∑ κ ∈ S', pBP u R j κ X) * (Real.log n - Real.log D) +
        D⁻¹ * (Real.log n - Real.log D) = Real.log n - Real.log D := by rw [← add_mul]; exact hpt
    linarith
  linarith

/-! ### `BPSelectionStep` -/

lemma log_card_le {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (c : ℝ) (hc : 0 ≤ c)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ c * N / mr N u j) :
    Real.log (m + 1) ≤ (Real.log (c + 1) + u * Real.log 2) * JJ j := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmr : 0 < mr N u j := mr_pos (by omega) u j
  have hq : (N : ℝ) / mr N u j = ((2 : ℝ) ^ j) ^ u := by
    unfold mr side
    rw [Real.inv_rpow (by positivity)]
    field_simp
  have hq1 : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ u := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hu
  have hm1 : m + 1 ≤ (c + 1) * ((2 : ℝ) ^ j) ^ u := by
    have : c * N / mr N u j = c * ((2 : ℝ) ^ j) ^ u := by rw [mul_div_assoc, hq]
    nlinarith
  have hlog := Real.log_le_log (by linarith) hm1
  rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow (by positivity),
    Real.log_pow] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlc : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  have hJ := one_le_JJ j
  have hj : (j : ℝ) ≤ JJ j := by unfold JJ; linarith
  calc Real.log (m + 1) ≤ Real.log (c + 1) + u * (j * Real.log 2) := hlog
    _ ≤ Real.log (c + 1) * JJ j + u * Real.log 2 * JJ j := by
        have h1 : Real.log (c + 1) ≤ Real.log (c + 1) * JJ j := le_mul_of_one_le_right hlc hJ
        have h2 : u * (j * Real.log 2) ≤ u * Real.log 2 * JJ j := by
          have := mul_le_mul_of_nonneg_left hj (mul_nonneg hu hl2.le)
          linarith
        linarith
    _ = (Real.log (c + 1) + u * Real.log 2) * JJ j := by ring

/-- **I-A. `thm:boundedprofile#selection-without-cutoff`** (selection clause, L4032–L4057). -/
theorem bpSelection : BPSelectionStep := by
  intro d u K η M hu hK hη hηu
  classical
  set CKM := 2 ^ d * ((M : ℝ) + 1 + K * 2 ^ u)
  set cc : ℝ := ((2 * d + 5 : ℕ) : ℝ) ^ d
  have hcc : 0 ≤ cc := by positivity
  set cL := Real.log (cc + 1) + u * Real.log 2
  have hcL : 0 ≤ cL := add_nonneg (Real.log_nonneg (by linarith))
    (mul_nonneg hu.le (Real.log_nonneg (by norm_num)))
  refine ⟨cL + Real.exp (CKM + 1), by positivity, ?_⟩
  intro N j hN hr R X hX hF
  obtain ⟨⟨κs, hκs⟩, hcomp⟩ := hF
  have hmr := one_le_mr hN hu.le hηu hr
  have hmrpos : 0 < mr N u j := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set S' := (boxCells d R j).filter fun κ => 1 < tQ u j κ X
  set D := DBP u R j X
  have hD := DBP_pos u R j X
  have hJ := one_le_JJ j
  have hJ0 := JJ_pos j
  have hlam : lamSel j = JJ j ^ 3 := rfl
  have hlam0 : 0 < lamSel j := by rw [hlam]; positivity
  -- the violating cell
  have hcnt : 0 < cellCount j κs X := lt_of_le_of_lt (Nat.zero_le _) hκs
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, dyadicIndex j (ParticlePosition X i₀) = κs := by
    unfold cellCount at hcnt
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hcnt
    exact ⟨i₀, (Finset.mem_filter.1 hi₀).2⟩
  have hκbox : κs ∈ boxCells d R j := hi₀ ▸ mem_boxCells fun k => hX i₀ k
  have htK : K < tQ u j κs X := by
    have h1 := le_bulkCap K u M N j
    have h2 : (bulkCap K u M N j : ℝ) < cellCount j κs X := by exact_mod_cast hκs
    have h3 := cellCount_le_nQ j κs X
    unfold tQ
    rw [lt_div_iff₀ hmrpos]
    have : K * mr N u j = K * N * side j ^ u := by unfold mr; ring
    linarith
  -- `log D ≥ λ(K − 3)`
  have hlow : lamSel j * (K - 3) ≤ Real.log D := by
    have ha : aBP u j κs X = Real.exp (lamSel j * (tQ u j κs X - 3)) := by
      unfold aBP; rw [selTheta_eq_one (by linarith)]; ring
    have hle : aBP u j κs X ≤ D := by
      have := Finset.single_le_sum (f := fun κ => aBP u j κ X)
        (fun κ _ => aBP_nonneg u j κ X) hκbox
      simp only [D, DBP]; linarith
    have := Real.log_le_log (by rw [ha]; exact Real.exp_pos _) hle
    rw [ha, Real.log_exp] at this
    nlinarith
  -- `log D ≤ log n + λ ∑ p t`
  have hup := log_DBP_le u R j X
  -- counting
  have hcard : ((S'.card : ℕ) : ℝ) ≤ cc * N / mr N u j := by
    rw [le_div_iff₀ hmrpos]
    have h1 : (S'.card : ℝ) * mr N u j ≤ ∑ κ ∈ S', nQ j κ X := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun κ hκ => ?_
      have := (Finset.mem_filter.1 hκ).2
      unfold tQ at this
      rw [lt_div_iff₀ hmrpos, one_mul] at this
      exact this.le
    have h2 : ∑ κ ∈ S', nQ j κ X ≤ ∑ κ ∈ boxCells d R j, nQ j κ X :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun κ _ _ => nQ_nonneg j κ X
    have h3 := sum_nQ_le (boxCells d R j) j X
    simp only [cc]; linarith
  have hlogn := log_card_le hu.le hN j cc hcc (Nat.cast_nonneg _) hcard
  -- `∑ p t ≥ 2 − cL/J²`
  set Pt := ∑ κ ∈ S', pBP u R j κ X * tQ u j κ X
  have hPt : 2 * lamSel j ≤ cL * JJ j + lamSel j * Pt := by
    have : 2 * lamSel j ≤ lamSel j * (K - 3) := by nlinarith
    linarith
  have hPt' : 2 ≤ cL * (JJ j ^ 2)⁻¹ + Pt := by
    rw [hlam] at hPt
    have e : cL * JJ j = cL * (JJ j ^ 2)⁻¹ * JJ j ^ 3 := by field_simp
    rw [e] at hPt
    have h3 : 0 < JJ j ^ 3 := by positivity
    nlinarith
  -- from `S'` to the box, and from `p` to `w`
  have hPbox : Pt ≤ ∑ κ ∈ boxCells d R j, pBP u R j κ X * tQ u j κ X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun κ _ _ =>
      mul_nonneg (pBP_nonneg u R j κ X) (div_nonneg (nQ_nonneg j κ X) hmrpos.le)
  have hL := occupationEnvelope d u K M N j hu.le (by linarith) hmr X hcomp
  have hLs := Lsm_le_Locc_add_one u hN j X
  set Wsum := ∑ κ ∈ boxCells d R j, wBP u R j κ X * nQ j κ X
  have hWsum : Wsum = Real.exp (-Lsm u j X) *
      (mr N u j * ∑ κ ∈ boxCells d R j, pBP u R j κ X * tQ u j κ X) := by
    simp only [Wsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    unfold wBP tQ; field_simp
  have hconv : ∑ κ ∈ boxCells d R j, pBP u R j κ X * tQ u j κ X ≤
      Real.exp (CKM + 1) * ((mr N u j)⁻¹ * Wsum) := by
    have e : (mr N u j)⁻¹ * (Real.exp (-Lsm u j X) *
        (mr N u j * ∑ κ ∈ boxCells d R j, pBP u R j κ X * tQ u j κ X)) =
        Real.exp (-Lsm u j X) * ∑ κ ∈ boxCells d R j, pBP u R j κ X * tQ u j κ X := by
      field_simp
    rw [hWsum, e, ← mul_assoc, ← Real.exp_add]
    have hPB : 0 ≤ ∑ κ ∈ boxCells d R j, pBP u R j κ X * tQ u j κ X :=
      Finset.sum_nonneg fun κ _ =>
        mul_nonneg (pBP_nonneg u R j κ X) (div_nonneg (nQ_nonneg j κ X) hmrpos.le)
    have : 1 ≤ Real.exp (CKM + 1 + -Lsm u j X) := Real.one_le_exp (by linarith)
    nlinarith
  have hW0 : 0 ≤ (mr N u j)⁻¹ * Wsum :=
    mul_nonneg (inv_nonneg.2 hmrpos.le) (Finset.sum_nonneg fun κ _ =>
      mul_nonneg (wBP_nonneg u R j κ X) (nQ_nonneg j κ X))
  have hJi : 0 ≤ (JJ j ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
  have hE := Real.exp_pos (CKM + 1)
  nlinarith

end RieszPoincare.Providers.BPInter
