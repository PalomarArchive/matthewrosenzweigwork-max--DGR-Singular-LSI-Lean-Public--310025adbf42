import RieszPoincare.Providers.WholeRmesoTest.Pointwise

set_option autoImplicit false

/-!
# `TestCostStep` (source L3153–L3183, part of `sec:Rlocal#cell-weighted-ibp`)

`testCostStep : TestCostStep`.  Per candidate cell `Q`, pointwise in `X` (`L̃ = Lsm ≥ L♯ ≥ 1`):
* `2|h_Q D_W h_Q| ≤ w_Q L̃² (c₁ r √m_r |f| ‖Df‖ + c₂ J³ f²)` — from `|W| ≤ 2C_W r`,
  `∑ᵢ |W(xᵢ)|² ≤ 2C_W² r² ∑ᵢ χ(xᵢ) ≤ 2C_W² r² Cχ L♯ m_r` and `|D log w_Q| ≤ C_G J³ L̃ 2^j`;
* `b₀ r^{2−ξ} ∫_v (D_v h_Q)² ≤ w_Q L̃² (c₃ m_r r² ‖Df‖² + c₄ J⁶ f²)` — each `(k,m,b)` term is
  `≤ 4|k|^{-(d+ξ)} w_Q (2‖Df‖² Cχ L♯ m_r + f² G²/2)`, and `∫_{|k|≥K_j/r} |k|^{-(d+ξ)} ≤ r^ξ I₁`.
  (Route deviation: this crude per-mode bound replaces the source's exact covariance
  `∫_v v⊗v = a_j χ I`; constants only.)
Summing over `Q` with `∑_Q w_Q ≤ e^{-L̃}`, `L̃² e^{-L̃} ≤ 4`, and Cauchy–Schwarz
`E[|f| ‖Df‖] ≤ √(E f² · ℰ(f))` gives the stated bound.
-/

open MeasureTheory Real Filter
open scoped ContDiff

namespace RieszPoincare.Providers.WholeRmesoTest

open RieszPoincare.Providers.WholeRmeso RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail RieszPoincare.EuclidIBP

/-- A continuous function vanishing off a compact set is integrable for a finite measure. -/
theorem integrable_of_vanish {α : Type*} [TopologicalSpace α] [R1Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} (hμ : IsFiniteMeasure μ) {K : Set α}
    (hK : IsCompact K) {Φ : α → ℝ} (hc : Continuous Φ) (hz : ∀ x ∉ K, Φ x = 0) :
    Integrable Φ μ := by
  have := hμ
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)

/-- Cauchy–Schwarz for continuous compactly supported functions. -/
theorem integral_abs_mul_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} (hμ : IsFiniteMeasure μ) {f g : α → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    ∫ x, |f x| * |g x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have := hμ
  have hfa : HasCompactSupport fun x => |f x| := hfc.comp_left (g := fun t : ℝ => |t|) abs_zero
  have hga : HasCompactSupport fun x => |g x| := hgc.comp_left (g := fun t : ℝ => |t|) abs_zero
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => abs_nonneg (f x))
    (Eventually.of_forall fun x => abs_nonneg (g x))
    (hf.abs.memLp_of_hasCompactSupport hfa) (hg.abs.memLp_of_hasCompactSupport hga)
  simp only [Real.rpow_two, sq_abs] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

variable {d N : ℕ}

lemma le_sq_of_one_le {L : ℝ} (h : 1 ≤ L) : L ≤ L ^ 2 := by nlinarith

/-- **First-order cost, pointwise.** `2|h_Q D_W h_Q| ≤ w_Q L̃² (c₁ r √m_r |f| ‖Df‖ + c₂ J³ f²)`. -/
lemma pt_first (hd : 2 ≤ d) (hN1 : 1 ≤ N) {u a T : ℝ} (hu0 : 0 ≤ u) (hud : u < d) {j : ℕ}
    {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j) {CW : ℝ} (hCW : 0 ≤ CW)
    {W : OneParticle d → OneParticle d} (hW : FieldProps CW j (cellCenter j κ) W)
    {f : ParticleConfig d N → ℝ} (hfd : Differentiable ℝ f) {CG : ℝ} (hCG : 0 ≤ CG)
    (X : ParticleConfig d N)
    {D : ParticleConfig d N →L[ℝ] ℝ} (hD : HasFDerivAt (logW u a T j κ) D X)
    (hG : GradBd D (CG * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j)) :
    2 * |hQ u a T j κ f X * dD (hQ u a T j κ f) (commonField W) X| ≤
      wQ u a T j κ X * Lsm u j X ^ 2 *
        ((2 * CW * √(2 * Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
          (2 * CW * CG) * JJ j ^ 3 * f X ^ 2) := by
  have hr := side_pos j
  have hmm := mr_pos (by omega : 0 < N) u j
  have e2j : (2 : ℝ) ^ j * side j = 1 := by rw [mul_comm]; exact side_mul_two_pow j
  have hCχ := Cchi_nonneg hud
  have hLocc := Locc_le_Lsm u hN1 j X
  have hL1 : 1 ≤ Lsm u j X := (one_le_Locc u j X).trans hLocc
  set L := Lsm u j X
  have hLL : Locc u j X ≤ L ^ 2 := hLocc.trans (le_sq_of_one_le hL1)
  have hS := sum_chiP_le hu0 hud j X (cellCenter j κ)
  set Cχ := Cchi d u
  set Y := commonField W X
  have hYi : ∀ i, ‖ParticlePosition Y i‖ ≤ 2 * CW * side j := fun i => by
    rw [pos_commonField]; exact norm_W_le hd hCW hW _
  have hYn : ‖Y‖ ≤ CW * side j * L * √(2 * Cχ * mr N u j) := by
    have hsq : ∑ i, ‖ParticlePosition Y i‖ ^ 2 ≤
        (CW * side j * L) ^ 2 * (2 * Cχ * mr N u j) := by
      calc ∑ i, ‖ParticlePosition Y i‖ ^ 2
          ≤ ∑ i, 2 * CW ^ 2 * side j ^ 2 * chiP j (cellCenter j κ) (ParticlePosition X i) :=
            Finset.sum_le_sum fun i _ => by
              rw [pos_commonField]; exact norm_W_sq_le hd hCW hW _
        _ = 2 * CW ^ 2 * side j ^ 2 *
            ∑ i, chiP j (cellCenter j κ) (ParticlePosition X i) := by rw [Finset.mul_sum]
        _ ≤ 2 * CW ^ 2 * side j ^ 2 * (Cχ * (Locc u j X * mr N u j)) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ 2 * CW ^ 2 * side j ^ 2 * (Cχ * (L ^ 2 * mr N u j)) := by gcongr
        _ = _ := by ring
    refine (norm_config_le hsq).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h := hQ_mul_fderiv_le hκ (hfd X) hD hG Y hYn (by positivity) hYi
  unfold dD
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hsq : √(2 * Cχ * mr N u j) = √(2 * Cχ) * √(mr N u j) :=
    Real.sqrt_mul (by positivity) _
  rw [hsq]
  have eq : 2 * (wQ u a T j κ X * (|f X| * ‖fderiv ℝ f X‖ *
      (CW * side j * L * (√(2 * Cχ) * √(mr N u j))) +
      f X ^ 2 / 2 * (CG * JJ j ^ 3 * L * 2 ^ j * (2 * CW * side j)))) =
      wQ u a T j κ X * L * ((2 * CW * √(2 * Cχ)) * side j * √(mr N u j) *
        (|f X| * ‖fderiv ℝ f X‖) + (2 * CW * CG) * JJ j ^ 3 * f X ^ 2) := by
    linear_combination (wQ u a T j κ X * f X ^ 2 * CG * JJ j ^ 3 * L * 2 * CW) * e2j
  rw [eq]
  have hw := (wQ_pos hκ X).le
  have hP0 : 0 ≤ (2 * CW * √(2 * Cχ)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (2 * CW * CG) * JJ j ^ 3 * f X ^ 2 := by
    have := Real.sqrt_nonneg (2 * Cχ); have := Real.sqrt_nonneg (mr N u j); have := JJ_pos j
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_sq_of_one_le hL1) hw) hP0

/-- **Second-order cost, pointwise.**
`b₀ r^{2−ξ} ∫_v (D_v h_Q)² ≤ w_Q L̃² (c₃ m_r r² ‖Df‖² + c₄ J⁶ f²)`. -/
lemma pt_second (hN1 : 1 ≤ N) {u a T : ℝ} (hu0 : 0 ≤ u) (hud : u < d) {j : ℕ}
    {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j) {ξ b₀ : ℝ} (hξ0 : 0 < ξ) (hb₀ : 0 ≤ b₀)
    (mexp : ℕ) {f : ParticleConfig d N → ℝ} (hfd : Differentiable ℝ f) {CG : ℝ} (hCG : 0 ≤ CG)
    (X : ParticleConfig d N) {D : ParticleConfig d N →L[ℝ] ℝ}
    (hD : HasFDerivAt (logW u a T j κ) D X)
    (hG : GradBd D (CG * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j)) :
    b₀ * side j ^ (2 - ξ) * famSum (lamJ mexp j) (fun k m b' =>
        dD (hQ u a T j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ≤
      wQ u a T j κ X * Lsm u j X ^ 2 *
        ((b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) * mr N u j * side j ^ 2 *
            ‖fderiv ℝ f X‖ ^ 2 + (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2)) * JJ j ^ 6 * f X ^ 2) := by
  have hr := side_pos j
  have hmm := mr_pos (by omega : 0 < N) u j
  have e2j : (2 : ℝ) ^ j * side j = 1 := by rw [mul_comm]; exact side_mul_two_pow j
  have hCχ := Cchi_nonneg hud
  have hI := I1_nonneg d ξ
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLocc := Locc_le_Lsm u hN1 j X
  have hL1 : 1 ≤ Lsm u j X := (one_le_Locc u j X).trans hLocc
  set L := Lsm u j X
  have hLL : Locc u j X ≤ L ^ 2 := hLocc.trans (le_sq_of_one_le hL1)
  set G := CG * JJ j ^ 3 * L * (2 : ℝ) ^ j with hGdef
  have hG0 : 0 ≤ G := by have := JJ_pos j; positivity
  have hS := sum_chiP_le hu0 hud j X (cellCenter j κ)
  set Cχ := Cchi d u
  set Sc := Cχ * (Locc u j X * mr N u j) with hSc
  have hSc0 : 0 ≤ Sc := by have := one_le_Locc u j X; positivity
  have hw := (wQ_pos hκ X).le
  set A := wQ u a T j κ X * (2 * ‖fderiv ℝ f X‖ ^ 2 * Sc + f X ^ 2 / 2 * G ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hfam : famSum (lamJ mexp j) (fun k m b' =>
      dD (hQ u a T j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ≤
      (8 * d * A) * (lamJ mexp j ^ (-ξ) * I1 d ξ) := by
    refine famSum_le (lamJ_pos mexp j) hξ0 (by positivity) (fun k m b' => sq_nonneg _)
      fun k _ => ?_
    set Ak := ‖k‖ ^ (-((d : ℝ) + ξ) / 2) with hAk
    have hAk0 : 0 ≤ Ak := Real.rpow_nonneg (norm_nonneg _) _
    have hterm : ∀ (m : Fin d) (b' : Bool),
        dD (hQ u a T j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2 ≤
          4 * Ak ^ 2 * A := by
      intro m b'
      set Y := commonField (locField ξ j (cellCenter j κ) k m b') X
      have hYi' : ∀ i, ‖ParticlePosition Y i‖ ≤
          2 * Ak * profH j (cellCenter j κ) (ParticlePosition X i) := fun i => by
        rw [pos_commonField]; exact norm_locField_le ξ j _ k m b' _
      have hYi : ∀ i, ‖ParticlePosition Y i‖ ≤ 2 * Ak := fun i =>
        (hYi' i).trans (by
          have := profH_le_one j (cellCenter j κ) (ParticlePosition X i)
          have : 0 ≤ 2 * Ak := by positivity
          calc 2 * Ak * profH j (cellCenter j κ) (ParticlePosition X i) ≤ 2 * Ak * 1 := by
                gcongr
            _ = 2 * Ak := mul_one _)
      have hYn : ‖Y‖ ≤ 2 * Ak * √Sc := by
        have hsq : ∑ i, ‖ParticlePosition Y i‖ ^ 2 ≤ (2 * Ak) ^ 2 * Sc := by
          calc ∑ i, ‖ParticlePosition Y i‖ ^ 2
              ≤ ∑ i, (2 * Ak) ^ 2 * chiP j (cellCenter j κ) (ParticlePosition X i) :=
                Finset.sum_le_sum fun i _ => by
                  calc ‖ParticlePosition Y i‖ ^ 2
                      ≤ (2 * Ak * profH j (cellCenter j κ) (ParticlePosition X i)) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) (hYi' i) 2
                    _ = _ := by unfold chiP; ring
            _ = (2 * Ak) ^ 2 * ∑ i, chiP j (cellCenter j κ) (ParticlePosition X i) := by
                rw [Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
        refine (norm_config_le hsq).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have h := fderiv_hQ_sq_le hκ (hfd X) hD hG Y hYn (by positivity) hYi
      unfold dD
      refine h.trans (le_of_eq ?_)
      rw [hA, mul_pow, Real.sq_sqrt hSc0]
      ring
    calc ∑ m : Fin d, ∑ b' : Bool,
          dD (hQ u a T j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2
        ≤ ∑ _m : Fin d, ∑ _b' : Bool, 4 * Ak ^ 2 * A :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun b' _ => hterm m b'
      _ = 8 * d * A * Ak ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul]
          push_cast; ring
      _ = 8 * d * A * ‖k‖ ^ (-((d : ℝ) + ξ)) := by
          rw [hAk, rpow_half_sq (norm_nonneg _)]
  have hq0 : 0 ≤ b₀ * side j ^ (2 - ξ) := mul_nonneg hb₀ (Real.rpow_nonneg hr.le _)
  have hrr : side j ^ (2 - ξ) * side j ^ ξ = side j ^ 2 := by
    rw [← Real.rpow_add hr]; norm_num
  have hGr : G * side j = CG * JJ j ^ 3 * L := by
    rw [hGdef]; linear_combination (CG * JJ j ^ 3 * L) * e2j
  have K0 : 0 ≤ wQ u a T j κ X *
      (b₀ * (8 * d * I1 d ξ) * (2 * Cχ) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2) := by
    positivity
  calc b₀ * side j ^ (2 - ξ) * famSum (lamJ mexp j) (fun k m b' =>
        dD (hQ u a T j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
      ≤ b₀ * side j ^ (2 - ξ) * ((8 * d * A) * (lamJ mexp j ^ (-ξ) * I1 d ξ)) :=
        mul_le_mul_of_nonneg_left hfam hq0
    _ ≤ b₀ * side j ^ (2 - ξ) * ((8 * d * A) * (side j ^ ξ * I1 d ξ)) := by
        gcongr; exact lamJ_rpow_le mexp j hξ0
    _ = b₀ * (8 * d * I1 d ξ) * wQ u a T j κ X *
          (2 * ‖fderiv ℝ f X‖ ^ 2 * Sc * side j ^ 2 + f X ^ 2 / 2 * (G * side j) ^ 2) := by
        rw [hA]
        linear_combination (b₀ * (8 * d * I1 d ξ) * wQ u a T j κ X *
          (2 * ‖fderiv ℝ f X‖ ^ 2 * Sc + f X ^ 2 / 2 * G ^ 2)) * hrr
    _ = wQ u a T j κ X *
          (b₀ * (8 * d * I1 d ξ) * (2 * Cχ) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2) *
            Locc u j X +
        wQ u a T j κ X * L ^ 2 * (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2) * JJ j ^ 6 * f X ^ 2) := by
        rw [hGr, hSc]; ring
    _ ≤ wQ u a T j κ X *
          (b₀ * (8 * d * I1 d ξ) * (2 * Cχ) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2) *
            L ^ 2 +
        wQ u a T j κ X * L ^ 2 * (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2) * JJ j ^ 6 * f X ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hLL K0) le_rfl
    _ = _ := by ring

/-- Integration of the two pointwise costs at one cell. -/
lemma cell_integral {α : Type*} [MeasurableSpace α] {P : Measure α} {g F Φ1 Φ2 : α → ℝ}
    {q : ℝ} (hq : 0 ≤ q) (hF0 : ∀ X, 0 ≤ F X) (h1 : Integrable Φ1 P) (h2 : Integrable Φ2 P)
    (hp1 : ∀ X, 2 * |g X| ≤ Φ1 X) (hp2 : ∀ X, q * F X ≤ Φ2 X) :
    2 * |∫ X, g X ∂P| + q * ∫ X, F X ∂P ≤ ∫ X, (Φ1 X + Φ2 X) ∂P := by
  have hA1 : 2 * |∫ X, g X ∂P| ≤ ∫ X, Φ1 X ∂P := by
    calc 2 * |∫ X, g X ∂P| ≤ 2 * ∫ X, |g X| ∂P :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
      _ = ∫ X, 2 * |g X| ∂P := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun X => by positivity) h1
          (Eventually.of_forall hp1)
  have hA2 : q * ∫ X, F X ∂P ≤ ∫ X, Φ2 X ∂P := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun X => mul_nonneg hq (hF0 X)) h2
      (Eventually.of_forall hp2)
  rw [integral_add h1 h2]
  exact add_le_add hA1 hA2

/-- Final arithmetic. -/
lemma final_arith {c1 c2 c3 c4 r m J X1 E0 En : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hc4 : 0 ≤ c4) (hr : 0 ≤ r) (hm : 0 ≤ m) (hJ : 0 ≤ J) (hE0 : 0 ≤ E0) (hEn : 0 ≤ En)
    (hX1 : X1 ≤ √E0 * √En) :
    4 * c1 * r * √m * X1 + ((4 * c2 * J ^ 3 + 4 * c4 * J ^ 6) * E0 + 4 * c3 * m * r ^ 2 * En) ≤
      4 * (c1 + c2 + c3 + c4) * (r * √(m * E0 * En) + J ^ 3 * E0) +
        4 * (c1 + c2 + c3 + c4) * (m * r ^ 2 * En + J ^ 6 * E0) := by
  have hsq3 : √(m * E0 * En) = √m * √E0 * √En := by
    rw [Real.sqrt_mul (mul_nonneg hm hE0), Real.sqrt_mul hm]
  rw [hsq3]
  set C := 4 * (c1 + c2 + c3 + c4)
  have h1 : 0 ≤ r * (√m * √E0 * √En) := by positivity
  have h2 : 0 ≤ J ^ 3 * E0 := by positivity
  have h3 : 0 ≤ J ^ 6 * E0 := by positivity
  have h4 : 0 ≤ m * r ^ 2 * En := by positivity
  have hs : 0 ≤ 4 * c1 * r * √m := by positivity
  have t0 : 4 * c1 * r * √m * X1 ≤ 4 * c1 * (r * (√m * √E0 * √En)) := by
    calc 4 * c1 * r * √m * X1 ≤ 4 * c1 * r * √m * (√E0 * √En) :=
          mul_le_mul_of_nonneg_left hX1 hs
      _ = _ := by ring
  have t1 : 4 * c1 * (r * (√m * √E0 * √En)) ≤ C * (r * (√m * √E0 * √En)) :=
    mul_le_mul_of_nonneg_right (by linarith) h1
  have t2 : 4 * c2 * (J ^ 3 * E0) ≤ C * (J ^ 3 * E0) := mul_le_mul_of_nonneg_right (by linarith) h2
  have t3 : 4 * c4 * (J ^ 6 * E0) ≤ C * (J ^ 6 * E0) := mul_le_mul_of_nonneg_right (by linarith) h3
  have t4 : 4 * c3 * (m * r ^ 2 * En) ≤ C * (m * r ^ 2 * En) :=
    mul_le_mul_of_nonneg_right (by linarith) h4
  have e : (4 * c2 * J ^ 3 + 4 * c4 * J ^ 6) * E0 + 4 * c3 * m * r ^ 2 * En =
      4 * c2 * (J ^ 3 * E0) + 4 * c4 * (J ^ 6 * E0) + 4 * c3 * (m * r ^ 2 * En) := by ring
  rw [e]
  linarith

/-- `ℰ(f) = ∫ ‖Df‖²`. -/
lemma physicalEnergy_eq (P : Measure (ParticleConfig d N)) (f : ParticleConfig d N → ℝ) :
    PhysicalEnergy P f = ∫ X, ‖fderiv ℝ f X‖ ^ 2 ∂P := by
  unfold PhysicalEnergy EuclideanGradient
  congr 1; funext X; simp [gradient]

/-- The summed bound for a finite measure `P` (all of `TestCostStep` after normalization). -/
theorem testCost_main (hd : 2 ≤ d) (hN1 : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hud : u < d) (a T : ℝ)
    {CW : ℝ} (hCW : 0 ≤ CW) {b₀ : ℝ} (hb₀ : 0 < b₀) {ξ : ℝ} (hξ0 : 0 < ξ) (mexp : ℕ)
    {P : Measure (ParticleConfig d N)} (hFin : IsFiniteMeasure P)
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : ℕ)
    {W : (Fin d → ℤ) → OneParticle d → OneParticle d}
    (hW : ∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) {CG : ℝ} (hCG : 0 ≤ CG)
    (hlog : ∀ (κ : Fin d → ℤ) (X : ParticleConfig d N), ∃ D, HasFDerivAt (logW u a T j κ) D X ∧
      GradBd D (CG * JJ j ^ 3 * Locc u j X * (2 : ℝ) ^ j)) :
    ∑ κ ∈ cands d u a T j,
        (2 * |∫ X, hQ u a T j κ f X * dD (hQ u a T j κ f) (commonField (W κ)) X ∂P| +
          b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
            dD (hQ u a T j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ∂P) ≤
      4 * ((2 * CW * √(2 * Cchi d u)) + (2 * CW * CG) + (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) +
          (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2))) *
          (side j * √(mr N u j * (∫ X, f X ^ 2 ∂P) * PhysicalEnergy P f) +
            JJ j ^ 3 * ∫ X, f X ^ 2 ∂P) +
        4 * ((2 * CW * √(2 * Cchi d u)) + (2 * CW * CG) + (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) +
          (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2))) *
          (mr N u j * side j ^ 2 * PhysicalEnergy P f + JJ j ^ 6 * ∫ X, f X ^ 2 ∂P) := by
  have hr := side_pos j
  have hmm := mr_pos (by omega : 0 < N) u j
  have hJ := one_le_JJ j
  have hCχ := Cchi_nonneg hud
  have hI := I1_nonneg d ξ
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hfd : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have hfcont : Continuous f := hf1.continuous
  have hDc : Continuous fun X => ‖fderiv ℝ f X‖ := (hf1.continuous_fderiv one_ne_zero).norm
  have hvan : ∀ X ∉ tsupport f, f X = 0 ∧ fderiv ℝ f X = 0 := fun X hX =>
    ⟨image_eq_zero_of_notMem_tsupport hX, fderiv_of_notMem_tsupport ℝ hX⟩
  have hdata : ∀ (κ : Fin d → ℤ) (X : ParticleConfig d N), ∃ D,
      HasFDerivAt (logW u a T j κ) D X ∧
        GradBd D (CG * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j) := fun κ X => by
    obtain ⟨D, hD, hDb⟩ := hlog κ X
    refine ⟨D, hD, hDb.mono ?_⟩
    have := Locc_le_Lsm u hN1 j X
    have : 0 ≤ CG * JJ j ^ 3 := by have := JJ_pos j; positivity
    gcongr
  set P1 : ParticleConfig d N → ℝ := fun X =>
    (2 * CW * √(2 * Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (2 * CW * CG) * JJ j ^ 3 * f X ^ 2 with hP1
  set P2 : ParticleConfig d N → ℝ := fun X =>
    (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2 +
      (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2)) * JJ j ^ 6 * f X ^ 2 with hP2
  have hP1c : Continuous P1 :=
    (continuous_const.mul ((continuous_abs.comp hfcont).mul hDc)).add
      (continuous_const.mul (hfcont.pow 2))
  have hP2c : Continuous P2 :=
    (continuous_const.mul (hDc.pow 2)).add (continuous_const.mul (hfcont.pow 2))
  have hP1z : ∀ X ∉ tsupport f, P1 X = 0 := fun X hX => by
    obtain ⟨h1, h2⟩ := hvan X hX; simp [hP1, h1, h2]
  have hP2z : ∀ X ∉ tsupport f, P2 X = 0 := fun X hX => by
    obtain ⟨h1, h2⟩ := hvan X hX; simp [hP2, h1, h2]
  have hP10 : ∀ X, 0 ≤ P1 X := fun X => by
    have := Real.sqrt_nonneg (2 * Cchi d u); have := Real.sqrt_nonneg (mr N u j)
    simp only [hP1]; positivity
  have hP20 : ∀ X, 0 ≤ P2 X := fun X => by simp only [hP2]; positivity
  have hwc : ∀ κ ∈ cands d u a T j,
      Continuous fun X : ParticleConfig d N => wQ u a T j κ X * Lsm u j X ^ 2 := fun κ hκ =>
    ((contDiff_wQ hκ (n := 0)).continuous).mul ((contDiff_Lsm u j (n := 0)).continuous.pow 2)
  -- per-cell bound
  have hcell : ∀ κ ∈ cands d u a T j,
      2 * |∫ X, hQ u a T j κ f X * dD (hQ u a T j κ f) (commonField (W κ)) X ∂P| +
        b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
          dD (hQ u a T j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ∂P ≤
      ∫ X, (wQ u a T j κ X * Lsm u j X ^ 2 * P1 X + wQ u a T j κ X * Lsm u j X ^ 2 * P2 X) ∂P := by
    intro κ hκ
    have hint1 : Integrable (fun X => wQ u a T j κ X * Lsm u j X ^ 2 * P1 X) P :=
      integrable_of_vanish hFin hfc ((hwc κ hκ).mul hP1c) fun X hX => by rw [hP1z X hX, mul_zero]
    have hint2 : Integrable (fun X => wQ u a T j κ X * Lsm u j X ^ 2 * P2 X) P :=
      integrable_of_vanish hFin hfc ((hwc κ hκ).mul hP2c) fun X hX => by rw [hP2z X hX, mul_zero]
    refine cell_integral (mul_nonneg hb₀.le (Real.rpow_nonneg hr.le _))
      (fun X => famSum_nonneg _ fun k m b' => sq_nonneg _) hint1 hint2 (fun X => ?_)
      (fun X => ?_)
    · obtain ⟨D, hD, hG⟩ := hdata κ X
      exact pt_first hd hN1 hu0 hud hκ hCW (hW κ) hfd hCG X hD hG
    · obtain ⟨D, hD, hG⟩ := hdata κ X
      exact pt_second hN1 hu0 hud hκ hξ0 hb₀.le mexp hfd hCG X hD hG
  -- sum over the cells
  have hint_cell : ∀ κ ∈ cands d u a T j, Integrable (fun X =>
      wQ u a T j κ X * Lsm u j X ^ 2 * P1 X + wQ u a T j κ X * Lsm u j X ^ 2 * P2 X) P :=
    fun κ hκ => integrable_of_vanish hFin hfc
      (((hwc κ hκ).mul hP1c).add ((hwc κ hκ).mul hP2c))
      fun X hX => by rw [hP1z X hX, hP2z X hX]; simp
  have hint4 : Integrable (fun X => 4 * (P1 X + P2 X)) P :=
    integrable_of_vanish hFin hfc (continuous_const.mul (hP1c.add hP2c))
      fun X hX => by rw [hP1z X hX, hP2z X hX, add_zero, mul_zero]
  have hptw : ∀ X, ∑ κ ∈ cands d u a T j,
      (wQ u a T j κ X * Lsm u j X ^ 2 * P1 X + wQ u a T j κ X * Lsm u j X ^ 2 * P2 X) ≤
      4 * (P1 X + P2 X) := by
    intro X
    have e : ∑ κ ∈ cands d u a T j,
        (wQ u a T j κ X * Lsm u j X ^ 2 * P1 X + wQ u a T j κ X * Lsm u j X ^ 2 * P2 X) =
        (∑ κ ∈ cands d u a T j, wQ u a T j κ X) * (Lsm u j X ^ 2 * (P1 X + P2 X)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun κ _ => by ring
    rw [e]
    have hwsum : ∑ κ ∈ cands d u a T j, wQ u a T j κ X ≤ Real.exp (-Lsm u j X) := by
      unfold wQ
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (sum_pQ_le_one u a T j X)
    have hL0 : 0 ≤ Lsm u j X :=
      zero_le_one.trans ((one_le_Locc u j X).trans (Locc_le_Lsm u hN1 j X))
    have h4 := sq_mul_exp_neg_le hL0
    have hPP := add_nonneg (hP10 X) (hP20 X)
    calc (∑ κ ∈ cands d u a T j, wQ u a T j κ X) * (Lsm u j X ^ 2 * (P1 X + P2 X))
        ≤ Real.exp (-Lsm u j X) * (Lsm u j X ^ 2 * (P1 X + P2 X)) :=
          mul_le_mul_of_nonneg_right hwsum (by positivity)
      _ = (Lsm u j X ^ 2 * Real.exp (-Lsm u j X)) * (P1 X + P2 X) := by ring
      _ ≤ 4 * (P1 X + P2 X) := mul_le_mul_of_nonneg_right h4 hPP
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← integral_finsetSum _ hint_cell]
  refine (integral_mono (integrable_finsetSum _ hint_cell) hint4 hptw).trans ?_
  -- the integral of the densities
  have hfn : HasCompactSupport fun X => ‖fderiv ℝ f X‖ := (hfc.fderiv (𝕜 := ℝ)).norm
  have iA : Integrable (fun X => |f X| * ‖fderiv ℝ f X‖) P :=
    integrable_of_vanish hFin hfc ((continuous_abs.comp hfcont).mul hDc) fun X hX => by
      obtain ⟨h1, h2⟩ := hvan X hX; simp [h1, h2]
  have iB : Integrable (fun X => f X ^ 2) P :=
    integrable_of_vanish hFin hfc (hfcont.pow 2) fun X hX => by
      obtain ⟨h1, -⟩ := hvan X hX; simp [h1]
  have iC : Integrable (fun X => ‖fderiv ℝ f X‖ ^ 2) P :=
    integrable_of_vanish hFin hfc (hDc.pow 2) fun X hX => by
      obtain ⟨-, h2⟩ := hvan X hX; simp [h2]
  have hE00 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hEn0 : 0 ≤ PhysicalEnergy P f := by
    rw [physicalEnergy_eq]; exact integral_nonneg fun X => sq_nonneg _
  have hX1 : ∫ X, |f X| * ‖fderiv ℝ f X‖ ∂P ≤
      √(∫ X, f X ^ 2 ∂P) * √(PhysicalEnergy P f) := by
    have := integral_abs_mul_le hFin hfcont hfc hDc hfn
    simp only [abs_norm] at this
    rw [physicalEnergy_eq]
    exact this
  have hint_eq : ∫ X, 4 * (P1 X + P2 X) ∂P =
      4 * (2 * CW * √(2 * Cchi d u)) * side j * √(mr N u j) *
          ∫ X, |f X| * ‖fderiv ℝ f X‖ ∂P +
        ((4 * (2 * CW * CG) * JJ j ^ 3 + 4 * (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2)) * JJ j ^ 6) *
            ∫ X, f X ^ 2 ∂P +
          4 * (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) * mr N u j * side j ^ 2 *
            PhysicalEnergy P f) := by
    have e : (fun X => 4 * (P1 X + P2 X)) = fun X =>
        (4 * (2 * CW * √(2 * Cchi d u)) * side j * √(mr N u j)) * (|f X| * ‖fderiv ℝ f X‖) +
          ((4 * (2 * CW * CG) * JJ j ^ 3 +
              4 * (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2)) * JJ j ^ 6) * f X ^ 2 +
            (4 * (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) * mr N u j * side j ^ 2) *
              ‖fderiv ℝ f X‖ ^ 2) := by
      funext X; simp only [hP1, hP2]; ring
    rw [e, integral_add (iA.const_mul _) ((iB.const_mul _).fun_add (iC.const_mul _)),
      integral_add (iB.const_mul _) (iC.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, physicalEnergy_eq]
  rw [hint_eq]
  have hc1 : 0 ≤ 2 * CW * √(2 * Cchi d u) := by positivity
  exact final_arith hc1 (by positivity) (by positivity) (by positivity) hr.le hmm.le
    (JJ_pos j).le hE00 hEn0 hX1

/-- **Test-derivative costs** (source L3153–L3183). -/
theorem testCostStep : TestCostStep := by
  intro d s b B Lam hd hs1 hs2 hb hLam a T η ha hη hηu ξ mexp hξ0 hξ2 CW hCW b₀ hb₀
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 ≤ wholeU d s := by unfold wholeU; positivity
  have hud : wholeU d s < d := by unfold wholeU; linarith
  obtain ⟨CG, hCG, hlog⟩ := exists_logW_bound d hu0
  have hCχ : 0 ≤ Cchi d (wholeU d s) := Cchi_nonneg hud
  have hI : 0 ≤ I1 d ξ := I1_nonneg d ξ
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨4 * ((2 * CW * √(2 * Cchi d (wholeU d s))) + (2 * CW * CG) +
    (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d (wholeU d s))) +
    (b₀ * (8 * d * I1 d ξ) * (CG ^ 2 / 2))), by positivity, ?_⟩
  intro N hN2 β hβ0 hβB V hV f hf hfc j hlo hhi W hW
  have hN1 : 1 ≤ N := by omega
  by_cases hint : Integrable fun x => Real.exp (-V x)
  swap
  · rw [wholeLaw_eq_zero_of_not_integrable hN1 hint]
    simp [PhysicalEnergy]
  have hProb : IsProbabilityMeasure (wholeLaw d N s b β V) :=
    (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (d := d) (N := N) (by omega) hs0
      (by positivity) V hint).1
  have hFin : IsFiniteMeasure (wholeLaw d N s b β V) :=
    ⟨by rw [hProb.measure_univ]; exact ENNReal.one_lt_top⟩
  exact testCost_main hd hN1 hu0 hud a T hCW hb₀ hξ0 mexp hFin hf hfc j hW hCG
    (fun κ X => hlog hN1 a T j κ X)

end RieszPoincare.Providers.WholeRmesoTest
