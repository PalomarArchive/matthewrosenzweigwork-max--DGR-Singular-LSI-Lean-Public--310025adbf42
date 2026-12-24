module

public import RieszPoincare.Providers.SmoothCase.MidTestCost.Pointwise

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middle#test-derivative-costs` (source L1263–L1292)

`testDerivativeCosts : TestDerivativeCostsStmt`.

Route (source L1265–L1292, for the smoothed weight `w̃_Q = e^{-L̃} p_Q`):
`D_v h_Q = √w̃_Q (D_v f + (f/2) D_v log w̃_Q)` (`commonDeriv_hQ`);
`|D_V f| ≤ |∇f| (∑_i |V_i|²)^{1/2}` with `∑_i |V_i|² ≤ C r² L m_r` (`eq:V` + the weighted shell
sum with `σ = 0`); `|D_V log w̃_Q| ≤ sup|V| ∑_i |∇_i log w̃_Q| ≤ C J³ L̃` (`eq:weight`,
`logwS_BB`); `∑_v |D_v f|² ≤ C r^ξ L m_r |∇f|²` and `∑_v |D_v log w̃_Q|² ≤ C r^ξ (∑_i|∇_i log
w̃_Q|)²` (trace part of `eq:cov`, `trace_le`, finite subfamilies then `tsum`).  Summing the
weights `∑_Q w̃_Q L̃^k ≤ C e^{-L̃} L̃^k ≤ C` and Young's inequality
`r√m |f| |∇f| ≤ (f² + r² m |∇f|²)/2` give the bound `C(r² m_r E + J⁶)`, which is dominated by
the stated right side.
-/

open Finset Real MeasureTheory
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MidTestCost

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
  RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.TorusIBP
  RieszPoincare.Providers.TorusKernel RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d N : ℕ}

/-- Pointwise first-order cost:
`|h_Q D_V h_Q| ≤ p_Q (C r² m_r |∇f|² + C J³ f²)`. -/
theorem point_first (hd : 2 ≤ d) {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) {j : ℕ} {κ : Fin d → ℤ}
    {CV Csh : ℝ} (hCV : 0 ≤ CV) (hCsh : 0 ≤ Csh)
    (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d u j X * mr N u j)
    {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : VProps d j κ CV V)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) (X : Configuration d N) :
    |hQ d u j κ f X * commonDeriv V (hQ d u j κ f) X| ≤
      pQ d u j X κ * ((CV ^ 2 * 2 ^ d * Csh) / 2 *
          ((((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N u j * ‖CoordinateGradient f X‖ ^ 2) +
        (1 / 2 + (CV * 2 ^ d * (3 * K1 d u)) / 2) * ((1 + (j : ℝ)) ^ 3 * f X ^ 2)) := by
  obtain ⟨G', hBB, hD⟩ := commonDeriv_hQ hu hN j κ hf X
  obtain ⟨β, hβ0, hβ, hβs⟩ := hBB
  rw [hD V]
  have hd1 : 1 ≤ d := by omega
  have hw := wS_pos u j X κ
  have hLt1 := one_le_LxS u j X
  have hr : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hm := mr_nonneg N u j
  have hK1 := K1_nonneg d u
  have hnW : ‖commonField V X‖ ^ 2 ≤
      (CV ^ 2 * 2 ^ d * Csh) * (((2 : ℝ) ^ j)⁻¹) ^ 2 * Lx d u j X * mr N u j := by
    rw [norm_commonField_sq]
    calc ∑ l, ‖V (X l)‖ ^ 2 ≤ ∑ l, CV ^ 2 * 2 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ 2 *
          chiP d j (cellCenter d j κ) (X l) :=
          sum_le_sum fun l _ => norm_V_sq_le hd hCV hV (X l)
      _ = CV ^ 2 * 2 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ 2 * ∑ l, chiP d j (cellCenter d j κ) (X l) := by
          rw [mul_sum]
      _ ≤ CV ^ 2 * 2 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ 2 * (Csh * Lx d u j X * mr N u j) := by
          gcongr; exact hsh _ X
      _ = _ := by ring
  have hb : |G' (commonField V X)| ≤
      (CV * 2 ^ d * (3 * K1 d u)) * (1 + (j : ℝ)) ^ 3 * LxS d u j X := by
    calc |G' (commonField V X)| ≤ ∑ l, β l * ‖labelProj d N l (commonField V X)‖ := hβ _
      _ = ∑ l, β l * ‖V (X l)‖ := by simp only [labelProj_commonField]
      _ ≤ ∑ l, β l * (CV * 2 ^ d * ((2 : ℝ) ^ j)⁻¹) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (norm_V_le hd1 hCV hV _) (hβ0 l)
      _ = (∑ l, β l) * (CV * 2 ^ d * ((2 : ℝ) ^ j)⁻¹) := by rw [sum_mul]
      _ ≤ (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * LxS d u j X * 2 ^ j) *
          (CV * 2 ^ d * ((2 : ℝ) ^ j)⁻¹) := by gcongr
      _ = _ := by field_simp
  have hJ : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 3 :=
    one_le_pow₀ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  have e1 : hQ d u j κ f X = f X * √(wS d u j X κ) := rfl
  rw [e1]
  exact alg_first (Real.sq_sqrt hw.le) rfl (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith)) (mul_exp_neg_le_one (by linarith))
    (Lx_le_LxS u j X) (pQ_nonneg u j X κ) (norm_nonneg _) (abs_commonDeriv_le V f X)
    (by linarith [hnW]) hb hJ (by positivity) (by positivity) hm

/-- Pointwise second-order cost on finite subfamilies:
`r^{2-ξ} ∑_{v ∈ S} |D_v h_Q|² ≤ p_Q (C r² m_r |∇f|² + C J⁶ f²)`. -/
theorem point_family {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) {j : ℕ} {κ : Fin d → ℤ}
    {ξ R Ctr Csh : ℝ} (hCtr : 0 ≤ Ctr) (hCsh : 0 ≤ Csh)
    (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d u j X * mr N u j)
    (htr : ∀ (S : Finset (LocIdx d R)) (x : UnitAddTorus (Fin d)),
      ∑ v ∈ S, ‖locField d j (cellCenter d j κ) ξ R v x‖ ^ 2 ≤
        Ctr * (((2 : ℝ) ^ j)⁻¹) ^ ξ * chiP d j (cellCenter d j κ) x)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) (X : Configuration d N)
    (S : Finset (LocIdx d R)) :
    (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ) *
        ∑ v ∈ S, commonDeriv (locField d j (cellCenter d j κ) ξ R v) (hQ d u j κ f) X ^ 2 ≤
      pQ d u j X κ * (2 * Ctr * Csh *
          ((((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N u j * ‖CoordinateGradient f X‖ ^ 2) +
        (3 * K1 d u) ^ 2 * Ctr * (((1 + (j : ℝ)) ^ 3) ^ 2 * f X ^ 2)) := by
  classical
  obtain ⟨G', hBB, hD⟩ := commonDeriv_hQ hu hN j κ hf X
  obtain ⟨β, hβ0, hβ, hβs⟩ := hBB
  set v := locField d j (cellCenter d j κ) ξ R
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set g := ‖CoordinateGradient f X‖
  set ρ := r ^ ξ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hr0.le _
  set a : LocIdx d R → ℝ := fun i => commonDeriv (v i) f X
  set b : LocIdx d R → ℝ := fun i => G' (commonField (v i) X)
  have hw := wS_pos u j X κ
  have hLt1 := one_le_LxS u j X
  have hL1 := one_le_Lx u j X
  have hK1 := K1_nonneg d u
  have hm := mr_nonneg N u j
  have hχ : ∀ l, Ctr * ρ * chiP d j (cellCenter d j κ) (X l) ≤ Ctr * ρ := fun l => by
    have := chiP_le_one j (cellCenter d j κ) (X l)
    have h0 : 0 ≤ Ctr * ρ := mul_nonneg hCtr hρ0
    nlinarith
  have hrw : ∑ i ∈ S, commonDeriv (v i) (hQ d u j κ f) X ^ 2 =
      ∑ i ∈ S, (√(wS d u j X κ) * (a i + f X / 2 * b i)) ^ 2 :=
    sum_congr rfl fun i _ => by rw [hD (v i)]
  rw [hrw]
  have h1 := sum_sq_D_le S a b (e := √(wS d u j X κ)) (f := f X) (Real.sq_sqrt hw.le)
  -- `∑ a_v²`
  have hSA : ∑ i ∈ S, a i ^ 2 ≤ g ^ 2 * (Ctr * ρ * (Csh * Lx d u j X * mr N u j)) := by
    calc ∑ i ∈ S, a i ^ 2 ≤ ∑ i ∈ S, g ^ 2 * ∑ l, ‖v i (X l)‖ ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [← norm_commonField_sq]
          have := abs_commonDeriv_le (v i) f X
          rw [← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = g ^ 2 * ∑ l, ∑ i ∈ S, ‖v i (X l)‖ ^ 2 := by rw [← mul_sum, sum_comm]
      _ ≤ g ^ 2 * ∑ l, Ctr * ρ * chiP d j (cellCenter d j κ) (X l) := by
          gcongr with l; exact htr S (X l)
      _ = g ^ 2 * (Ctr * ρ * ∑ l, chiP d j (cellCenter d j κ) (X l)) := by rw [← mul_sum]
      _ ≤ g ^ 2 * (Ctr * ρ * (Csh * Lx d u j X * mr N u j)) := by
          gcongr; exact hsh _ X
  -- `∑ b_v²`
  have hSB : ∑ i ∈ S, b i ^ 2 ≤
      (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * LxS d u j X * 2 ^ j) ^ 2 * (Ctr * ρ) := by
    have hbi : ∀ i, b i ^ 2 ≤ (∑ l, β l) * ∑ l, β l * ‖v i (X l)‖ ^ 2 := by
      intro i
      have h2 : |b i| ≤ ∑ l, β l * ‖v i (X l)‖ := by
        have := hβ (commonField (v i) X)
        simpa only [labelProj_commonField] using this
      have h3 : b i ^ 2 ≤ (∑ l, β l * ‖v i (X l)‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      refine h3.trans (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => hβ0 l)
        (fun l _ => mul_nonneg (hβ0 l) (sq_nonneg _)) fun l _ => le_of_eq (by ring))
    have hsum0 : 0 ≤ ∑ l, β l := sum_nonneg fun l _ => hβ0 l
    calc ∑ i ∈ S, b i ^ 2 ≤ ∑ i ∈ S, (∑ l, β l) * ∑ l, β l * ‖v i (X l)‖ ^ 2 :=
          sum_le_sum fun i _ => hbi i
      _ = (∑ l, β l) * ∑ l, β l * ∑ i ∈ S, ‖v i (X l)‖ ^ 2 := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]
      _ ≤ (∑ l, β l) * ∑ l, β l * (Ctr * ρ) := by
          gcongr with l
          · exact hβ0 l
          · exact (htr S (X l)).trans (hχ l)
      _ = (∑ l, β l) ^ 2 * (Ctr * ρ) := by rw [← sum_mul]; ring
      _ ≤ _ := by gcongr
  have hcρ : r ^ (2 - ξ) * ρ = r ^ 2 := by
    rw [← Real.rpow_add hr0, show 2 - ξ + ξ = (2 : ℝ) by ring, Real.rpow_two]
  have hrq : r * 2 ^ j = 1 := by rw [hr]; field_simp
  calc r ^ (2 - ξ) * ∑ i ∈ S, (√(wS d u j X κ) * (a i + f X / 2 * b i)) ^ 2
      ≤ r ^ (2 - ξ) * (wS d u j X κ * (2 * ∑ i ∈ S, a i ^ 2 + f X ^ 2 / 2 * ∑ i ∈ S, b i ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)
    _ ≤ _ := alg_family rfl (Real.exp_pos _).le
        ((mul_le_mul_of_nonneg_left (Lx_le_LxS u j X) (Real.exp_pos _).le).trans
          (mul_exp_neg_le_one (by linarith)))
        (sq_mul_exp_neg_le_two (by linarith)) (pQ_nonneg u j X κ) (Real.rpow_nonneg hr0.le _)
        hSA hSB hcρ hrq hCtr hCsh hm

/-! ### Integration -/

/-- The dominating integrand `α |∇f|² + γ f²`. -/
noncomputable def domInt (α γ : ℝ) (f : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  α * ‖CoordinateGradient f X‖ ^ 2 + γ * f X ^ 2

lemma integrable_domInt {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P] (α γ : ℝ) :
    Integrable (domInt α γ f) P := by
  obtain ⟨hgm, Cg, hCg⟩ := Mollify.coordinateGradient_sq_bounded hf
  have hgi : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    Integrable.of_bound hgm.aestronglyMeasurable Cg
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hCg X)
  exact (hgi.const_mul α).add ((integrable_sq_of_smoothCore hf P).const_mul γ)

lemma integrable_pQ_domInt {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P] (u : ℝ) {j : ℕ} {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d j) (α γ : ℝ) :
    Integrable (fun X => pQ d u j X κ * domInt α γ f X) P := by
  refine (integrable_domInt hf P α γ).bdd_mul (c := 1) (continuous_pQ u j κ).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pQ_nonneg u j X κ)]
  exact pQ_le_one u j X hκ

lemma integral_domInt {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P] (α γ : ℝ) :
    ∫ X, domInt α γ f X ∂P = α * energy f P + γ * ∫ X, f X ^ 2 ∂P := by
  obtain ⟨hgm, Cg, hCg⟩ := Mollify.coordinateGradient_sq_bounded hf
  have hgi : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    Integrable.of_bound hgm.aestronglyMeasurable Cg
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hCg X)
  unfold domInt
  rw [integral_add (hgi.const_mul α) ((integrable_sq_of_smoothCore hf P).const_mul γ),
    integral_const_mul, integral_const_mul]

lemma sum_integral_pQ_domInt {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P] (u : ℝ) (j : ℕ) (α γ : ℝ) :
    ∑ κ ∈ cellBox d j, ∫ X, pQ d u j X κ * domInt α γ f X ∂P = ∫ X, domInt α γ f X ∂P := by
  rw [← integral_finsetSum _ fun κ hκ => integrable_pQ_domInt hf P u hκ α γ]
  congr 1
  funext X
  rw [← sum_mul, sum_pQ, one_mul]

lemma dom_le {a1 a2 a3 a4 R J3 G F : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hR : 0 ≤ R) (hG : 0 ≤ G) (hF : 0 ≤ F) (hJ : 0 ≤ J3) :
    (a1 * (R * G) + a2 * (J3 * F) ≤ (a1 + a3) * R * G + (a2 * J3 + a4 * J3 ^ 2) * F) ∧
    (a3 * (R * G) + a4 * (J3 ^ 2 * F) ≤ (a1 + a3) * R * G + (a2 * J3 + a4 * J3 ^ 2) * F) := by
  have e : (a1 + a3) * R * G + (a2 * J3 + a4 * J3 ^ 2) * F =
      (a1 * (R * G) + a2 * (J3 * F)) + (a3 * (R * G) + a4 * (J3 ^ 2 * F)) := by ring
  have p1 : 0 ≤ a1 * (R * G) + a2 * (J3 * F) := by positivity
  have p2 : 0 ≤ a3 * (R * G) + a4 * (J3 ^ 2 * F) := by positivity
  constructor <;> linarith

/-- Per-cube first-order integral. -/
theorem cube_first (hd : 2 ≤ d) {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) {j : ℕ} {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d j) {CV Csh : ℝ} (hCV : 0 ≤ CV) (hCsh : 0 ≤ Csh)
    (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d u j X * mr N u j)
    {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : VProps d j κ CV V)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P] {α γ : ℝ}
    (hdom : ∀ X : Configuration d N, (CV ^ 2 * 2 ^ d * Csh) / 2 *
          ((((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N u j * ‖CoordinateGradient f X‖ ^ 2) +
        (1 / 2 + (CV * 2 ^ d * (3 * K1 d u)) / 2) * ((1 + (j : ℝ)) ^ 3 * f X ^ 2) ≤
          domInt α γ f X) :
    ∫ X, |hQ d u j κ f X * commonDeriv V (hQ d u j κ f) X| ∂P ≤
      ∫ X, pQ d u j X κ * domInt α γ f X ∂P :=
  integral_mono_of_nonneg (ae_of_all _ fun X => abs_nonneg _)
    (integrable_pQ_domInt hf P u hκ α γ) (ae_of_all _ fun X =>
      (point_first hd hu hN hCV hCsh hsh hV hf X).trans
        (mul_le_mul_of_nonneg_left (hdom X) (pQ_nonneg u j X κ)))

/-- Per-cube second-order integral. -/
theorem cube_family {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) {j : ℕ} {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d j) {ξ R Ctr Csh : ℝ} (hCtr : 0 ≤ Ctr) (hCsh : 0 ≤ Csh)
    (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d u j X * mr N u j)
    (htr : ∀ (S : Finset (LocIdx d R)) (x : UnitAddTorus (Fin d)),
      ∑ v ∈ S, ‖locField d j (cellCenter d j κ) ξ R v x‖ ^ 2 ≤
        Ctr * (((2 : ℝ) ^ j)⁻¹) ^ ξ * chiP d j (cellCenter d j κ) x)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P] {α γ : ℝ}
    (hdom : ∀ X : Configuration d N, 2 * Ctr * Csh *
          ((((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N u j * ‖CoordinateGradient f X‖ ^ 2) +
        (3 * K1 d u) ^ 2 * Ctr * (((1 + (j : ℝ)) ^ 3) ^ 2 * f X ^ 2) ≤ domInt α γ f X) :
    (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ) *
        ∫ X, famSq (locField d j (cellCenter d j κ) ξ R) (hQ d u j κ f) X ∂P ≤
      ∫ X, pQ d u j X κ * domInt α γ f X ∂P := by
  have hc0 : 0 < (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ) := Real.rpow_pos_of_pos (by positivity) _
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun X => ?_) (integrable_pQ_domInt hf P u hκ α γ)
    (ae_of_all _ fun X => ?_)
  · exact mul_nonneg hc0.le (tsum_nonneg fun i => sq_nonneg _)
  · set B := pQ d u j X κ * (2 * Ctr * Csh *
          ((((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N u j * ‖CoordinateGradient f X‖ ^ 2) +
        (3 * K1 d u) ^ 2 * Ctr * (((1 + (j : ℝ)) ^ 3) ^ 2 * f X ^ 2)) with hB
    have hfin : ∀ S : Finset (LocIdx d R),
        ∑ i ∈ S, commonDeriv (locField d j (cellCenter d j κ) ξ R i) (hQ d u j κ f) X ^ 2 ≤
          B / (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ) := by
      intro S
      rw [le_div_iff₀ hc0, mul_comm]
      exact point_family hu hN hCtr hCsh hsh htr hf X S
    have ht := Real.tsum_le_of_sum_le (fun i => sq_nonneg _) hfin
    calc (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ) *
          famSq (locField d j (cellCenter d j κ) ξ R) (hQ d u j κ f) X
        ≤ (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ) * (B / (((2 : ℝ) ^ j)⁻¹) ^ (2 - ξ)) :=
          mul_le_mul_of_nonneg_left ht hc0.le
      _ = B := by field_simp
      _ ≤ pQ d u j X κ * domInt α γ f X := mul_le_mul_of_nonneg_left (hdom X) (pQ_nonneg u j X κ)

/-- The final scalar comparison. -/
lemma final_arith {a1 a2 a3 a4 r m E J3 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (h4 : 0 ≤ a4) (hr : 0 ≤ r) (hm : 0 ≤ m) (hE : 0 ≤ E) (hJ : 1 ≤ J3) :
    2 * ((a1 + a3) * (r ^ 2 * m) * E + (a2 * J3 + a4 * J3 ^ 2) * 1) ≤
      2 * (a1 + a2 + a3 + a4) * (r * √(m * E) + J3) +
        2 * (a1 + a2 + a3 + a4) * (r ^ 2 * m * E + J3 ^ 2) := by
  have hJ32 : J3 ≤ J3 ^ 2 := by nlinarith
  have hA : 0 ≤ a1 + a2 + a3 + a4 := by linarith
  have hsq : 0 ≤ 2 * (a1 + a2 + a3 + a4) * (r * √(m * E) + J3) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hr (Real.sqrt_nonneg _)) (by linarith))
  have hX : 0 ≤ r ^ 2 * m * E := by positivity
  have k1 : (a1 + a3) * (r ^ 2 * m) * E ≤ (a1 + a2 + a3 + a4) * (r ^ 2 * m * E) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hX
  have k2 : a2 * J3 ≤ a2 * J3 ^ 2 := mul_le_mul_of_nonneg_left hJ32 h2
  have k3 : (a2 * J3 + a4 * J3 ^ 2) * 1 ≤ (a1 + a2 + a3 + a4) * J3 ^ 2 := by
    have : 0 ≤ (a1 + a3) * J3 ^ 2 := by positivity
    nlinarith
  nlinarith

/-- **`eq:middle#test-derivative-costs`** (L1263–L1292). -/
theorem testDerivativeCosts : TestDerivativeCostsStmt := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hmexp CV hCV
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 ≤ ((d : ℝ) + s) / 2 := by linarith
  have hξ0 : 0 < 2 + s - t := by obtain ⟨-, h2, -⟩ := ht; linarith
  obtain ⟨Csh, hCsh, hsh⟩ := weightedShellSum d hd1 (((d : ℝ) + s) / 2) 0 hu0 le_rfl
    (by linarith)
  obtain ⟨Ctr, hCtr, htr⟩ := trace_le (d := d) hd1 hξ0
  have hK1 := K1_nonneg d (((d : ℝ) + s) / 2)
  have hA1 : 0 ≤ CV ^ 2 * 2 ^ d * Csh / 2 := by positivity
  have hA2 : 0 ≤ 1 / 2 + CV * 2 ^ d * (3 * K1 d (((d : ℝ) + s) / 2)) / 2 := by positivity
  have hA3 : 0 ≤ 2 * Ctr * Csh := by positivity
  have hA4 : 0 ≤ (3 * K1 d (((d : ℝ) + s) / 2)) ^ 2 * Ctr := by positivity
  refine ⟨1, one_pos, 2 * (CV ^ 2 * 2 ^ d * Csh / 2 +
    (1 / 2 + CV * 2 ^ d * (3 * K1 d (((d : ℝ) + s) / 2)) / 2) + 2 * Ctr * Csh +
    (3 * K1 d (((d : ℝ) + s) / 2)) ^ 2 * Ctr), by positivity, ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f j hR V hV
  obtain ⟨hN2, hβ, -, hSR, hf, hf1, -, -, -⟩ := hR
  have hN1 : 1 ≤ N := by omega
  haveI hP : IsProbabilityMeasure (smoothLaw d s a N β b) :=
    smoothLaw_isProbability hd hs hsd ha hβ hSR.1
  have hsh' : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d (((d : ℝ) + s) / 2) j X * mr N (((d : ℝ) + s) / 2) j := by
    intro c X
    simpa [Real.rpow_zero] using hsh N j c X
  have hR0 : 0 < locRad mexp j := by
    unfold locRad
    have : (0 : ℝ) < 1 + (j : ℝ) := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    positivity
  have htr' : ∀ (κ' : Fin d → ℤ) (S : Finset (LocIdx d (locRad mexp j)))
      (x : UnitAddTorus (Fin d)),
      ∑ v ∈ S, ‖locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j) v x‖ ^ 2 ≤
        Ctr * (((2 : ℝ) ^ j)⁻¹) ^ (2 + s - t) * chiP d j (cellCenter d j κ') x := by
    intro κ' S x
    refine (htr j (cellCenter d j κ') (locRad mexp j) hR0 S x).trans ?_
    have := locRad_rpow_le mexp j hξ0.le
    have := chiP_nonneg j (cellCenter d j κ') x
    gcongr
  have hJ : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 3 :=
    one_le_pow₀ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  have hm0 := mr_nonneg N (((d : ℝ) + s) / 2) j
  have hr0 : (0 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hdom := fun X : Configuration d N => dom_le hA1 hA2 hA3 hA4
    (by positivity : (0 : ℝ) ≤ (((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N (((d : ℝ) + s) / 2) j)
    (sq_nonneg ‖CoordinateGradient f X‖) (sq_nonneg (f X)) (by linarith : (0 : ℝ) ≤ (1 + (j : ℝ)) ^ 3)
  have hE0 : 0 ≤ energy f (smoothLaw d s a N β b) := integral_nonneg fun X => sq_nonneg _
  have htotal := sum_le_sum fun κ' hκ' =>
    add_le_add (cube_first hd hu0 hN1 hκ' hCV hCsh hsh' (hV κ') hf (smoothLaw d s a N β b)
        (fun X => (hdom X).1))
      (cube_family hu0 hN1 hκ' hCtr hCsh hsh' (htr' κ') hf (smoothLaw d s a N β b)
        (fun X => (hdom X).2))
  refine htotal.trans ?_
  rw [sum_add_distrib, sum_integral_pQ_domInt hf _ _ j, integral_domInt hf, hf1,
    show (1 + (j : ℝ)) ^ 6 = ((1 + (j : ℝ)) ^ 3) ^ 2 by ring]
  have := final_arith hA1 hA2 hA3 hA4 hr0 hm0 hE0 hJ
  linarith

end RieszPoincare.Providers.SmoothCase.MidTestCost
