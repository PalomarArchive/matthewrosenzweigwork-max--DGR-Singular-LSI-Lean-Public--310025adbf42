import RieszPoincare.Providers.BgZone.Basic

set_option autoImplicit false

/-!
# `pBgLocal_of_parts : PBgZoneStep → PBgTestStep → PBgOneBodyStep → PBgLocalStep`


source L3602–L3649).  For every window cell `Q = (j, κ)`, with `F = h_Q = f√w_Q` and
`γ = q a_λ χ_Q`:

1. `bgCell = ∑ᵢ ∇b·W + ∑ᵢ gSecond γ b` pointwise (`bgCell_eq`);
2. `eq:eu-background-ibp` with the `Z·∇V₀` term separate (`BgIbp.gbg_identity_split`, all
   terms integrable) gives
   `−E[h_Q² bgCell] = (−E[h_Q²∑∇b·W] − E[h_Q²∑Z·∇V₀] + E[h_Q²∑Z·u] + ½E[h_Q²∑∇γ·∇b])
      + 2E[h_Q⟨∇h_Q,Y⟩] − E[h_Q²⟨∇(βH),Y⟩]`;
3. the pair term is bounded per cell by `PBgZoneStep` (gain + `C B m_r(…) E[h_Q² L♯²]`), and
   `∑_Q E[h_Q² L♯²] ≤ 4 E f²` (`∑_Q w_Q ≤ e^{−L♯}`, `x²e^{−x} ≤ 4`, `sum_hQ_Locc_le`);
4. the test terms are summed by `PBgTestStep` and the one-body terms by `PBgOneBodyStep`.

The non-integrable-`e^{−V}` case is covered because each Prop is stated for the (zero, hence
finite) law as well.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgZone

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `∑_Q E[h_Q² L♯²] ≤ 4 E f²` (`h_Q² = f² w_Q`, `∑_Q w_Q ≤ e^{−L̃} ≤ e^{−L♯}`,
`L♯² e^{−L♯} ≤ 4`). -/
lemma sum_hQ_Locc_le (hN : 1 ≤ N) {u a T : ℝ} (j : ℕ) {P : Measure (ParticleConfig (n + 1) N)}
    (hP : IsFiniteMeasure P) {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    ∑ κ ∈ cands (n + 1) u a T j, ∫ X, hQ u a T j κ f X ^ 2 * Locc u j X ^ 2 ∂P ≤
      4 * ∫ X, f X ^ 2 ∂P := by
  have hI : ∀ κ ∈ cands (n + 1) u a T j,
      Integrable (fun X => hQ u a T j κ f X ^ 2 * Locc u j X ^ 2) P := fun κ hκ =>
    integrable_sq_mul_Locc_sq hN hP (contDiff_hQ hκ hf).continuous
      (hasCompactSupport_hQ u a T j κ hfc) u j
  have hf2 : Integrable (fun X => f X ^ 2) P := by
    have := integrable_sq_mul_cont hP hf.continuous hfc (continuous_const (y := (1 : ℝ)))
    simpa using this
  rw [← integral_finsetSum _ hI, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hI) (hf2.const_mul 4) fun X => ?_
  simp only
  set Lc := Locc u j X
  have hL1 : 1 ≤ Lc := WholeRmeso.one_le_Locc u j X
  have hterm : ∀ κ ∈ cands (n + 1) u a T j, hQ u a T j κ f X ^ 2 * Lc ^ 2 =
      f X ^ 2 * Lc ^ 2 * wQ u a T j κ X := fun κ hκ => by rw [hQ_sq hκ]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hw : ∑ κ ∈ cands (n + 1) u a T j, wQ u a T j κ X ≤ Real.exp (-Lc) := by
    have : ∑ κ ∈ cands (n + 1) u a T j, wQ u a T j κ X =
        Real.exp (-Lsm u j X) * ∑ κ ∈ cands (n + 1) u a T j, pQ u a T j κ X := by
      rw [Finset.mul_sum]; rfl
    rw [this]
    calc Real.exp (-Lsm u j X) * ∑ κ ∈ cands (n + 1) u a T j, pQ u a T j κ X
        ≤ Real.exp (-Lsm u j X) * 1 :=
          mul_le_mul_of_nonneg_left (sum_pQ_le_one u a T j X) (Real.exp_pos _).le
      _ ≤ Real.exp (-Lc) := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by linarith [WholeRmeso.Locc_le_Lsm u hN j X])
  have hE := sq_mul_exp_neg_le (x := Lc) (by linarith)
  calc f X ^ 2 * Lc ^ 2 * ∑ κ ∈ cands (n + 1) u a T j, wQ u a T j κ X
      ≤ f X ^ 2 * Lc ^ 2 * Real.exp (-Lc) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = f X ^ 2 * (Lc ^ 2 * Real.exp (-Lc)) := by ring
    _ ≤ f X ^ 2 * 4 := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _ = 4 * f X ^ 2 := by ring

/-- The final real-number bookkeeping of `pBgLocal_of_parts`. -/
lemma final_bg {SD ST SG SL Co Ct Cz c₁ M m Jrδ Kξ BK E0 R3 X4 J3 J6 : ℝ}
    (hCo : 0 ≤ Co) (hCt : 0 ≤ Ct) (hCz : 0 ≤ Cz) (hm : 0 ≤ m) (hJrδ : 0 ≤ Jrδ) (hKξ : 0 ≤ Kξ)
    (hBK : 0 ≤ BK) (hE0 : 0 ≤ E0) (hR3 : 0 ≤ R3) (hX4 : 0 ≤ X4) (hJ6 : 0 ≤ J6) (hJ : J3 ≤ J6)
    (hD : SD ≤ Co * (m * (Jrδ + Kξ) * E0)) (hT : ST ≤ Ct * (R3 + J3 * E0))
    (hL : SL ≤ 4 * E0) (hM0 : 0 ≤ M) (hM : M ≤ 2 * (m * BK)) :
    SD + ST + (c₁ * SG + Cz * M * SL) ≤
      c₁ * SG + (Co + Ct + 8 * Cz) * (m * (Jrδ + Kξ + BK) * E0 + J6 * E0 + R3 + X4) := by
  set Y := m * (Jrδ + Kξ + BK) * E0 + J6 * E0 + R3 + X4 with hY
  have hA0 : 0 ≤ m * (Jrδ + Kξ + BK) * E0 := by positivity
  have hJE : 0 ≤ J6 * E0 := mul_nonneg hJ6 hE0
  have y1 : m * (Jrδ + Kξ) * E0 ≤ Y := by
    have : m * (Jrδ + Kξ) * E0 ≤ m * (Jrδ + Kξ + BK) * E0 := by
      have : 0 ≤ m * BK * E0 := by positivity
      nlinarith
    linarith
  have y2 : R3 + J3 * E0 ≤ Y := by
    have : J3 * E0 ≤ J6 * E0 := mul_le_mul_of_nonneg_right hJ hE0
    linarith
  have y3 : m * BK * E0 ≤ Y := by
    have : m * BK * E0 ≤ m * (Jrδ + Kξ + BK) * E0 := by
      have : 0 ≤ m * (Jrδ + Kξ) * E0 := by positivity
      nlinarith
    linarith
  have e1 := hD.trans (mul_le_mul_of_nonneg_left y1 hCo)
  have e2 := hT.trans (mul_le_mul_of_nonneg_left y2 hCt)
  have e3 : Cz * M * SL ≤ 8 * Cz * Y := by
    have h1 : Cz * M * SL ≤ Cz * M * (4 * E0) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hCz hM0)
    have h2 : Cz * M * (4 * E0) ≤ Cz * (2 * (m * BK)) * (4 * E0) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hCz) (by positivity)
    have h3 : Cz * (2 * (m * BK)) * (4 * E0) = 8 * Cz * (m * BK * E0) := by ring
    have h4 : 8 * Cz * (m * BK * E0) ≤ 8 * Cz * Y :=
      mul_le_mul_of_nonneg_left y3 (by positivity)
    linarith
  have e4 : (Co + Ct + 8 * Cz) * Y = Co * Y + Ct * Y + 8 * Cz * Y := by ring
  rw [e4]
  linarith

/-- `B m (K^{s+2} r^{u−s} + K^{−ξ} r^{1+u−s}) ≤ 2 m (B K^{s+2} r^{u−s})` (`K ≥ 1`, `r ≤ 1`). -/
lemma zone_err_le {B m K r s u ξ : ℝ} (hB : 0 ≤ B) (hm : 0 ≤ m) (hK : 1 ≤ K) (hr : 0 < r)
    (hr1 : r ≤ 1) (hs : 0 ≤ s) (hξ : 0 ≤ ξ) :
    B * m * (K ^ (s + 2) * r ^ (u - s) + K ^ (-ξ) * r ^ (1 + u - s)) ≤
      2 * (m * (B * K ^ (s + 2) * r ^ (u - s))) := by
  have h1 : K ^ (-ξ) ≤ K ^ (s + 2) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have h2 : r ^ (1 + u - s) ≤ r ^ (u - s) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hK0 : 0 ≤ K ^ (-ξ) := Real.rpow_nonneg (by linarith) _
  have hr0 : 0 ≤ r ^ (1 + u - s) := Real.rpow_nonneg hr.le _
  have h3 : K ^ (-ξ) * r ^ (1 + u - s) ≤ K ^ (s + 2) * r ^ (u - s) :=
    mul_le_mul h1 h2 hr0 (Real.rpow_nonneg (by linarith) _)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h3 (K ^ (s + 2) * r ^ (u - s)))
    (mul_nonneg hB hm)
  linarith

/-- Summation of the per-cell bounds. -/
lemma sum_bound_abstract {ι : Type*} (S : Finset ι) {I D Tt G Lk : ι → ℝ} {c₁ K : ℝ}
    (h : ∀ κ ∈ S, -I κ ≤ D κ + 2 * |Tt κ| + (c₁ * G κ + K * Lk κ)) :
    -∑ κ ∈ S, I κ ≤ ∑ κ ∈ S, D κ + ∑ κ ∈ S, 2 * |Tt κ| +
      (c₁ * ∑ κ ∈ S, G κ + K * ∑ κ ∈ S, Lk κ) := by
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

/-- **`PBgLocalStep`** (`cor:Rperturb#local-background-terms`) from the three sub-lanes. -/
theorem pBgLocal_of_parts (hZ : PBgZoneStep) (hT : PBgTestStep) (hO : PBgOneBodyStep) :
    PBgLocalStep := by
  intro n s b B Lam L α hn hs1 hs2 hb hLam hL hα0 hα1 _hsα a T η ha _hη _hηu ξ mexp c₀ c₁ hξ1
    hξ2 hξα _hmξ hc₀ hc₀1 hc₁ CW hCW b₀ hb₀
  obtain ⟨r₁, hr₁, Cz, hCz, hzone⟩ := hZ n s b B L α hn hs1 hs2 hb hL hα0 hα1 ξ mexp c₀ c₁
    hξ1 hξ2 hξα hc₀ hc₀1 hc₁ b₀ hb₀
  obtain ⟨Ct, hCt, htest⟩ := hT n s L α hn hs1 hs2 hL a T ha ξ mexp hξ1 hξ2 b₀ hb₀
  obtain ⟨δ, hδ, Co, hCo, hone⟩ :=
    hO n s Lam L α hn hs1 hs2 hLam hL a T ha ξ mexp hξ1 hξ2 CW hCW b₀ hb₀
  refine ⟨δ, hδ, r₁, hr₁, Co + Ct + 8 * Cz, by positivity, ?_⟩
  intro N hN2 β hβ0 hβB V₀ w hV₀ hw f hf hfc j _hlo hhi W hW
  have hN1 : 1 ≤ N := by omega
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hB : 0 ≤ B := hβ0.trans hβB
  have hFin : IsFiniteMeasure (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) := by
    by_cases hint : Integrable fun x => Real.exp (-(fun x => V₀ x - w x) x)
    · have hProb := (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (d := n + 1) (N := N)
        (by omega) hs0 (coupling := s * b * β) (by positivity) _ hint).1
      exact ⟨by rw [hProb.measure_univ]; exact ENNReal.one_lt_top⟩
    · rw [wholeLaw_eq_zero_of_not_integrable hN1 hint]; infer_instance
  have hV1 : ContDiff ℝ 1 V₀ := hV₀.1.of_le (by norm_cast)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hw1c : Continuous (fderiv ℝ w) := hw.1.continuous_fderiv (by simp)
  -- one cell
  have hcell : ∀ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
      -∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
          bgCell n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ) w (W κ) X
          ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) ≤
        (-∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) -
          ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
          ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i), gradient w (ParticlePosition X i)⟫
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
          1 / 2 * ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, gAccel (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i) ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
        2 * |∫ X, hQ (wholeU (n + 1) s) a T j κ f X *
          ⟪gradient (hQ (wholeU (n + 1) s) a T j κ f) X,
            commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
              (cellCenter j κ)) w) X⟫ ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)| +
        (c₁ * ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * ((b * β / N) * (b₀ * side j ^ (2 - ξ)) *
            pairGain n s ξ c₀ mexp j (cellCenter j κ) X)
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
          Cz * (B * mr N (wholeU (n + 1) s) j *
            (Kj mexp j ^ (s + 2) * side j ^ (wholeU (n + 1) s - s) +
              Kj mexp j ^ (-ξ) * side j ^ (1 + wholeU (n + 1) s - s))) *
          ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 * Locc (wholeU (n + 1) s) j X ^ 2
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) := by
    intro κ hκ
    have hF1 : ContDiff ℝ 1 (hQ (wholeU (n + 1) s) a T j κ f) :=
      (contDiff_hQ hκ hf).of_le (by norm_cast)
    have hFc := hasCompactSupport_hQ (wholeU (n + 1) s) a T j κ hfc
    have hγ : ContDiff ℝ 1 (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
        (cellCenter j κ)) := (contDiff_bgGamma _ _ _ j _).of_le (by norm_cast)
    obtain ⟨i0, -, -, -, -, -, hid⟩ := gbg_identity_split (N := N) (by omega) hs0
      (coupling := s * b * β) (by positivity) hV1 hw2 hγ hF1 hFc
    have hA : Integrable (fun X => hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
        ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i)))
        (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) :=
      integrable_sq_mul_cont hFin hF1.continuous hFc (continuous_finsetSum _ fun i _ =>
        (hw1c.comp (WholeRmeso.continuous_pos i)).clm_apply
          ((hW κ).1.continuous.comp (WholeRmeso.continuous_pos i)))
    have hsplit : ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
          bgCell n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ) w (W κ) X
          ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) =
        ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
          ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, gSecond (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i) ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) := by
      rw [← integral_add hA i0]
      congr 1; funext X; rw [bgCell_eq, mul_add]
    have hz := hzone N hN2 β hβ0 hβB V₀ w hV1 hw (hQ (wholeU (n + 1) s) a T j κ f) hF1 hFc j
      (cellCenter j κ) hhi
    have habs := le_abs_self (∫ X, hQ (wholeU (n + 1) s) a T j κ f X *
          ⟪gradient (hQ (wholeU (n + 1) s) a T j κ f) X,
            commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
              (cellCenter j κ)) w) X⟫ ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x))
    rw [hsplit]
    linarith [hid, hz, habs]
  -- sum over the cells
  have hsum := sum_bound_abstract _ hcell
  have hD := hone N hN2 _ hFin V₀ w hV₀ hw f hf hfc j W hW
  have hTt := htest N hN2 _ hFin w hw f hf hfc j
  have hL := sum_hQ_Locc_le hN1 (u := wholeU (n + 1) s) (a := a) (T := T) j hFin hf hfc
  have hr := WholeRmeso.side_pos j
  have hr1 : side j ≤ 1 := WholeRmeso.side_le_one j
  have hK1 : 1 ≤ Kj mexp j := one_le_pow₀ (one_le_JJ j)
  have hm0 := mr_nonneg N (wholeU (n + 1) s) j
  have hM := zone_err_le (u := wholeU (n + 1) s) hB hm0 hK1 hr hr1 hs0.le hξ0.le
  have hJ0 := JJ_pos j
  have hE0 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) :=
    integral_nonneg fun X => sq_nonneg _
  have hEn0 : 0 ≤ PhysicalEnergy (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) f :=
    integral_nonneg fun X => sq_nonneg _
  have hK0 : 0 ≤ Kj mexp j := by linarith
  refine hsum.trans (final_bg hCo hCt hCz hm0 (by positivity) (Real.rpow_nonneg hK0 _)
    (by positivity) hE0 (mul_nonneg hr.le (Real.sqrt_nonneg _)) (by positivity) (by positivity)
    (pow_le_pow_right₀ (one_le_JJ j) (by norm_num : 3 ≤ 6)) hD hTt hL (by positivity) hM)

end RieszPoincare.Providers.BgZone
