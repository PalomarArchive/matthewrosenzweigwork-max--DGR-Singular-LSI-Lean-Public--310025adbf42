import RieszPoincare.Providers.BPIC.Interfaces
import RieszPoincare.Providers.BPTest.Main
import RieszPoincare.Providers.BgTest.Main

set_option autoImplicit false

/-!
# Lane I-C, C4 weight and test terms for the BP weights (`BPICWeightTestInst`)

Source L4113–L4115 (with L3628–L3634 and the BP gradient bound L4059–L4083).  For `F = h_Q = f√w_Q`
and `Z = γ∇b` with `|Z(x)| ≤ C_Z r χ(x)` (`BgTest.norm_gField_bgGamma_le_side`, `C_Z = b₀C_aL`;
no bound on `DZ` is used):
`∑_Q 2|E[h_Q⟨∇h_Q, Y_Q⟩]| ≤ 4(1 + C_d)(2C_Z√Cχ + 2C_Z C_S)(r√(m_r E f² ℰ(f)) + J³ E f²)`.

**Copy-adaptation record.**
* `pt_first_bpZ` is copy-adapted from `BPTest.pt_first_bp` (same-root integrated file
  `RieszPoincare/Providers/BPTest/Main.lean`, sha256
  `e277ea1debaa3420935c1b9b51d1d5de8de15307ec90281e1850c0e2ff69a22d`), with the substitutions of
  `BgTest.pt_first_Z`: `hW : FieldProps CW j c W` ↦ `hZ : ∀ x, ‖Z x‖ ≤ C_Z r χ(x)`;
  `norm_W_le` / `norm_W_sq_le` ↦ `hZ` with `χ ≤ 1` (`χ² ≤ χ`), so `2C_W√(2Cχ)` ↦ `2C_Z√Cχ`
  and `4C_W C_S` ↦ `2C_Z C_S`; `dD F (commonField W) X` ↦ `⟪∇F(X), commonField Z X⟫`
  (`BgTest.inner_gradient_eq`).
* `testZ_main_bp` is copy-adapted from `BgTest.testZ_main` (same-root integrated file
  `RieszPoincare/Providers/BgTest/Main.lean`, sha256
  `7d043325d55e0a1288058412bd0ee3962eed017b31ea508d5237bb044c60d8ee`), with the substitutions of
  `BPTest.testCost_main_bp`: `cands` ↦ `boxCells`, `hQ` ↦ `hBP`, `wQ` ↦ `omegaBP`,
  `∑_Q w_Q ≤ e^{−L̃}` ↦ `∑_Q ω_Q ≤ (1 + C_d)e^{−L̃}` (`sum_omegaBP_le`), the `D log w_Q`
  bound `hlog` ↦ the `D√w_Q` bound `hsqrt` (`exists_sqrtW_bound`) plus the `d_Q`-sum bound `hCd`,
  `pt_first_Z` ↦ `pt_first_bpZ`, and the final constant gains the factor `1 + C_d`.
The supporting lemmas (`hBP_mul_fderiv_le`, `sum_chiP_le`, `integrable_of_vanish`,
`integral_abs_mul_le`, `physicalEnergy_eq`, `final_arith_Z`, …) are imported, not copied.
-/

open MeasureTheory Real Filter
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BPIC

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP
open RieszPoincare.Providers.BPInter RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.BPTest
open RieszPoincare.Providers.WholeRmesoTest (GradBd GradBd.mono pos_commonField norm_config_le
  le_sq_of_one_le Cchi Cchi_nonneg sum_chiP_le integrable_of_vanish integral_abs_mul_le
  physicalEnergy_eq)

variable {d N : ℕ}

/-- **First-order cost, pointwise** (conditional helper; copy-adaptation, see the module
docstring).  For any field `Z` with `|Z(x)| ≤ C_Z r χ(x)`:
`2|h_Q⟨∇h_Q, Y⟩| ≤ ω_Q L̃² (2C_Z√Cχ r √m_r |f| ‖Df‖ + 2C_Z C_S J³ f²)`. -/
lemma pt_first_bpZ (hN1 : 1 ≤ N) {u R : ℝ} (hu0 : 0 ≤ u) (hud : u < d) {j : ℕ}
    {κ : Fin d → ℤ} (hκ : κ ∈ boxCells d R j) {CZ : ℝ} (hCZ : 0 ≤ CZ)
    {Z : OneParticle d → OneParticle d}
    (hZ : ∀ x, ‖Z x‖ ≤ CZ * side j * chiP j (cellCenter j κ) x)
    {f : ParticleConfig d N → ℝ} (hfd : Differentiable ℝ f) {CS : ℝ} (hCS : 0 ≤ CS)
    (X : ParticleConfig d N)
    {Ds : ParticleConfig d N →L[ℝ] ℝ} (hDs : HasFDerivAt (fun X => sqrtWBP u R j κ X) Ds X)
    (hG : GradBd Ds ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) *
      (CS * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j))) :
    2 * |hBP u R j κ f X * ⟪gradient (hBP u R j κ f) X, commonField Z X⟫| ≤
      omegaBP u R j κ X * Lsm u j X ^ 2 *
        ((2 * CZ * √(Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
          (2 * CZ * CS) * JJ j ^ 3 * f X ^ 2) := by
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
  set Y := commonField Z X
  have hZi : ∀ x, ‖Z x‖ ≤ CZ * side j := fun x => by
    have h1 := WholeRmesoTest.chiP_le_one j (cellCenter j κ) x
    have h0 : 0 ≤ CZ * side j := by positivity
    calc ‖Z x‖ ≤ CZ * side j * chiP j (cellCenter j κ) x := hZ x
      _ ≤ CZ * side j * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ = CZ * side j := mul_one _
  have hZsq : ∀ x, ‖Z x‖ ^ 2 ≤ CZ ^ 2 * side j ^ 2 * chiP j (cellCenter j κ) x := fun x => by
    have h1 := WholeRmesoTest.chiP_le_one j (cellCenter j κ) x
    have h0 := WholeRmesoTest.chiP_nonneg j (cellCenter j κ) x
    have hz := pow_le_pow_left₀ (norm_nonneg _) (hZ x) 2
    have hc : 0 ≤ CZ ^ 2 * side j ^ 2 := by positivity
    calc ‖Z x‖ ^ 2 ≤ (CZ * side j * chiP j (cellCenter j κ) x) ^ 2 := hz
      _ = CZ ^ 2 * side j ^ 2 * (chiP j (cellCenter j κ) x * chiP j (cellCenter j κ) x) := by
          ring
      _ ≤ CZ ^ 2 * side j ^ 2 * (chiP j (cellCenter j κ) x * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h0) hc
      _ = _ := by ring
  have hYi : ∀ i, ‖ParticlePosition Y i‖ ≤ CZ * side j := fun i => by
    rw [pos_commonField]; exact hZi _
  have hYn : ‖Y‖ ≤ CZ * side j * L * √(Cχ * mr N u j) := by
    have hsq : ∑ i, ‖ParticlePosition Y i‖ ^ 2 ≤
        (CZ * side j * L) ^ 2 * (Cχ * mr N u j) := by
      calc ∑ i, ‖ParticlePosition Y i‖ ^ 2
          ≤ ∑ i, CZ ^ 2 * side j ^ 2 * chiP j (cellCenter j κ) (ParticlePosition X i) :=
            Finset.sum_le_sum fun i _ => by
              rw [pos_commonField]; exact hZsq _
        _ = CZ ^ 2 * side j ^ 2 *
            ∑ i, chiP j (cellCenter j κ) (ParticlePosition X i) := by rw [Finset.mul_sum]
        _ ≤ CZ ^ 2 * side j ^ 2 * (Cχ * (Locc u j X * mr N u j)) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ CZ ^ 2 * side j ^ 2 * (Cχ * (L ^ 2 * mr N u j)) := by gcongr
        _ = _ := by ring
    refine (norm_config_le hsq).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hG0 : 0 ≤ CS * JJ j ^ 3 * L * (2 : ℝ) ^ j := by have := JJ_pos j; positivity
  have h := hBP_mul_fderiv_le hκ (hfd X) hDs hG0 hG Y hYn (by positivity) hYi
  rw [BgTest.inner_gradient_eq]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hsq : √(Cχ * mr N u j) = √Cχ * √(mr N u j) := Real.sqrt_mul hCχ _
  rw [hsq]
  set om := omegaBP u R j κ X
  have eq : 2 * (om * (|f X| * ‖fderiv ℝ f X‖ *
      (CZ * side j * L * (√Cχ * √(mr N u j))) +
      f X ^ 2 * (CS * JJ j ^ 3 * L * 2 ^ j * (CZ * side j)))) =
      om * L * ((2 * CZ * √Cχ) * side j * √(mr N u j) *
        (|f X| * ‖fderiv ℝ f X‖) + (2 * CZ * CS) * JJ j ^ 3 * f X ^ 2) := by
    linear_combination (2 * om * f X ^ 2 * CS * JJ j ^ 3 * L * CZ) * e2j
  rw [eq]
  have hw : 0 ≤ om := omegaBP_nonneg u R j κ X
  have hP0 : 0 ≤ (2 * CZ * √Cχ) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (2 * CZ * CS) * JJ j ^ 3 * f X ^ 2 := by
    have := Real.sqrt_nonneg Cχ; have := Real.sqrt_nonneg (mr N u j); have := JJ_pos j
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_sq_of_one_le hL1) hw) hP0

/-- **Summed first-order bound for the BP weights** (conditional helper; copy-adaptation, see
the module docstring).  For any finite `P` and fields `Z κ` with `|Z κ (x)| ≤ C_Z r χ_κ(x)`:
`∑_Q 2|E[h_Q⟨∇h_Q, Y_Q⟩]| ≤ 4((1+C_d)2C_Z√Cχ + (1+C_d)2C_Z C_S)(r√(m_r E f² ℰ) + J³ E f²)`. -/
theorem testZ_main_bp (hN1 : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hud : u < d) (R : ℝ)
    {CZ : ℝ} (hCZ : 0 ≤ CZ)
    {P : Measure (ParticleConfig d N)} (hFin : IsFiniteMeasure P)
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : ℕ)
    {Z : (Fin d → ℤ) → OneParticle d → OneParticle d}
    (hZ : ∀ κ x, ‖Z κ x‖ ≤ CZ * side j * chiP j (cellCenter j κ) x) {CS : ℝ} (hCS : 0 ≤ CS)
    {Cd : ℝ} (hCd0 : 0 ≤ Cd)
    (hsqrt : ∀ (κ : Fin d → ℤ) (X : ParticleConfig d N), ∃ D,
      HasFDerivAt (fun X => sqrtWBP u R j κ X) D X ∧
      GradBd D ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) *
        (CS * JJ j ^ 3 * Locc u j X * (2 : ℝ) ^ j)))
    (hCd : ∀ X : ParticleConfig d N,
      ∑ κ ∈ boxCells d R j, (dQ u j κ X + dQ u j κ X ^ 2) ≤ Cd) :
    ∑ κ ∈ boxCells d R j,
        2 * |∫ X, hBP u R j κ f X *
          ⟪gradient (hBP u R j κ f) X, commonField (Z κ) X⟫ ∂P| ≤
      4 * ((1 + Cd) * (2 * CZ * √(Cchi d u)) + (1 + Cd) * (2 * CZ * CS)) *
          (side j * √(mr N u j * (∫ X, f X ^ 2 ∂P) * PhysicalEnergy P f) +
            JJ j ^ 3 * ∫ X, f X ^ 2 ∂P) := by
  have hr := side_pos j
  have hmm := mr_pos (by omega : 0 < N) u j
  have hCχ := Cchi_nonneg hud
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hfd : Differentiable ℝ f := hf1.differentiable one_ne_zero
  have hfcont : Continuous f := hf1.continuous
  have hDc : Continuous fun X => ‖fderiv ℝ f X‖ := (hf1.continuous_fderiv one_ne_zero).norm
  have hvan : ∀ X ∉ tsupport f, f X = 0 ∧ fderiv ℝ f X = 0 := fun X hX =>
    ⟨image_eq_zero_of_notMem_tsupport hX, fderiv_of_notMem_tsupport ℝ hX⟩
  have hdata : ∀ (κ : Fin d → ℤ) (X : ParticleConfig d N), ∃ D,
      HasFDerivAt (fun X => sqrtWBP u R j κ X) D X ∧
        GradBd D ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) *
          (CS * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j)) := fun κ X => by
    obtain ⟨D, hD, hDb⟩ := hsqrt κ X
    refine ⟨D, hD, hDb.mono ?_⟩
    have h0 : 0 ≤ sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X :=
      add_nonneg (sqrtWBP_nonneg u R j κ X)
        (mul_nonneg (Real.exp_pos _).le (dQ_nonneg u j κ X))
    have := Locc_le_Lsm u hN1 j X
    have : 0 ≤ CS * JJ j ^ 3 := by have := JJ_pos j; positivity
    refine mul_le_mul_of_nonneg_left ?_ h0
    gcongr
  set P1 : ParticleConfig d N → ℝ := fun X =>
    (2 * CZ * √(Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (2 * CZ * CS) * JJ j ^ 3 * f X ^ 2 with hP1
  have hP1c : Continuous P1 :=
    (continuous_const.mul ((continuous_abs.comp hfcont).mul hDc)).add
      (continuous_const.mul (hfcont.pow 2))
  have hP1z : ∀ X ∉ tsupport f, P1 X = 0 := fun X hX => by
    obtain ⟨h1, h2⟩ := hvan X hX; simp [hP1, h1, h2]
  have hP10 : ∀ X, 0 ≤ P1 X := fun X => by
    have := Real.sqrt_nonneg (Cchi d u); have := Real.sqrt_nonneg (mr N u j)
    have := JJ_pos j
    simp only [hP1]; positivity
  have hwc : ∀ κ : Fin d → ℤ,
      Continuous fun X : ParticleConfig d N => omegaBP u R j κ X * Lsm u j X ^ 2 := fun κ =>
    (continuous_omegaBP u R j κ).mul ((contDiff_Lsm u j (n := 0)).continuous.pow 2)
  have hint_cell : ∀ κ : Fin d → ℤ,
      Integrable (fun X => omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X) P := fun κ =>
    integrable_of_vanish hFin hfc ((hwc κ).mul hP1c) fun X hX => by rw [hP1z X hX, mul_zero]
  -- per-cell bound
  have hcell : ∀ κ ∈ boxCells d R j,
      2 * |∫ X, hBP u R j κ f X *
          ⟪gradient (hBP u R j κ f) X, commonField (Z κ) X⟫ ∂P| ≤
        ∫ X, omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X ∂P := by
    intro κ hκ
    calc 2 * |∫ X, hBP u R j κ f X * ⟪gradient (hBP u R j κ f) X, commonField (Z κ) X⟫ ∂P|
        ≤ 2 * ∫ X, |hBP u R j κ f X * ⟪gradient (hBP u R j κ f) X, commonField (Z κ) X⟫|
            ∂P := mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
      _ = ∫ X, 2 * |hBP u R j κ f X * ⟪gradient (hBP u R j κ f) X, commonField (Z κ) X⟫|
            ∂P := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun X => by positivity)
          (hint_cell κ) (Eventually.of_forall fun X => by
            obtain ⟨D, hD, hG⟩ := hdata κ X
            exact pt_first_bpZ hN1 hu0 hud hκ hCZ (hZ κ) hfd hCS X hD hG)
  -- sum over the cells
  have hint4 : Integrable (fun X => (4 * (1 + Cd)) * P1 X) P :=
    integrable_of_vanish hFin hfc (continuous_const.mul hP1c)
      fun X hX => by rw [hP1z X hX, mul_zero]
  have hptw : ∀ X, ∑ κ ∈ boxCells d R j, omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X ≤
      (4 * (1 + Cd)) * P1 X := by
    intro X
    have e : ∑ κ ∈ boxCells d R j, omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X =
        (∑ κ ∈ boxCells d R j, omegaBP u R j κ X) * (Lsm u j X ^ 2 * P1 X) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun κ _ => by ring
    rw [e]
    have hwsum := sum_omegaBP_le hCd X
    have hL0 : 0 ≤ Lsm u j X :=
      zero_le_one.trans ((one_le_Locc u j X).trans (Locc_le_Lsm u hN1 j X))
    have h4 := sq_mul_exp_neg_le hL0
    have hPP := hP10 X
    calc (∑ κ ∈ boxCells d R j, omegaBP u R j κ X) * (Lsm u j X ^ 2 * P1 X)
        ≤ Real.exp (-Lsm u j X) * (1 + Cd) * (Lsm u j X ^ 2 * P1 X) :=
          mul_le_mul_of_nonneg_right hwsum (by positivity)
      _ = (Lsm u j X ^ 2 * Real.exp (-Lsm u j X)) * ((1 + Cd) * P1 X) := by ring
      _ ≤ 4 * ((1 + Cd) * P1 X) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (4 * (1 + Cd)) * P1 X := by ring
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← integral_finsetSum _ fun κ _ => hint_cell κ]
  refine (integral_mono (integrable_finsetSum _ fun κ _ => hint_cell κ) hint4 hptw).trans ?_
  -- the integral of the density
  have hfn : HasCompactSupport fun X => ‖fderiv ℝ f X‖ := (hfc.fderiv (𝕜 := ℝ)).norm
  have iA : Integrable (fun X => |f X| * ‖fderiv ℝ f X‖) P :=
    integrable_of_vanish hFin hfc ((continuous_abs.comp hfcont).mul hDc) fun X hX => by
      obtain ⟨h1, h2⟩ := hvan X hX; simp [h1, h2]
  have iB : Integrable (fun X => f X ^ 2) P :=
    integrable_of_vanish hFin hfc (hfcont.pow 2) fun X hX => by
      obtain ⟨h1, -⟩ := hvan X hX; simp [h1]
  have hE00 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hX1 : ∫ X, |f X| * ‖fderiv ℝ f X‖ ∂P ≤
      √(∫ X, f X ^ 2 ∂P) * √(PhysicalEnergy P f) := by
    have := integral_abs_mul_le hFin hfcont hfc hDc hfn
    simp only [abs_norm] at this
    rw [physicalEnergy_eq]
    exact this
  set K := 1 + Cd with hKdef
  have hK : 0 ≤ K := by linarith
  have hint_eq : ∫ X, (4 * K) * P1 X ∂P =
      4 * (K * (2 * CZ * √(Cchi d u))) * side j * √(mr N u j) *
          ∫ X, |f X| * ‖fderiv ℝ f X‖ ∂P +
        4 * (K * (2 * CZ * CS)) * JJ j ^ 3 * ∫ X, f X ^ 2 ∂P := by
    have e : (fun X => (4 * K) * P1 X) = fun X =>
        (4 * (K * (2 * CZ * √(Cchi d u))) * side j * √(mr N u j)) * (|f X| * ‖fderiv ℝ f X‖) +
          (4 * (K * (2 * CZ * CS)) * JJ j ^ 3) * f X ^ 2 := by
      funext X; simp only [hP1]; ring
    rw [e, integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hint_eq]
  have hc1 : 0 ≤ K * (2 * CZ * √(Cchi d u)) := by positivity
  exact BgTest.final_arith_Z hc1 (by positivity) hr.le hmm.le (JJ_pos j).le hE00 hX1

/-- **C4 (weights and test) instance proved.** -/
theorem bpICWeightTestInst : BPICWeightTestInst := by
  intro n s bds hn hPar L α ξ hL hξ0 hξ2 b₀ hb₀
  obtain ⟨hd, hs1, hs2, _⟩ := hPar
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hu : wholeU (n + 1) s = (((n + 1 : ℕ) : ℝ) + s) / 2 := rfl
  have hu0 : 0 ≤ wholeU (n + 1) s := by rw [hu]; linarith
  have hud : wholeU (n + 1) s < ((n + 1 : ℕ) : ℝ) := by rw [hu]; linarith
  obtain ⟨Ca, hCa, haL, -⟩ := RieszPoincare.Providers.WholeRmesoDrift.rshearStep n hn ξ hξ0 hξ2
  obtain ⟨Cθ, hθ0, hθ⟩ := exists_bound_deriv_selTheta
  obtain ⟨CS, hCS, hsq⟩ := exists_sqrtW_bound (n + 1) hu0 hθ0 hθ
  set Cd := (Cθ + Cθ ^ 2) * (((2 * (n + 1) + 5 : ℕ) : ℝ) ^ (n + 1) *
    Real.exp (wholeU (n + 1) s ^ 2 / 2)) with hCddef
  have hCd0 : 0 ≤ Cd := by positivity
  have hCZ : 0 ≤ b₀ * Ca * L := by positivity
  have hCχ := Cchi_nonneg hud
  refine ⟨4 * ((1 + Cd) * (2 * (b₀ * Ca * L) * √(Cchi (n + 1) (wholeU (n + 1) s))) +
    (1 + Cd) * (2 * (b₀ * Ca * L) * CS)), by positivity, ?_⟩
  intro N hN2 P hP b hb f hf hfc R mexp j
  have hN1 : 1 ≤ N := by omega
  have hlam : 0 < lamJ mexp j :=
    div_pos (pow_pos (JJ_pos j) _) (WholeRmeso.side_pos j)
  obtain ⟨ha0, haC⟩ := haL (lamJ mexp j) hlam
  exact testZ_main_bp (d := n + 1) hN1 hu0 hud R hCZ hP hf hfc j
    (Z := fun κ => BgIbp.gField (BgZone.bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
      (cellCenter j κ)) b)
    (fun κ x => BgTest.norm_gField_bgGamma_le_side hb hb₀.le hξ0.le hCa ha0 haC x) hCS hCd0
    (fun κ X => hsq hN1 R j κ X) (fun X => sum_dQ_le hθ0 hθ hu0 hN1 R j X)

end RieszPoincare.Providers.BPIC
