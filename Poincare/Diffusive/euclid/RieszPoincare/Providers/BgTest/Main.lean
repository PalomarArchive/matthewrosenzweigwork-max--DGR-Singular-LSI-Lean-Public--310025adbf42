import RieszPoincare.Providers.BgZone.Zone
import RieszPoincare.Providers.WholeRmesoTest.Main

set_option autoImplicit false

/-!
# Lane (c): the C4 test and weight terms of `cor:Rperturb#local-background-terms`
(`BgZone.PBgTestStep`, source L3628–L3634)

`pBgTestStep : PBgTestStep`.  Fix a cell `(j, c)`, `r = side j`, `K = K_j`, `λ = K/r`,
`q = b₀r^{2−ξ}`, `γ = q a_λ χ` (`bgGamma`) and `Z = γ∇b` (`gField`).

* **Pointwise field bound** (`norm_gField_bgGamma_le`): `|Z(x)| ≤ b₀ C_a L r² K^{−ξ} χ(x)`
  from `|Z| ≤ |γ| L` (`norm_gField_le`), `0 ≤ q a_λ ≤ b₀ C_a r² K^{−ξ}` (`qa_le`, `RshearStep`).
  Since `r ≤ 1`, `K ≥ 1`: `|Z(x)| ≤ (b₀ C_a L) r χ(x)` (`norm_gField_bgGamma_le_side`).

* **Pointwise first-order cost** (`pt_first_Z`): for any field `Z` with
  `|Z(x)| ≤ C_Z r χ(x)`, `2|h_Q ⟨∇h_Q, Y⟩| ≤ w_Q L̃² (2C_Z√Cχ r √m_r |f| ‖Df‖ + C_Z C_G J³ f²)`.
* **Summation** (`testZ_main`): integrate, `∑_Q w_Q L̃² ≤ 4`, Cauchy–Schwarz and
  `ℰ(f) = ∫‖Df‖²`, giving `C (r √(m_r E f² ℰ(f)) + J³ E f²)` for every finite law.

**Copy-adaptation record.**  `pt_first_Z` and `testZ_main` are copy-adaptations of `pt_first`
and the first-order half of `testCost_main` in the same-root file
`RieszPoincare/Providers/WholeRmesoTest/Main.lean`
(sha256 `ce1667674c1193f0cf1a0bbb3eef8e5c28fe9f2bc2525dcf829fc399f1414a34`).  Substitutions:
* `hW : FieldProps CW j c W` ↦ `hZ : ∀ x, ‖Z x‖ ≤ CZ * side j * chiP j c x`;
* `norm_W_le` / `norm_W_sq_le` ↦ `hZ` with `chiP_le_one` (`χ² ≤ χ`), so the constant
  `2CW√(2Cχ)` becomes `2CZ√Cχ` and `2CW·CG` becomes `CZ·CG`;
* `dD F (commonField W) X` ↦ `⟪gradient F X, commonField Z X⟫` (bridged by `inner_gradient_eq`);
* the second-order (`famSum`, `pt_second`) half of `testCost_main` is dropped, and
  `cell_integral` / `final_arith` are replaced by their first-order parts.
The supporting lemmas (`hQ_mul_fderiv_le`, `sum_chiP_le`, `exists_logW_bound`,
`integrable_of_vanish`, `integral_abs_mul_le`, `physicalEnergy_eq`, `sq_mul_exp_neg_le`, …)
are imported, not copied.
-/

open MeasureTheory Real Filter
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgTest

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp RieszPoincare.Providers.BgZone
open RieszPoincare.Providers.WholeRmesoTest

/-! ### Pointwise field bound -/

section Field

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- **Field bound** (source L3628–L3631): `|Z(x)| ≤ b₀ C_a L r² K^{−ξ} χ(x)` for
`Z = γ∇b`, `γ = b₀ r^{2−ξ} a_λ χ`. -/
lemma norm_gField_bgGamma_le {ξ L α b₀ Ca : ℝ} {mexp j : ℕ} {c : E n} {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) (hb₀ : 0 ≤ b₀)
    (ha0 : 0 ≤ aLoc n ξ (lamJ mexp j)) (ha : aLoc n ξ (lamJ mexp j) ≤ Ca * lamJ mexp j ^ (-ξ))
    (x : E n) :
    ‖gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w x‖ ≤
      b₀ * Ca * L * side j ^ 2 * Kj mexp j ^ (-ξ) * chiP j c x := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hr := WholeRmeso.side_pos j
  have hK0 : 0 < Kj mexp j := pow_pos (JJ_pos j) _
  have hqa0 : 0 ≤ b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) := by positivity
  have hqa : b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) ≤
      b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) := qa_le hb₀ hK0 j ha
  have hχ := WholeRmesoTest.chiP_nonneg j c x
  have h1 := norm_gField_le (γ := bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) hw.2.1 x
  have hγ : |bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c x| =
      b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) * chiP j c x := by
    unfold bgGamma; exact abs_of_nonneg (by positivity)
  rw [hγ] at h1
  refine h1.trans ?_
  calc b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) * chiP j c x * L
      ≤ b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) * chiP j c x * L := by gcongr
    _ = _ := by ring

/-- The cruder form `|Z(x)| ≤ (b₀ C_a L) r χ(x)` (`r ≤ 1`, `K ≥ 1`, `ξ ≥ 0`). -/
lemma norm_gField_bgGamma_le_side {ξ L α b₀ Ca : ℝ} {mexp j : ℕ} {c : E n} {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) (hb₀ : 0 ≤ b₀) (hξ0 : 0 ≤ ξ) (hCa : 0 ≤ Ca)
    (ha0 : 0 ≤ aLoc n ξ (lamJ mexp j)) (ha : aLoc n ξ (lamJ mexp j) ≤ Ca * lamJ mexp j ^ (-ξ))
    (x : E n) :
    ‖gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w x‖ ≤
      b₀ * Ca * L * side j * chiP j c x := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hr := WholeRmeso.side_pos j
  have hr1 := WholeRmeso.side_le_one j
  have hK1 : 1 ≤ Kj mexp j := one_le_pow₀ (one_le_JJ j)
  have hKξ : Kj mexp j ^ (-ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
  have hKξ0 : 0 ≤ Kj mexp j ^ (-ξ) := Real.rpow_nonneg (by linarith) _
  have hχ := WholeRmesoTest.chiP_nonneg j c x
  have hrK : side j ^ 2 * Kj mexp j ^ (-ξ) ≤ side j := by
    calc side j ^ 2 * Kj mexp j ^ (-ξ) ≤ side j ^ 2 * 1 := by gcongr
      _ ≤ side j := by nlinarith
  refine (norm_gField_bgGamma_le hw hb₀ ha0 ha x).trans ?_
  have hc : 0 ≤ b₀ * Ca * L * chiP j c x := by positivity
  calc b₀ * Ca * L * side j ^ 2 * Kj mexp j ^ (-ξ) * chiP j c x
      = b₀ * Ca * L * chiP j c x * (side j ^ 2 * Kj mexp j ^ (-ξ)) := by ring
    _ ≤ b₀ * Ca * L * chiP j c x * side j := mul_le_mul_of_nonneg_left hrK hc
    _ = _ := by ring

end Field

/-! ### Pointwise first-order cost and summation (copy-adapted from `WholeRmesoTest/Main.lean`) -/

variable {d N : ℕ}

/-- `⟪∇F(X), Y⟫ = DF(X) Y`. -/
lemma inner_gradient_eq (F : ParticleConfig d N → ℝ) (X Y : ParticleConfig d N) :
    ⟪gradient F X, Y⟫ = fderiv ℝ F X Y := by
  simp [gradient]

/-- **First-order cost, pointwise** (conditional helper; copy-adaptation of
`WholeRmesoTest.pt_first`, see the module docstring).  For any field `Z` with
`|Z(x)| ≤ C_Z r χ(x)`:
`2|h_Q ⟨∇h_Q, Y⟩| ≤ w_Q L̃² (2C_Z√Cχ r √m_r |f| ‖Df‖ + C_Z C_G J³ f²)`. -/
lemma pt_first_Z (hN1 : 1 ≤ N) {u a T : ℝ} (hu0 : 0 ≤ u) (hud : u < d) {j : ℕ}
    {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j) {CZ : ℝ} (hCZ : 0 ≤ CZ)
    {Z : OneParticle d → OneParticle d}
    (hZ : ∀ x, ‖Z x‖ ≤ CZ * side j * chiP j (cellCenter j κ) x)
    {f : ParticleConfig d N → ℝ} (hfd : Differentiable ℝ f) {CG : ℝ} (hCG : 0 ≤ CG)
    (X : ParticleConfig d N)
    {D : ParticleConfig d N →L[ℝ] ℝ} (hD : HasFDerivAt (logW u a T j κ) D X)
    (hG : GradBd D (CG * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j)) :
    2 * |hQ u a T j κ f X * ⟪gradient (hQ u a T j κ f) X, commonField Z X⟫| ≤
      wQ u a T j κ X * Lsm u j X ^ 2 *
        ((2 * CZ * √(Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
          (CZ * CG) * JJ j ^ 3 * f X ^ 2) := by
  have hr := WholeRmeso.side_pos j
  have hmm := mr_pos (by omega : 0 < N) u j
  have e2j : (2 : ℝ) ^ j * side j = 1 := by rw [mul_comm]; exact side_mul_two_pow j
  have hCχ := Cchi_nonneg hud
  have hLocc := Locc_le_Lsm u hN1 j X
  have hL1 : 1 ≤ Lsm u j X := (WholeRmeso.one_le_Locc u j X).trans hLocc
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
  have h := hQ_mul_fderiv_le hκ (hfd X) hD hG Y hYn (by positivity) hYi
  rw [inner_gradient_eq]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hsq : √(Cχ * mr N u j) = √Cχ * √(mr N u j) := Real.sqrt_mul hCχ _
  rw [hsq]
  have eq : 2 * (wQ u a T j κ X * (|f X| * ‖fderiv ℝ f X‖ *
      (CZ * side j * L * (√Cχ * √(mr N u j))) +
      f X ^ 2 / 2 * (CG * JJ j ^ 3 * L * 2 ^ j * (CZ * side j)))) =
      wQ u a T j κ X * L * ((2 * CZ * √Cχ) * side j * √(mr N u j) *
        (|f X| * ‖fderiv ℝ f X‖) + (CZ * CG) * JJ j ^ 3 * f X ^ 2) := by
    linear_combination (wQ u a T j κ X * f X ^ 2 * CG * JJ j ^ 3 * L * CZ) * e2j
  rw [eq]
  have hw := (wQ_pos hκ X).le
  have hP0 : 0 ≤ (2 * CZ * √Cχ) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (CZ * CG) * JJ j ^ 3 * f X ^ 2 := by
    have := Real.sqrt_nonneg Cχ; have := Real.sqrt_nonneg (mr N u j); have := JJ_pos j
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_sq_of_one_le hL1) hw) hP0

/-- Final arithmetic of the first-order half (copy-adapted from `WholeRmesoTest.final_arith`). -/
lemma final_arith_Z {c1 c2 r m J X1 E0 En : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hr : 0 ≤ r) (hm : 0 ≤ m) (hJ : 0 ≤ J) (hE0 : 0 ≤ E0)
    (hX1 : X1 ≤ √E0 * √En) :
    4 * c1 * r * √m * X1 + 4 * c2 * J ^ 3 * E0 ≤
      4 * (c1 + c2) * (r * √(m * E0 * En) + J ^ 3 * E0) := by
  have hsq3 : √(m * E0 * En) = √m * √E0 * √En := by
    rw [Real.sqrt_mul (mul_nonneg hm hE0), Real.sqrt_mul hm]
  rw [hsq3]
  have h1 : 0 ≤ r * (√m * √E0 * √En) := by positivity
  have h2 : 0 ≤ J ^ 3 * E0 := by positivity
  have hs : 0 ≤ 4 * c1 * r * √m := by positivity
  have t0 : 4 * c1 * r * √m * X1 ≤ 4 * c1 * (r * (√m * √E0 * √En)) := by
    calc 4 * c1 * r * √m * X1 ≤ 4 * c1 * r * √m * (√E0 * √En) :=
          mul_le_mul_of_nonneg_left hX1 hs
      _ = _ := by ring
  have t1 : 4 * c1 * (r * (√m * √E0 * √En)) ≤ 4 * (c1 + c2) * (r * (√m * √E0 * √En)) :=
    mul_le_mul_of_nonneg_right (by linarith) h1
  have t2 : 4 * c2 * (J ^ 3 * E0) ≤ 4 * (c1 + c2) * (J ^ 3 * E0) :=
    mul_le_mul_of_nonneg_right (by linarith) h2
  have e : 4 * c2 * J ^ 3 * E0 = 4 * c2 * (J ^ 3 * E0) := by ring
  rw [e]
  nlinarith

/-- **Summed first-order bound** (conditional helper; copy-adaptation of the first-order half of
`WholeRmesoTest.testCost_main`, see the module docstring).  For any finite `P` and any fields
`Z κ` with `|Z κ (x)| ≤ C_Z r χ_κ(x)`:
`∑_Q 2|E[h_Q ⟨∇h_Q, Y_Q⟩]| ≤ 4(2C_Z√Cχ + C_Z C_G)(r √(m_r E f² ℰ(f)) + J³ E f²)`. -/
theorem testZ_main (hN1 : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hud : u < d) (a T : ℝ)
    {CZ : ℝ} (hCZ : 0 ≤ CZ)
    {P : Measure (ParticleConfig d N)} (hFin : IsFiniteMeasure P)
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : ℕ)
    {Z : (Fin d → ℤ) → OneParticle d → OneParticle d}
    (hZ : ∀ κ x, ‖Z κ x‖ ≤ CZ * side j * chiP j (cellCenter j κ) x) {CG : ℝ} (hCG : 0 ≤ CG)
    (hlog : ∀ (κ : Fin d → ℤ) (X : ParticleConfig d N), ∃ D, HasFDerivAt (logW u a T j κ) D X ∧
      GradBd D (CG * JJ j ^ 3 * Locc u j X * (2 : ℝ) ^ j)) :
    ∑ κ ∈ cands d u a T j,
        2 * |∫ X, hQ u a T j κ f X *
          ⟪gradient (hQ u a T j κ f) X, commonField (Z κ) X⟫ ∂P| ≤
      4 * ((2 * CZ * √(Cchi d u)) + (CZ * CG)) *
          (side j * √(mr N u j * (∫ X, f X ^ 2 ∂P) * PhysicalEnergy P f) +
            JJ j ^ 3 * ∫ X, f X ^ 2 ∂P) := by
  have hr := WholeRmeso.side_pos j
  have hmm := mr_pos (by omega : 0 < N) u j
  have hCχ := Cchi_nonneg hud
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
    (2 * CZ * √(Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (CZ * CG) * JJ j ^ 3 * f X ^ 2 with hP1
  have hP1c : Continuous P1 :=
    (continuous_const.mul ((continuous_abs.comp hfcont).mul hDc)).add
      (continuous_const.mul (hfcont.pow 2))
  have hP1z : ∀ X ∉ tsupport f, P1 X = 0 := fun X hX => by
    obtain ⟨h1, h2⟩ := hvan X hX; simp [hP1, h1, h2]
  have hP10 : ∀ X, 0 ≤ P1 X := fun X => by
    have := Real.sqrt_nonneg (Cchi d u); have := Real.sqrt_nonneg (mr N u j)
    have := JJ_pos j
    simp only [hP1]; positivity
  have hwc : ∀ κ ∈ cands d u a T j,
      Continuous fun X : ParticleConfig d N => wQ u a T j κ X * Lsm u j X ^ 2 := fun κ hκ =>
    ((contDiff_wQ hκ (n := 0)).continuous).mul ((contDiff_Lsm u j (n := 0)).continuous.pow 2)
  have hint_cell : ∀ κ ∈ cands d u a T j,
      Integrable (fun X => wQ u a T j κ X * Lsm u j X ^ 2 * P1 X) P := fun κ hκ =>
    integrable_of_vanish hFin hfc ((hwc κ hκ).mul hP1c) fun X hX => by rw [hP1z X hX, mul_zero]
  -- per-cell bound
  have hcell : ∀ κ ∈ cands d u a T j,
      2 * |∫ X, hQ u a T j κ f X *
          ⟪gradient (hQ u a T j κ f) X, commonField (Z κ) X⟫ ∂P| ≤
        ∫ X, wQ u a T j κ X * Lsm u j X ^ 2 * P1 X ∂P := by
    intro κ hκ
    calc 2 * |∫ X, hQ u a T j κ f X * ⟪gradient (hQ u a T j κ f) X, commonField (Z κ) X⟫ ∂P|
        ≤ 2 * ∫ X, |hQ u a T j κ f X * ⟪gradient (hQ u a T j κ f) X, commonField (Z κ) X⟫|
            ∂P := mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
      _ = ∫ X, 2 * |hQ u a T j κ f X * ⟪gradient (hQ u a T j κ f) X, commonField (Z κ) X⟫|
            ∂P := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun X => by positivity)
          (hint_cell κ hκ) (Eventually.of_forall fun X => by
            obtain ⟨D, hD, hG⟩ := hdata κ X
            exact pt_first_Z hN1 hu0 hud hκ hCZ (hZ κ) hfd hCG X hD hG)
  -- sum over the cells
  have hint4 : Integrable (fun X => 4 * P1 X) P :=
    integrable_of_vanish hFin hfc (continuous_const.mul hP1c)
      fun X hX => by rw [hP1z X hX, mul_zero]
  have hptw : ∀ X, ∑ κ ∈ cands d u a T j, wQ u a T j κ X * Lsm u j X ^ 2 * P1 X ≤
      4 * P1 X := by
    intro X
    have e : ∑ κ ∈ cands d u a T j, wQ u a T j κ X * Lsm u j X ^ 2 * P1 X =
        (∑ κ ∈ cands d u a T j, wQ u a T j κ X) * (Lsm u j X ^ 2 * P1 X) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun κ _ => by ring
    rw [e]
    have hwsum : ∑ κ ∈ cands d u a T j, wQ u a T j κ X ≤ Real.exp (-Lsm u j X) := by
      unfold wQ
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (sum_pQ_le_one u a T j X)
    have hL0 : 0 ≤ Lsm u j X :=
      zero_le_one.trans ((WholeRmeso.one_le_Locc u j X).trans (Locc_le_Lsm u hN1 j X))
    have h4 := sq_mul_exp_neg_le hL0
    have hPP := hP10 X
    calc (∑ κ ∈ cands d u a T j, wQ u a T j κ X) * (Lsm u j X ^ 2 * P1 X)
        ≤ Real.exp (-Lsm u j X) * (Lsm u j X ^ 2 * P1 X) :=
          mul_le_mul_of_nonneg_right hwsum (by positivity)
      _ = (Lsm u j X ^ 2 * Real.exp (-Lsm u j X)) * P1 X := by ring
      _ ≤ 4 * P1 X := mul_le_mul_of_nonneg_right h4 hPP
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← integral_finsetSum _ hint_cell]
  refine (integral_mono (integrable_finsetSum _ hint_cell) hint4 hptw).trans ?_
  -- the integral of the density
  have hfn : HasCompactSupport fun X => ‖fderiv ℝ f X‖ := (hfc.fderiv (𝕜 := ℝ)).norm
  have iA : Integrable (fun X => |f X| * ‖fderiv ℝ f X‖) P :=
    integrable_of_vanish hFin hfc ((continuous_abs.comp hfcont).mul hDc) fun X hX => by
      obtain ⟨h1, h2⟩ := hvan X hX; simp [h1, h2]
  have iB : Integrable (fun X => f X ^ 2) P :=
    integrable_of_vanish hFin hfc (hfcont.pow 2) fun X hX => by
      obtain ⟨h1, -⟩ := hvan X hX; simp [h1]
  have hE00 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hEn0 : 0 ≤ PhysicalEnergy P f := by
    rw [physicalEnergy_eq]; exact integral_nonneg fun X => sq_nonneg _
  have hX1 : ∫ X, |f X| * ‖fderiv ℝ f X‖ ∂P ≤
      √(∫ X, f X ^ 2 ∂P) * √(PhysicalEnergy P f) := by
    have := integral_abs_mul_le hFin hfcont hfc hDc hfn
    simp only [abs_norm] at this
    rw [physicalEnergy_eq]
    exact this
  have hint_eq : ∫ X, 4 * P1 X ∂P =
      4 * (2 * CZ * √(Cchi d u)) * side j * √(mr N u j) *
          ∫ X, |f X| * ‖fderiv ℝ f X‖ ∂P +
        4 * (CZ * CG) * JJ j ^ 3 * ∫ X, f X ^ 2 ∂P := by
    have e : (fun X => 4 * P1 X) = fun X =>
        (4 * (2 * CZ * √(Cchi d u)) * side j * √(mr N u j)) * (|f X| * ‖fderiv ℝ f X‖) +
          (4 * (CZ * CG) * JJ j ^ 3) * f X ^ 2 := by
      funext X; simp only [hP1]; ring
    rw [e, integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hint_eq]
  have hc1 : 0 ≤ 2 * CZ * √(Cchi d u) := by positivity
  exact final_arith_Z hc1 (by positivity) hr.le hmm.le (JJ_pos j).le hE00 hX1

/-- **(c) C4 test and weight terms** (`cor:Rperturb#local-background-terms`, L3628–L3634). -/
theorem pBgTestStep : PBgTestStep := by
  intro n s L α hn hs1 hs2 hL a T ha ξ mexp hξ1 hξ2 b₀ hb₀
  have hd : 2 ≤ n + 1 := by omega
  have hξ0 : 0 < ξ := by linarith
  set u := wholeU (n + 1) s with hudef
  have hu : u = (((n + 1 : ℕ) : ℝ) + s) / 2 := rfl
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hud : u < ((n + 1 : ℕ) : ℝ) := by rw [hu]; linarith
  obtain ⟨Ca, hCa, haL, -⟩ := rshearStep n hn ξ hξ0 hξ2
  obtain ⟨CG, hCG, hlog⟩ := exists_logW_bound (n + 1) hu0
  have hCZ : 0 ≤ b₀ * Ca * L := by positivity
  have hCχ := Cchi_nonneg hud
  refine ⟨4 * ((2 * (b₀ * Ca * L) * √(Cchi (n + 1) u)) + ((b₀ * Ca * L) * CG)),
    by positivity, ?_⟩
  intro N hN2 P hP w hw f hf hfc j
  have hN1 : 1 ≤ N := by omega
  have hlam : 0 < lamJ mexp j :=
    div_pos (pow_pos (JJ_pos j) _) (WholeRmeso.side_pos j)
  obtain ⟨ha0, haC⟩ := haL (lamJ mexp j) hlam
  exact testZ_main (d := n + 1) hN1 hu0 hud a T hCZ hP hf hfc j
    (Z := fun κ => gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
      (cellCenter j κ)) w)
    (fun κ x => norm_gField_bgGamma_le_side hw hb₀.le hξ0.le hCa ha0 haC x) hCG
    (fun κ X => hlog hN1 a T j κ X)

end RieszPoincare.Providers.BgTest
