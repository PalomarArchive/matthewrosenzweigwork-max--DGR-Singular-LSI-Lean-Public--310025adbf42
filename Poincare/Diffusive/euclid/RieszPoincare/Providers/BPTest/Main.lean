import RieszPoincare.Providers.BPTest.Gradient
import RieszPoincare.Providers.BPInter.Assembly

set_option autoImplicit false

/-!
# `BPTestCostStep` (source L4059–L4100, test costs of `h_Q = f√w_Q`)

`bpTestCostStep : BPTestCostStep`.

**Copy-adaptation record.** `pt_first_bp`, `pt_second_bp` and `testCost_main_bp` are
copy-adapted from the same-root integrated file
`RieszPoincare/Providers/WholeRmesoTest/Main.lean`
(sha256 `ce1667674c1193f0cf1a0bbb3eef8e5c28fe9f2bc2525dcf829fc399f1414a34`, identical in
`frozen/euclid`: `pt_first`, `pt_second`, `testCost_main`, `testCostStep`), and the pointwise
lemmas `hBP_mul_fderiv_le`, `fderiv_hBP_sq_le` replace `hQ_mul_fderiv_le`, `fderiv_hQ_sq_le` of
`WholeRmesoTest/Pointwise.lean`
(sha256 `d18497dacd32a19d389ad80fcccba782b2df169acc83494ca87e2bc324f82a4b`). Substitutions:
* `cands d u a T j` → `boxCells d R j`; `hQ u a T j κ` → `hBP u R j κ`; `wholeLaw` → `bpLaw`
  (probability by `BPInter.isProbability_bpLaw`, no non-integrable branch);
* the weight `wQ` in the pointwise bounds → `ω_Q = w_Q + e^{−L̃}(d_Q + d_Q²)` (`omegaBP`), and
  `∑_Q w_Q ≤ e^{−L̃}` → `∑_Q ω_Q ≤ (1 + C_d) e^{−L̃}` (`sum_dQ_le`);
* `D log w_Q` with `|D log w_Q(Y)| ≤ C_G J³ L♯ 2^j M` (`exists_logW_bound`, which divides by `w_Q`)
  → `D√w_Q` with `|D√w_Q(Y)| ≤ (√w_Q + e^{−L̃/2} d_Q) C_S J³ L♯ 2^j M` (`exists_sqrtW_bound`);
* `D h_Q(Y) = √w_Q(Df(Y) + (f/2) D log w_Q(Y))` → `D h_Q(Y) = f D√w_Q(Y) + √w_Q Df(Y)`
  (`fderiv_hBP_apply`); constants: `f²/2 · G` → `f² · G`, `f²/2 · G²` → `4 f² G²`,
  so `c₂ = 2C_W C_G` → `4 C_W C_S`, `c₄ = b₀ 8d I₁ C_G²/2` → `b₀ 8d I₁ · 4C_S²`, and the final
  constant gains the factor `1 + C_d`.
The generic lemmas (`integrable_of_vanish`, `integral_abs_mul_le`, `cell_integral`, `final_arith`,
`physicalEnergy_eq`, field and frequency bounds) are imported, not copied.
-/

open MeasureTheory Real Filter
open scoped ContDiff

namespace RieszPoincare.Providers.BPTest

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP
open RieszPoincare.Providers.BPInter RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeRmesoTest (GradBd GradBd.mono pos_commonField norm_config_le
  norm_W_sq_le norm_W_le norm_locField_le rpow_half_sq famSum_le famSum_nonneg lamJ_rpow_le lamJ_pos
  I1 I1_nonneg le_sq_of_one_le Cchi Cchi_nonneg sum_chiP_le profH_le_one integrable_of_vanish
  integral_abs_mul_le cell_integral final_arith physicalEnergy_eq)

variable {d N : ℕ}

/-! ### The weight `ω_Q` -/

/-- `ω_Q = w_Q + e^{−L̃}(d_Q + d_Q²)`. -/
noncomputable def omegaBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    ℝ :=
  wBP u R j κ X + Real.exp (-Lsm u j X) * (dQ u j κ X + dQ u j κ X ^ 2)

lemma omegaBP_nonneg (u R : ℝ) (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    0 ≤ omegaBP u R j κ X := by
  unfold omegaBP
  have := wBP_nonneg u R j κ X
  have := dQ_nonneg u j κ X
  positivity

lemma continuous_omegaBP (u R : ℝ) (j : ℕ) (κ : Fin d → ℤ) :
    Continuous fun X : ParticleConfig d N => omegaBP u R j κ X := by
  unfold omegaBP
  have hL : Continuous fun X : ParticleConfig d N => Lsm u j X :=
    (contDiff_Lsm u j (n := 0)).continuous
  exact (continuous_wBP u R j κ).add ((Real.continuous_exp.comp hL.neg).mul
    ((continuous_dQ u j κ).add ((continuous_dQ u j κ).pow 2)))

lemma sum_omegaBP_le {u R : ℝ} {j : ℕ} {Cd : ℝ}
    (hCd : ∀ X : ParticleConfig d N, ∑ κ ∈ boxCells d R j, (dQ u j κ X + dQ u j κ X ^ 2) ≤ Cd)
    (X : ParticleConfig d N) :
    ∑ κ ∈ boxCells d R j, omegaBP u R j κ X ≤ Real.exp (-Lsm u j X) * (1 + Cd) := by
  unfold omegaBP wBP
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_one]
  have he := (Real.exp_pos (-Lsm u j X)).le
  exact add_le_add (mul_le_of_le_one_right he (sum_pBP_le_one u R j X))
    (mul_le_mul_of_nonneg_left (hCd X) he)

lemma sqrtWBP_le_exp {u R : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ boxCells d R j)
    (X : ParticleConfig d N) : sqrtWBP u R j κ X ≤ Real.exp (-Lsm u j X / 2) := by
  have h1 : sqrtWBP u R j κ X ^ 2 ≤ Real.exp (-Lsm u j X / 2) ^ 2 := by
    rw [sqrtWBP_sq, BPInter.exp_half_sq]
    unfold wBP
    exact mul_le_of_le_one_right (Real.exp_pos _).le (pBP_le_one u R j hκ X)
  exact (pow_le_pow_iff_left₀ (sqrtWBP_nonneg u R j κ X) (Real.exp_pos _).le two_ne_zero).1 h1

/-! ### Pointwise algebra -/

lemma omega_alg {s e q : ℝ} (hs0 : 0 ≤ s) (hse : s ≤ e) (hq0 : 0 ≤ q) :
    s * (s + e * q) ≤ s ^ 2 + e ^ 2 * (q + q ^ 2) ∧ s ^ 2 ≤ s ^ 2 + e ^ 2 * (q + q ^ 2) ∧
      (s + e * q) ^ 2 ≤ 2 * (s ^ 2 + e ^ 2 * (q + q ^ 2)) := by
  have he0 : 0 ≤ e := hs0.trans hse
  have h1 : s * e * q ≤ e * e * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hse he0) hq0
  have h2 : 0 ≤ e ^ 2 * q := by positivity
  have h3 : 0 ≤ e ^ 2 * q ^ 2 := by positivity
  refine ⟨?_, by linarith, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (s - e * q)]

lemma first_alg {f s e q A B M₁ M₂ G nDf : ℝ} (hs0 : 0 ≤ s) (hse : s ≤ e) (hq0 : 0 ≤ q)
    (hGM : 0 ≤ G * M₂) (hA : |A| ≤ (s + e * q) * G * M₂) (hB : |B| ≤ nDf * M₁) :
    |f * s * (f * A + s * B)| ≤
      (s ^ 2 + e ^ 2 * (q + q ^ 2)) * (|f| * nDf * M₁ + f ^ 2 * (G * M₂)) := by
  obtain ⟨h1, h2, -⟩ := omega_alg hs0 hse hq0
  have hDM : 0 ≤ nDf * M₁ := (abs_nonneg B).trans hB
  have hexp : f * s * (f * A + s * B) = f ^ 2 * (s * A) + s ^ 2 * (f * B) := by ring
  rw [hexp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg f), abs_of_nonneg hs0,
    abs_of_nonneg (sq_nonneg s)]
  have k1 : f ^ 2 * (s * |A|) ≤ f ^ 2 * ((s ^ 2 + e ^ 2 * (q + q ^ 2)) * (G * M₂)) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg f)
    calc s * |A| ≤ s * ((s + e * q) * G * M₂) := mul_le_mul_of_nonneg_left hA hs0
      _ = (s * (s + e * q)) * (G * M₂) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hGM
  have k2 : s ^ 2 * (|f| * |B|) ≤ (s ^ 2 + e ^ 2 * (q + q ^ 2)) * (|f| * (nDf * M₁)) :=
    mul_le_mul h2 (mul_le_mul_of_nonneg_left hB (abs_nonneg f))
      (mul_nonneg (abs_nonneg f) (abs_nonneg B)) (by have := hs0.trans hse; positivity)
  calc f ^ 2 * (s * |A|) + s ^ 2 * (|f| * |B|)
      ≤ f ^ 2 * ((s ^ 2 + e ^ 2 * (q + q ^ 2)) * (G * M₂)) +
          (s ^ 2 + e ^ 2 * (q + q ^ 2)) * (|f| * (nDf * M₁)) := add_le_add k1 k2
    _ = _ := by ring

lemma second_alg {f s e q A B M₁ M₂ G nDf : ℝ} (hs0 : 0 ≤ s) (hse : s ≤ e) (hq0 : 0 ≤ q)
    (hA : |A| ≤ (s + e * q) * G * M₂) (hB : |B| ≤ nDf * M₁) :
    (f * A + s * B) ^ 2 ≤
      (s ^ 2 + e ^ 2 * (q + q ^ 2)) * (2 * nDf ^ 2 * M₁ ^ 2 + 4 * f ^ 2 * (G * M₂) ^ 2) := by
  obtain ⟨-, h2, h3⟩ := omega_alg hs0 hse hq0
  have hA2 : A ^ 2 ≤ (s + e * q) ^ 2 * (G * M₂) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← mul_assoc]; exact hA) 2
  have hB2 : B ^ 2 ≤ nDf ^ 2 * M₁ ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  set om := s ^ 2 + e ^ 2 * (q + q ^ 2)
  have k0 : (f * A + s * B) ^ 2 ≤ 2 * f ^ 2 * A ^ 2 + 2 * s ^ 2 * B ^ 2 := by
    nlinarith [sq_nonneg (f * A - s * B)]
  have k1 : f ^ 2 * A ^ 2 ≤ f ^ 2 * (2 * om * (G * M₂) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (hA2.trans ?_) (sq_nonneg f)
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have k2 : s ^ 2 * B ^ 2 ≤ om * (nDf ^ 2 * M₁ ^ 2) :=
    mul_le_mul h2 hB2 (sq_nonneg _) (by positivity)
  calc (f * A + s * B) ^ 2 ≤ 2 * f ^ 2 * A ^ 2 + 2 * s ^ 2 * B ^ 2 := k0
    _ = 2 * (f ^ 2 * A ^ 2) + 2 * (s ^ 2 * B ^ 2) := by ring
    _ ≤ 2 * (f ^ 2 * (2 * om * (G * M₂) ^ 2)) + 2 * (om * (nDf ^ 2 * M₁ ^ 2)) := by linarith
    _ = _ := by ring

/-! ### The derivative of `h_Q = f √w_Q` -/

lemma fderiv_hBP_apply {u R : ℝ} {j : ℕ} {κ : Fin d → ℤ} {f : ParticleConfig d N → ℝ}
    {X : ParticleConfig d N} (hf : DifferentiableAt ℝ f X) {Ds : ParticleConfig d N →L[ℝ] ℝ}
    (hs : HasFDerivAt (fun X => sqrtWBP u R j κ X) Ds X) (Y : ParticleConfig d N) :
    fderiv ℝ (hBP u R j κ f) X Y = f X * Ds Y + sqrtWBP u R j κ X * fderiv ℝ f X Y := by
  have h := hf.hasFDerivAt.fun_mul hs
  rw [hBP_eq, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma hBP_mul_fderiv_le {u R : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ boxCells d R j)
    {f : ParticleConfig d N → ℝ} {X : ParticleConfig d N} (hf : DifferentiableAt ℝ f X)
    {Ds : ParticleConfig d N →L[ℝ] ℝ} (hs : HasFDerivAt (fun X => sqrtWBP u R j κ X) Ds X)
    {G : ℝ} (hG0 : 0 ≤ G)
    (hG : GradBd Ds ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) * G))
    (Y : ParticleConfig d N) {M₁ M₂ : ℝ} (hM₁ : ‖Y‖ ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hY : ∀ i, ‖ParticlePosition Y i‖ ≤ M₂) :
    |hBP u R j κ f X * fderiv ℝ (hBP u R j κ f) X Y| ≤
      omegaBP u R j κ X * (|f X| * ‖fderiv ℝ f X‖ * M₁ + f X ^ 2 * (G * M₂)) := by
  have e1 : hBP u R j κ f X = f X * sqrtWBP u R j κ X := congrFun (hBP_eq u R j κ f) X
  have hom : omegaBP u R j κ X = sqrtWBP u R j κ X ^ 2 +
      Real.exp (-Lsm u j X / 2) ^ 2 * (dQ u j κ X + dQ u j κ X ^ 2) := by
    unfold omegaBP; rw [sqrtWBP_sq, BPInter.exp_half_sq]
  have hB : |fderiv ℝ f X Y| ≤ ‖fderiv ℝ f X‖ * M₁ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hM₁ (norm_nonneg _))
  rw [e1, fderiv_hBP_apply hf hs Y, hom]
  exact first_alg (sqrtWBP_nonneg u R j κ X) (sqrtWBP_le_exp hκ X) (dQ_nonneg u j κ X)
    (mul_nonneg hG0 hM₂) (hG Y M₂ hM₂ hY) hB

lemma fderiv_hBP_sq_le {u R : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ boxCells d R j)
    {f : ParticleConfig d N → ℝ} {X : ParticleConfig d N} (hf : DifferentiableAt ℝ f X)
    {Ds : ParticleConfig d N →L[ℝ] ℝ} (hs : HasFDerivAt (fun X => sqrtWBP u R j κ X) Ds X)
    {G : ℝ} (hG : GradBd Ds ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) * G))
    (Y : ParticleConfig d N) {M₁ M₂ : ℝ} (hM₁ : ‖Y‖ ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hY : ∀ i, ‖ParticlePosition Y i‖ ≤ M₂) :
    (fderiv ℝ (hBP u R j κ f) X Y) ^ 2 ≤
      omegaBP u R j κ X * (2 * ‖fderiv ℝ f X‖ ^ 2 * M₁ ^ 2 + 4 * f X ^ 2 * (G * M₂) ^ 2) := by
  have hom : omegaBP u R j κ X = sqrtWBP u R j κ X ^ 2 +
      Real.exp (-Lsm u j X / 2) ^ 2 * (dQ u j κ X + dQ u j κ X ^ 2) := by
    unfold omegaBP; rw [sqrtWBP_sq, BPInter.exp_half_sq]
  have hB : |fderiv ℝ f X Y| ≤ ‖fderiv ℝ f X‖ * M₁ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hM₁ (norm_nonneg _))
  rw [fderiv_hBP_apply hf hs Y, hom]
  exact second_alg (sqrtWBP_nonneg u R j κ X) (sqrtWBP_le_exp hκ X) (dQ_nonneg u j κ X)
    (hG Y M₂ hM₂ hY) hB

/-! ### Pointwise costs (copy-adapted from `WholeRmesoTest.pt_first`, `pt_second`) -/

/-- **First-order cost, pointwise.** `2|h_Q D_W h_Q| ≤ ω_Q L̃² (c₁ r √m_r |f| ‖Df‖ + c₂ J³ f²)`. -/
lemma pt_first_bp (hd : 2 ≤ d) (hN1 : 1 ≤ N) {u R : ℝ} (hu0 : 0 ≤ u) (hud : u < d) {j : ℕ}
    {κ : Fin d → ℤ} (hκ : κ ∈ boxCells d R j) {CW : ℝ} (hCW : 0 ≤ CW)
    {W : OneParticle d → OneParticle d} (hW : FieldProps CW j (cellCenter j κ) W)
    {f : ParticleConfig d N → ℝ} (hfd : Differentiable ℝ f) {CS : ℝ} (hCS : 0 ≤ CS)
    (X : ParticleConfig d N)
    {Ds : ParticleConfig d N →L[ℝ] ℝ} (hDs : HasFDerivAt (fun X => sqrtWBP u R j κ X) Ds X)
    (hG : GradBd Ds ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) *
      (CS * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j))) :
    2 * |hBP u R j κ f X * dD (hBP u R j κ f) (commonField W) X| ≤
      omegaBP u R j κ X * Lsm u j X ^ 2 *
        ((2 * CW * √(2 * Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
          (4 * CW * CS) * JJ j ^ 3 * f X ^ 2) := by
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
  have hG0 : 0 ≤ CS * JJ j ^ 3 * L * (2 : ℝ) ^ j := by have := JJ_pos j; positivity
  have h := hBP_mul_fderiv_le hκ (hfd X) hDs hG0 hG Y hYn (by positivity) hYi
  unfold dD
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hsq : √(2 * Cχ * mr N u j) = √(2 * Cχ) * √(mr N u j) :=
    Real.sqrt_mul (by positivity) _
  rw [hsq]
  set om := omegaBP u R j κ X
  have eq : 2 * (om * (|f X| * ‖fderiv ℝ f X‖ *
      (CW * side j * L * (√(2 * Cχ) * √(mr N u j))) +
      f X ^ 2 * (CS * JJ j ^ 3 * L * 2 ^ j * (2 * CW * side j)))) =
      om * L * ((2 * CW * √(2 * Cχ)) * side j * √(mr N u j) *
        (|f X| * ‖fderiv ℝ f X‖) + (4 * CW * CS) * JJ j ^ 3 * f X ^ 2) := by
    linear_combination (4 * om * f X ^ 2 * CS * JJ j ^ 3 * L * CW) * e2j
  rw [eq]
  have hw : 0 ≤ om := omegaBP_nonneg u R j κ X
  have hP0 : 0 ≤ (2 * CW * √(2 * Cχ)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (4 * CW * CS) * JJ j ^ 3 * f X ^ 2 := by
    have := Real.sqrt_nonneg (2 * Cχ); have := Real.sqrt_nonneg (mr N u j); have := JJ_pos j
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_sq_of_one_le hL1) hw) hP0

/-- **Second-order cost, pointwise.**
`b₀ r^{2−ξ} ∫_v (D_v h_Q)² ≤ ω_Q L̃² (c₃ m_r r² ‖Df‖² + c₄ J⁶ f²)`. -/
lemma pt_second_bp (hN1 : 1 ≤ N) {u R : ℝ} (hu0 : 0 ≤ u) (hud : u < d) {j : ℕ}
    {κ : Fin d → ℤ} (hκ : κ ∈ boxCells d R j) {ξ b₀ : ℝ} (hξ0 : 0 < ξ) (hb₀ : 0 ≤ b₀)
    (mexp : ℕ) {f : ParticleConfig d N → ℝ} (hfd : Differentiable ℝ f) {CS : ℝ} (hCS : 0 ≤ CS)
    (X : ParticleConfig d N) {Ds : ParticleConfig d N →L[ℝ] ℝ}
    (hDs : HasFDerivAt (fun X => sqrtWBP u R j κ X) Ds X)
    (hG : GradBd Ds ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) *
      (CS * JJ j ^ 3 * Lsm u j X * (2 : ℝ) ^ j))) :
    b₀ * side j ^ (2 - ξ) * famSum (lamJ mexp j) (fun k m b' =>
        dD (hBP u R j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ≤
      omegaBP u R j κ X * Lsm u j X ^ 2 *
        ((b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) * mr N u j * side j ^ 2 *
            ‖fderiv ℝ f X‖ ^ 2 + (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2)) * JJ j ^ 6 * f X ^ 2) := by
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
  set G := CS * JJ j ^ 3 * L * (2 : ℝ) ^ j with hGdef
  have hG0 : 0 ≤ G := by have := JJ_pos j; positivity
  have hS := sum_chiP_le hu0 hud j X (cellCenter j κ)
  set Cχ := Cchi d u
  set Sc := Cχ * (Locc u j X * mr N u j) with hSc
  have hSc0 : 0 ≤ Sc := by have := one_le_Locc u j X; positivity
  set om := omegaBP u R j κ X
  have hw : 0 ≤ om := omegaBP_nonneg u R j κ X
  set A := om * (2 * ‖fderiv ℝ f X‖ ^ 2 * Sc + 4 * f X ^ 2 * G ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hfam : famSum (lamJ mexp j) (fun k m b' =>
      dD (hBP u R j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ≤
      (8 * d * A) * (lamJ mexp j ^ (-ξ) * I1 d ξ) := by
    refine famSum_le (lamJ_pos mexp j) hξ0 (by positivity) (fun k m b' => sq_nonneg _)
      fun k _ => ?_
    set Ak := ‖k‖ ^ (-((d : ℝ) + ξ) / 2) with hAk
    have hAk0 : 0 ≤ Ak := Real.rpow_nonneg (norm_nonneg _) _
    have hterm : ∀ (m : Fin d) (b' : Bool),
        dD (hBP u R j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2 ≤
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
      have h := fderiv_hBP_sq_le hκ (hfd X) hDs hG Y hYn (by positivity) hYi
      unfold dD
      refine h.trans (le_of_eq ?_)
      have e2 : (2 * Ak * √Sc) ^ 2 = 4 * Ak ^ 2 * Sc := by
        rw [mul_pow, Real.sq_sqrt hSc0]; ring
      rw [hA, e2]
      ring
    calc ∑ m : Fin d, ∑ b' : Bool,
          dD (hBP u R j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2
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
  have hGr : G * side j = CS * JJ j ^ 3 * L := by
    rw [hGdef]; linear_combination (CS * JJ j ^ 3 * L) * e2j
  have K0 : 0 ≤ om *
      (b₀ * (8 * d * I1 d ξ) * (2 * Cχ) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2) := by
    positivity
  calc b₀ * side j ^ (2 - ξ) * famSum (lamJ mexp j) (fun k m b' =>
        dD (hBP u R j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
      ≤ b₀ * side j ^ (2 - ξ) * ((8 * d * A) * (lamJ mexp j ^ (-ξ) * I1 d ξ)) :=
        mul_le_mul_of_nonneg_left hfam hq0
    _ ≤ b₀ * side j ^ (2 - ξ) * ((8 * d * A) * (side j ^ ξ * I1 d ξ)) := by
        gcongr; exact lamJ_rpow_le mexp j hξ0
    _ = b₀ * (8 * d * I1 d ξ) * om *
          (2 * ‖fderiv ℝ f X‖ ^ 2 * Sc * side j ^ 2 + 4 * f X ^ 2 * (G * side j) ^ 2) := by
        rw [hA]
        linear_combination (b₀ * (8 * d * I1 d ξ) * om *
          (2 * ‖fderiv ℝ f X‖ ^ 2 * Sc + 4 * f X ^ 2 * G ^ 2)) * hrr
    _ = om *
          (b₀ * (8 * d * I1 d ξ) * (2 * Cχ) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2) *
            Locc u j X +
        om * L ^ 2 * (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2) * JJ j ^ 6 * f X ^ 2) := by
        rw [hGr, hSc]; ring
    _ ≤ om *
          (b₀ * (8 * d * I1 d ξ) * (2 * Cχ) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2) *
            L ^ 2 +
        om * L ^ 2 * (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2) * JJ j ^ 6 * f X ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hLL K0) le_rfl
    _ = _ := by ring

/-! ### Summation (copy-adapted from `WholeRmesoTest.testCost_main`) -/

/-- The summed bound for a finite measure `P`, given the gradient bound of `√w_Q` and the
`d_Q`-sum bound (both discharged in `bpTestCostStep`). -/
theorem testCost_main_bp (hd : 2 ≤ d) (hN1 : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hud : u < d) (R : ℝ)
    {CW : ℝ} (hCW : 0 ≤ CW) {b₀ : ℝ} (hb₀ : 0 < b₀) {ξ : ℝ} (hξ0 : 0 < ξ) (mexp : ℕ)
    {P : Measure (ParticleConfig d N)} (hFin : IsFiniteMeasure P)
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : ℕ)
    {W : (Fin d → ℤ) → OneParticle d → OneParticle d}
    (hW : ∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) {CS : ℝ} (hCS : 0 ≤ CS) {Cd : ℝ}
    (hCd0 : 0 ≤ Cd)
    (hsqrt : ∀ (κ : Fin d → ℤ) (X : ParticleConfig d N), ∃ D,
      HasFDerivAt (fun X => sqrtWBP u R j κ X) D X ∧
      GradBd D ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) *
        (CS * JJ j ^ 3 * Locc u j X * (2 : ℝ) ^ j)))
    (hCd : ∀ X : ParticleConfig d N,
      ∑ κ ∈ boxCells d R j, (dQ u j κ X + dQ u j κ X ^ 2) ≤ Cd) :
    ∑ κ ∈ boxCells d R j,
        (2 * |∫ X, hBP u R j κ f X * dD (hBP u R j κ f) (commonField (W κ)) X ∂P| +
          b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
            dD (hBP u R j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ∂P) ≤
      4 * ((1 + Cd) * (2 * CW * √(2 * Cchi d u)) + (1 + Cd) * (4 * CW * CS) +
          (1 + Cd) * (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) +
          (1 + Cd) * (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2))) *
          (side j * √(mr N u j * (∫ X, f X ^ 2 ∂P) * PhysicalEnergy P f) +
            JJ j ^ 3 * ∫ X, f X ^ 2 ∂P) +
        4 * ((1 + Cd) * (2 * CW * √(2 * Cchi d u)) + (1 + Cd) * (4 * CW * CS) +
          (1 + Cd) * (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) +
          (1 + Cd) * (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2))) *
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
    (2 * CW * √(2 * Cchi d u)) * side j * √(mr N u j) * (|f X| * ‖fderiv ℝ f X‖) +
      (4 * CW * CS) * JJ j ^ 3 * f X ^ 2 with hP1
  set P2 : ParticleConfig d N → ℝ := fun X =>
    (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u)) * mr N u j * side j ^ 2 * ‖fderiv ℝ f X‖ ^ 2 +
      (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2)) * JJ j ^ 6 * f X ^ 2 with hP2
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
  have hwc : ∀ κ : Fin d → ℤ,
      Continuous fun X : ParticleConfig d N => omegaBP u R j κ X * Lsm u j X ^ 2 := fun κ =>
    (continuous_omegaBP u R j κ).mul ((contDiff_Lsm u j (n := 0)).continuous.pow 2)
  -- per-cell bound
  have hcell : ∀ κ ∈ boxCells d R j,
      2 * |∫ X, hBP u R j κ f X * dD (hBP u R j κ f) (commonField (W κ)) X ∂P| +
        b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
          dD (hBP u R j κ f) (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2) ∂P ≤
      ∫ X, (omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X +
        omegaBP u R j κ X * Lsm u j X ^ 2 * P2 X) ∂P := by
    intro κ hκ
    have hint1 : Integrable (fun X => omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X) P :=
      integrable_of_vanish hFin hfc ((hwc κ).mul hP1c) fun X hX => by rw [hP1z X hX, mul_zero]
    have hint2 : Integrable (fun X => omegaBP u R j κ X * Lsm u j X ^ 2 * P2 X) P :=
      integrable_of_vanish hFin hfc ((hwc κ).mul hP2c) fun X hX => by rw [hP2z X hX, mul_zero]
    refine cell_integral (mul_nonneg hb₀.le (Real.rpow_nonneg hr.le _))
      (fun X => famSum_nonneg _ fun k m b' => sq_nonneg _) hint1 hint2 (fun X => ?_)
      (fun X => ?_)
    · obtain ⟨D, hD, hG⟩ := hdata κ X
      exact pt_first_bp hd hN1 hu0 hud hκ hCW (hW κ) hfd hCS X hD hG
    · obtain ⟨D, hD, hG⟩ := hdata κ X
      exact pt_second_bp hN1 hu0 hud hκ hξ0 hb₀.le mexp hfd hCS X hD hG
  -- sum over the cells
  have hint_cell : ∀ κ ∈ boxCells d R j, Integrable (fun X =>
      omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X + omegaBP u R j κ X * Lsm u j X ^ 2 * P2 X) P :=
    fun κ _ => integrable_of_vanish hFin hfc
      (((hwc κ).mul hP1c).add ((hwc κ).mul hP2c))
      fun X hX => by rw [hP1z X hX, hP2z X hX]; simp
  have hint4 : Integrable (fun X => (4 * (1 + Cd)) * (P1 X + P2 X)) P :=
    integrable_of_vanish hFin hfc (continuous_const.mul (hP1c.add hP2c))
      fun X hX => by rw [hP1z X hX, hP2z X hX, add_zero, mul_zero]
  have hptw : ∀ X, ∑ κ ∈ boxCells d R j,
      (omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X + omegaBP u R j κ X * Lsm u j X ^ 2 * P2 X) ≤
      (4 * (1 + Cd)) * (P1 X + P2 X) := by
    intro X
    have e : ∑ κ ∈ boxCells d R j,
        (omegaBP u R j κ X * Lsm u j X ^ 2 * P1 X + omegaBP u R j κ X * Lsm u j X ^ 2 * P2 X) =
        (∑ κ ∈ boxCells d R j, omegaBP u R j κ X) * (Lsm u j X ^ 2 * (P1 X + P2 X)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun κ _ => by ring
    rw [e]
    have hwsum := sum_omegaBP_le hCd X
    have hL0 : 0 ≤ Lsm u j X :=
      zero_le_one.trans ((one_le_Locc u j X).trans (Locc_le_Lsm u hN1 j X))
    have h4 := sq_mul_exp_neg_le hL0
    have hPP := add_nonneg (hP10 X) (hP20 X)
    calc (∑ κ ∈ boxCells d R j, omegaBP u R j κ X) * (Lsm u j X ^ 2 * (P1 X + P2 X))
        ≤ Real.exp (-Lsm u j X) * (1 + Cd) * (Lsm u j X ^ 2 * (P1 X + P2 X)) :=
          mul_le_mul_of_nonneg_right hwsum (by positivity)
      _ = (Lsm u j X ^ 2 * Real.exp (-Lsm u j X)) * ((1 + Cd) * (P1 X + P2 X)) := by ring
      _ ≤ 4 * ((1 + Cd) * (P1 X + P2 X)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (4 * (1 + Cd)) * (P1 X + P2 X) := by ring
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
  set K := 1 + Cd with hKdef
  have hK : 0 ≤ K := by linarith
  have hint_eq : ∫ X, (4 * K) * (P1 X + P2 X) ∂P =
      4 * (K * (2 * CW * √(2 * Cchi d u))) * side j * √(mr N u j) *
          ∫ X, |f X| * ‖fderiv ℝ f X‖ ∂P +
        ((4 * (K * (4 * CW * CS)) * JJ j ^ 3 +
            4 * (K * (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2))) * JJ j ^ 6) *
            ∫ X, f X ^ 2 ∂P +
          4 * (K * (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u))) * mr N u j * side j ^ 2 *
            PhysicalEnergy P f) := by
    have e : (fun X => (4 * K) * (P1 X + P2 X)) = fun X =>
        (4 * (K * (2 * CW * √(2 * Cchi d u))) * side j * √(mr N u j)) *
            (|f X| * ‖fderiv ℝ f X‖) +
          ((4 * (K * (4 * CW * CS)) * JJ j ^ 3 +
              4 * (K * (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2))) * JJ j ^ 6) * f X ^ 2 +
            (4 * (K * (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d u))) * mr N u j * side j ^ 2) *
              ‖fderiv ℝ f X‖ ^ 2) := by
      funext X; simp only [hP1, hP2]; ring
    rw [e, integral_add (iA.const_mul _) ((iB.const_mul _).fun_add (iC.const_mul _)),
      integral_add (iB.const_mul _) (iC.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, physicalEnergy_eq]
  rw [hint_eq]
  have hc1 : 0 ≤ K * (2 * CW * √(2 * Cchi d u)) := by positivity
  exact final_arith hc1 (by positivity) (by positivity) (by positivity) hr.le hmm.le
    (JJ_pos j).le hE00 hEn0 hX1

/-! ### The lane `Prop` -/

/-- **I-B (a). Test costs for the no-cutoff weights** (source L4059–L4100). -/
theorem bpTestCostStep : BPTestCostStep := by
  intro d s bds hPar B L C₁ kap α η hη hηu ξ mexp hξ0 hξ2 CW hCW b₀ hb₀
  obtain ⟨hd, hs1, hs2, hbds⟩ := hPar
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 ≤ wholeU d s := by unfold wholeU; positivity
  have hud : wholeU d s < d := by unfold wholeU; linarith
  obtain ⟨Cθ, hθ0, hθ⟩ := exists_bound_deriv_selTheta
  obtain ⟨CS, hCS, hsq⟩ := exists_sqrtW_bound d hu0 hθ0 hθ
  set Cd := (Cθ + Cθ ^ 2) * (((2 * d + 5 : ℕ) : ℝ) ^ d * Real.exp (wholeU d s ^ 2 / 2))
    with hCddef
  have hCd0 : 0 ≤ Cd := by positivity
  have hCχ : 0 ≤ Cchi d (wholeU d s) := Cchi_nonneg hud
  have hI : 0 ≤ I1 d ξ := I1_nonneg d ξ
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨4 * ((1 + Cd) * (2 * CW * √(2 * Cchi d (wholeU d s))) + (1 + Cd) * (4 * CW * CS) +
    (1 + Cd) * (b₀ * (8 * d * I1 d ξ) * (2 * Cchi d (wholeU d s))) +
    (1 + Cd) * (b₀ * (8 * d * I1 d ξ) * (4 * CS ^ 2))), by positivity, ?_⟩
  intro N hN2 β hβ0 hβB b hb f hf hfc R j hlo hhi W hW
  have hN1 : 1 ≤ N := by omega
  have hProb : IsProbabilityMeasure (bpLaw d N s bds β b) :=
    isProbability_bpLaw (by omega) hs0 hbds.le hβ0 hb.2.1.2.2.1
  have hFin : IsFiniteMeasure (bpLaw d N s bds β b) :=
    ⟨by rw [hProb.measure_univ]; exact ENNReal.one_lt_top⟩
  exact testCost_main_bp hd hN1 hu0 hud R hCW hb₀ hξ0 mexp hFin hf hfc j hW hCS hCd0
    (fun κ X => hsq hN1 R j κ X) (fun X => sum_dQ_le hθ0 hθ hu0 hN1 R j X)

end RieszPoincare.Providers.BPTest
