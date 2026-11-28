import RieszPoincare.Providers.WholeRmeso.CoreSteps
import RieszPoincare.Providers.WholeRmeso.Assembly

set_option autoImplicit false

/-!
# `eq:eu-summed-selection` from the core steps (`sec:Rlocal#cell-weighted-ibp`, L3129–L3193)

`summedSelection_of_core : FieldStep → FrequencyLimitStep → DriftStep → TestCostStep →
SummedSelectionStep`, hence `rmeso_of_core : … → RmesoStmt`.

For each candidate cell `Q` with field `W` (`div W = ψ_Q`) and `h_Q = f √w_Q` (smooth, compactly
supported): `eq:first` gives `E[h_Q² n_Q] = E[h_Q² D_W U] − 2E[h_Q D_W h_Q]`; adding
`b₀ r^{2−ξ}` times the frequency-limit inequality,
`E[h_Q² n_Q] ≤ E[h_Q²(D_W U + b₀r^{2−ξ}(∫_v D_v²U − ∫_v D_v div D_v))] + 2|E[h_Q D_W h_Q]|
  + b₀ r^{2−ξ} E ∫_v (D_v h_Q)²`.
The drift bound is applied pointwise (a.e.: collisions are null for `β > 0`) after summing over
`Q` with `h_Q² = f² w_Q`, `∑_Q w_Q ≤ e^{-L̃} ≤ e^{-L♯}`, `L² e^{-L} ≤ 4`, `|c_Q| ≤ c₁ J`.
-/

open MeasureTheory Real Filter
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP

variable {d : ℕ}

/-! ### Smoothness of the weighted test -/

lemma contDiff_pos {N : ℕ} (i : Fin N) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => ParticlePosition X i := by
  have : (fun X : ParticleConfig d N => ParticlePosition X i) = ⇑(posCLM d N i) :=
    funext fun X => (posCLM_apply i X).symm
  rw [this]; exact (posCLM d N i).contDiff

lemma cellCoord_eq (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) :
    cellCoord j κ x = (2 : ℝ) ^ j • x - WithLp.toLp 2 (fun k => (κ k : ℝ)) := by
  ext k; simp [cellCoord]

lemma contDiff_nQ {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => nQ j κ X := by
  unfold nQ psiQ
  refine ContDiff.sum fun i _ => ?_
  have : ContDiff ℝ n fun X : ParticleConfig d N => cellCoord j κ (ParticlePosition X i) := by
    simp_rw [cellCoord_eq]; exact ((contDiff_pos i).const_smul _).sub contDiff_const
  exact (contDiff_cubeBump d).comp this

lemma contDiff_occ (u : ℝ) {N : ℕ} (i : ℕ) (l : Fin N) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => occ u i l X := by
  unfold occ ballBump
  refine ContDiff.div_const (ContDiff.sum fun m _ => ?_) _
  exact (ballBumpData d).contDiff.comp (((contDiff_pos m).sub (contDiff_pos l)).const_smul _)

lemma contDiff_Lsm (u : ℝ) {N : ℕ} (j : ℕ) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => Lsm u j X := by
  unfold Lsm
  refine contDiff_const.mul (ContDiff.log ?_ fun X => ?_)
  · exact contDiff_const.add (ContDiff.sum fun p _ =>
      Real.contDiff_exp.comp ((contDiff_occ u p.1 p.2).div_const _))
  · exact (add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).ne'

lemma sum_exp_sel_pos {u a T : ℝ} {N : ℕ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    (X : ParticleConfig d N) :
    0 < ∑ κ' ∈ cands d u a T j, Real.exp (selTemp N u j * nQ j κ' X) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨κ, hκ⟩

lemma wQ_pos {u a T : ℝ} {N : ℕ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    (X : ParticleConfig d N) : 0 < wQ u a T j κ X :=
  mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) (sum_exp_sel_pos hκ X))

lemma contDiff_wQ {u a T : ℝ} {N : ℕ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    {n : ℕ∞} : ContDiff ℝ n fun X : ParticleConfig d N => wQ u a T j κ X := by
  unfold wQ pQ
  refine (Real.contDiff_exp.comp (contDiff_Lsm u j).neg).mul ?_
  refine ContDiff.div (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_nQ j κ)))
    (ContDiff.sum fun κ' _ => Real.contDiff_exp.comp (contDiff_const.mul (contDiff_nQ j κ')))
    fun X => (sum_exp_sel_pos hκ X).ne'

lemma contDiff_hQ {u a T : ℝ} {N : ℕ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    {f : ParticleConfig d N → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (hQ u a T j κ f) := by
  unfold hQ
  exact hf.mul ((contDiff_wQ hκ).sqrt fun X => (wQ_pos hκ X).ne')

lemma hasCompactSupport_hQ (u a T : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ)
    {f : ParticleConfig d N → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (hQ u a T j κ f) := by
  unfold hQ
  exact hf.mul_right

lemma hQ_sq {u a T : ℝ} {N : ℕ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    (f : ParticleConfig d N → ℝ) (X : ParticleConfig d N) :
    hQ u a T j κ f X ^ 2 = f X ^ 2 * wQ u a T j κ X := by
  unfold hQ; rw [mul_pow, Real.sq_sqrt (wQ_pos hκ X).le]

/-! ### `eq:first` at one cell -/

/-- `eq:first` with `div W = ψ`: `E[h²(∑ᵢ ψ(xᵢ) − D_W U)] = −2E[h D_W h]`, with integrability. -/
theorem first_order_cell {N : ℕ} (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 1 V)
    (h : ParticleConfig d N → ℝ) (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (W : OneParticle d → OneParticle d) (hW : ContDiff ℝ 1 W) (ψ : OneParticle d → ℝ)
    (hdiv : ∀ x, ∑ k, (fderiv ℝ W x (EuclideanSpace.single k 1)) k = ψ x) :
    Integrable (fun X => h X ^ 2 * (∑ i, ψ (ParticlePosition X i) -
      dD (gibbsEnergy d N V s coupling) (commonField W) X))
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) ∧
    Integrable (fun X => h X * dD h (commonField W) X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) ∧
    ∫ X, h X ^ 2 * (∑ i, ψ (ParticlePosition X i) -
      dD (gibbsEnergy d N V s coupling) (commonField W) X)
      ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) =
    -2 * ∫ X, h X * dD h (commonField W) X
      ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
  obtain ⟨i1, i2, e3⟩ := gibbs_eq_first_general_field hN hs hc V hV h hh hhc
    (commonField (N := N) W) (contDiff_commonField hW)
  have k1 : ∀ X : ParticleConfig d N,
      ∑ k, (fderiv ℝ (commonField (N := N) W) X (EuclideanSpace.single k 1)) k =
        ∑ i, ψ (ParticlePosition X i) := fun X => by
    rw [div_commonField hW X]; simp_rw [hdiv]
  have k2 : ∀ (F : ParticleConfig d N → ℝ) (X : ParticleConfig d N),
      inner ℝ (gradient F X) (commonField (N := N) W X) = dD F (commonField W) X :=
    fun F X => inner_gradient_eq_fderiv F X _
  simp only [k1, k2] at i1 i2 e3
  exact ⟨i1, i2, e3⟩

/-! ### Pointwise summation of the drift bound -/

lemma abs_winRad_le (u a T : ℝ) (hu : 0 ≤ u) (ha : 0 < a) (j : ℕ) :
    |winRad d u a T j| ≤ (|T| + Real.sqrt d + 1 + u / a) * JJ j := by
  have hua : 0 ≤ u / a := div_nonneg hu ha.le
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : |winRad d u a T j| ≤ |T| + Real.sqrt d + u / a * (j * Real.log 2) + 1 := by
    unfold winRad
    have e1 := abs_add_le (T + Real.sqrt d + u / a * (j * Real.log 2)) 1
    have e2 := abs_add_le (T + Real.sqrt d) (u / a * (j * Real.log 2))
    have e3 := abs_add_le T (Real.sqrt d)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e3
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ u / a * (j * Real.log 2))] at e2
    rw [abs_one] at e1
    linarith
  have h2 : u / a * (j * Real.log 2) ≤ u / a * j := mul_le_mul_of_nonneg_left (by nlinarith) hua
  unfold JJ
  nlinarith [Real.sqrt_nonneg d, abs_nonneg T]

lemma sq_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * Real.exp (-x) ≤ 4 := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2); linarith
  have h2 : (x / 2) ^ 2 ≤ Real.exp x := by
    calc (x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp x := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  nlinarith

lemma mul_exp_neg_le {x : ℝ} : x * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  have := Real.add_one_le_exp x; linarith

lemma sum_pQ_le_one (u a T : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) :
    ∑ κ ∈ cands d u a T j, pQ u a T j κ X ≤ 1 := by
  rcases (cands d u a T j).eq_empty_or_nonempty with h | ⟨κ, hκ⟩
  · rw [h]; simp
  · unfold pQ
    rw [← Finset.sum_div, div_self (sum_exp_sel_pos hκ X).ne']

/-- `∑_Q w_Q · C(…)(c_Q) ≤ 4C(1+c₁) m_r(J r^δ + K^{−ξ} + B K^{s+2} r^{u−s})`. -/
theorem sum_wQ_drift_le {N : ℕ} (hN : 1 ≤ N) {u a T : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (j : ℕ)
    (X : ParticleConfig d N) {CD B δ ξ s K : ℝ} (hCD : 0 ≤ CD) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∑ κ ∈ cands d u a T j, wQ u a T j κ X *
        (CD * ((1 + ‖cellCenter (d := d) j κ‖) * Locc u j X ^ 2 * mr N u j * side j ^ δ +
          B * Locc u j X ^ 2 * mr N u j * K ^ (s + 2) * side j ^ (u - s) +
          K ^ (-ξ) * mr N u j * Locc u j X)) ≤
      4 * CD * (1 + (|T| + Real.sqrt d + 1 + u / a)) *
        (mr N u j * (JJ j * side j ^ δ + K ^ (-ξ) + B * K ^ (s + 2) * side j ^ (u - s))) := by
  set L := Locc u j X
  set m := mr N u j
  set c₁ := |T| + Real.sqrt d + 1 + u / a
  have hc₁ : 0 ≤ c₁ := by have := div_nonneg hu ha.le; positivity
  have hL1 : 1 ≤ L := one_le_Locc u j X
  have hm : 0 ≤ m := mr_nonneg _ _ _
  have hJ := one_le_JJ j
  have hrδ : 0 ≤ side j ^ δ := Real.rpow_nonneg (side_pos j).le _
  have hrus : 0 ≤ side j ^ (u - s) := Real.rpow_nonneg (side_pos j).le _
  have hKs : 0 ≤ K ^ (s + 2) := Real.rpow_nonneg hK _
  have hKξ : 0 ≤ K ^ (-ξ) := Real.rpow_nonneg hK _
  set Z := CD * ((1 + c₁ * JJ j) * L ^ 2 * m * side j ^ δ +
    B * L ^ 2 * m * K ^ (s + 2) * side j ^ (u - s) + K ^ (-ξ) * m * L)
  have hZ0 : 0 ≤ Z := by positivity
  have hterm : ∀ κ ∈ cands d u a T j, wQ u a T j κ X *
      (CD * ((1 + ‖cellCenter (d := d) j κ‖) * L ^ 2 * m * side j ^ δ +
        B * L ^ 2 * m * K ^ (s + 2) * side j ^ (u - s) + K ^ (-ξ) * m * L)) ≤
      wQ u a T j κ X * Z := by
    intro κ hκ
    refine mul_le_mul_of_nonneg_left ?_ (wQ_pos hκ X).le
    have hc : ‖cellCenter (d := d) j κ‖ ≤ c₁ * JJ j := by
      have := (Finset.mem_filter.1 (by unfold cands at hκ; exact hκ)).2
      exact this.trans ((le_abs_self _).trans (abs_winRad_le u a T hu ha j))
    refine mul_le_mul_of_nonneg_left ?_ hCD
    have : (1 + ‖cellCenter (d := d) j κ‖) * L ^ 2 * m * side j ^ δ ≤
        (1 + c₁ * JJ j) * L ^ 2 * m * side j ^ δ := by
      gcongr
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hw : ∑ κ ∈ cands d u a T j, wQ u a T j κ X ≤ Real.exp (-L) := by
    have : ∑ κ ∈ cands d u a T j, wQ u a T j κ X =
        Real.exp (-Lsm u j X) * ∑ κ ∈ cands d u a T j, pQ u a T j κ X := by
      rw [Finset.mul_sum]; rfl
    rw [this]
    calc Real.exp (-Lsm u j X) * ∑ κ ∈ cands d u a T j, pQ u a T j κ X
        ≤ Real.exp (-Lsm u j X) * 1 :=
          mul_le_mul_of_nonneg_left (sum_pQ_le_one u a T j X) (Real.exp_pos _).le
      _ ≤ Real.exp (-L) := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by linarith [Locc_le_Lsm u hN j X])
  have h1 : (∑ κ ∈ cands d u a T j, wQ u a T j κ X) * Z ≤ Real.exp (-L) * Z :=
    mul_le_mul_of_nonneg_right hw hZ0
  refine h1.trans ?_
  have hE2 := sq_mul_exp_neg_le (x := L) (by linarith)
  have hE1 := mul_exp_neg_le (x := L)
  have hexp : 0 ≤ Real.exp (-L) := (Real.exp_pos _).le
  -- `e^{-L} Z ≤ CD(4(1+c₁J) m r^δ + 4B m K^{s+2} r^{u-s} + K^{-ξ} m)`
  have key : Real.exp (-L) * Z ≤ CD * (4 * (1 + c₁ * JJ j) * m * side j ^ δ +
      4 * (B * m * K ^ (s + 2) * side j ^ (u - s)) + K ^ (-ξ) * m) := by
    simp only [Z]
    have a1 : Real.exp (-L) * ((1 + c₁ * JJ j) * L ^ 2 * m * side j ^ δ) ≤
        4 * (1 + c₁ * JJ j) * m * side j ^ δ := by
      have : Real.exp (-L) * ((1 + c₁ * JJ j) * L ^ 2 * m * side j ^ δ) =
          (L ^ 2 * Real.exp (-L)) * ((1 + c₁ * JJ j) * m * side j ^ δ) := by ring
      rw [this]
      have : 0 ≤ (1 + c₁ * JJ j) * m * side j ^ δ := by positivity
      nlinarith
    have a2 : Real.exp (-L) * (B * L ^ 2 * m * K ^ (s + 2) * side j ^ (u - s)) ≤
        4 * (B * m * K ^ (s + 2) * side j ^ (u - s)) := by
      have : Real.exp (-L) * (B * L ^ 2 * m * K ^ (s + 2) * side j ^ (u - s)) =
          (L ^ 2 * Real.exp (-L)) * (B * m * K ^ (s + 2) * side j ^ (u - s)) := by ring
      rw [this]
      have : 0 ≤ B * m * K ^ (s + 2) * side j ^ (u - s) := by positivity
      nlinarith
    have a3 : Real.exp (-L) * (K ^ (-ξ) * m * L) ≤ K ^ (-ξ) * m := by
      have : Real.exp (-L) * (K ^ (-ξ) * m * L) = (L * Real.exp (-L)) * (K ^ (-ξ) * m) := by
        ring
      rw [this]
      have : 0 ≤ K ^ (-ξ) * m := by positivity
      nlinarith
    have : Real.exp (-L) * (CD * ((1 + c₁ * JJ j) * L ^ 2 * m * side j ^ δ +
        B * L ^ 2 * m * K ^ (s + 2) * side j ^ (u - s) + K ^ (-ξ) * m * L)) =
        CD * (Real.exp (-L) * ((1 + c₁ * JJ j) * L ^ 2 * m * side j ^ δ) +
          Real.exp (-L) * (B * L ^ 2 * m * K ^ (s + 2) * side j ^ (u - s)) +
          Real.exp (-L) * (K ^ (-ξ) * m * L)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) hCD
  refine key.trans ?_
  have hcJ : 1 + c₁ * JJ j ≤ (1 + c₁) * JJ j := by nlinarith
  have : CD * (4 * (1 + c₁ * JJ j) * m * side j ^ δ +
      4 * (B * m * K ^ (s + 2) * side j ^ (u - s)) + K ^ (-ξ) * m) ≤
      CD * (4 * ((1 + c₁) * JJ j) * m * side j ^ δ +
      4 * (B * m * K ^ (s + 2) * side j ^ (u - s)) + K ^ (-ξ) * m) := by
    gcongr
  refine this.trans (le_of_eq_of_le rfl ?_)
  have hc1 : (1 : ℝ) ≤ 1 + c₁ := by linarith
  have e : 4 * CD * (1 + c₁) * (m * (JJ j * side j ^ δ + K ^ (-ξ) +
      B * K ^ (s + 2) * side j ^ (u - s))) =
      CD * (4 * ((1 + c₁) * JJ j) * m * side j ^ δ +
        4 * (1 + c₁) * (B * m * K ^ (s + 2) * side j ^ (u - s)) +
        4 * (1 + c₁) * (K ^ (-ξ) * m)) := by ring
  rw [e]
  have b1 : 4 * (B * m * K ^ (s + 2) * side j ^ (u - s)) ≤
      4 * (1 + c₁) * (B * m * K ^ (s + 2) * side j ^ (u - s)) := by
    have : 0 ≤ B * m * K ^ (s + 2) * side j ^ (u - s) := by positivity
    nlinarith
  have b2 : K ^ (-ξ) * m ≤ 4 * (1 + c₁) * (K ^ (-ξ) * m) := by
    have : 0 ≤ K ^ (-ξ) * m := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_left (by linarith) hCD

/-! ### Abstract bookkeeping -/

/-- One cell: from `eq:first` (`i1`, `e3`) and the second-order inequality (`j1`, `e4`),
`E[h²n] ≤ E[h²(D_W U + q(B − A))] + 2|E[h D_W h]| + q E[F]`. -/
theorem cell_abstract {α : Type*} [MeasurableSpace α] {P : Measure α}
    {h n S dU A Bf F hD : α → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hn : Integrable (fun X => h X ^ 2 * n X) P)
    (i1 : Integrable (fun X => h X ^ 2 * (S X - dU X)) P) (hSn : ∀ X, S X = n X)
    (e3 : ∫ X, h X ^ 2 * (S X - dU X) ∂P = -2 * ∫ X, h X * hD X ∂P)
    (j1 : Integrable (fun X => h X ^ 2 * (A X - Bf X)) P)
    (e4 : ∫ X, h X ^ 2 * (A X - Bf X) ∂P ≤ ∫ X, F X ∂P) :
    Integrable (fun X => h X ^ 2 * (dU X + q * (Bf X - A X))) P ∧
    ∫ X, h X ^ 2 * n X ∂P ≤ ∫ X, h X ^ 2 * (dU X + q * (Bf X - A X)) ∂P +
      (2 * |∫ X, h X * hD X ∂P| + q * ∫ X, F X ∂P) := by
  have hsplit : ∀ X, h X ^ 2 * (dU X + q * (Bf X - A X)) =
      h X ^ 2 * n X - h X ^ 2 * (S X - dU X) - q * (h X ^ 2 * (A X - Bf X)) := by
    intro X; rw [hSn X]; ring
  have hDr : Integrable (fun X => h X ^ 2 * (dU X + q * (Bf X - A X))) P :=
    ((hn.sub i1).sub (j1.const_mul q)).congr
      (Eventually.of_forall fun X => by simp only [Pi.sub_apply]; rw [hsplit X])
  refine ⟨hDr, ?_⟩
  have hid : ∫ X, h X ^ 2 * n X ∂P = ∫ X, h X ^ 2 * (S X - dU X) ∂P +
      ∫ X, h X ^ 2 * (dU X + q * (Bf X - A X)) ∂P +
        ∫ X, q * (h X ^ 2 * (A X - Bf X)) ∂P := by
    have e : (fun X => h X ^ 2 * n X) = fun X => (h X ^ 2 * (S X - dU X) +
        h X ^ 2 * (dU X + q * (Bf X - A X))) + q * (h X ^ 2 * (A X - Bf X)) := by
      funext X; rw [hsplit X]; ring
    have i12 : Integrable (fun X => h X ^ 2 * (S X - dU X) +
        h X ^ 2 * (dU X + q * (Bf X - A X))) P := i1.add hDr
    rw [e, integral_add i12 (j1.const_mul q), integral_add i1 hDr]
  rw [hid, e3, integral_const_mul]
  have := mul_le_mul_of_nonneg_left e4 hq
  have habs := neg_abs_le (∫ X, h X * hD X ∂P)
  linarith

/-- Summation over the cells with a pointwise bound on the summed drift integrands. -/
theorem sum_abstract {α ι : Type*} [MeasurableSpace α] {P : Measure α} (S : Finset ι)
    {Lc G : ι → ℝ} {Dfun : ι → α → ℝ} {g : α → ℝ} {Z : ℝ}
    (hcell : ∀ κ ∈ S, Integrable (Dfun κ) P ∧ Lc κ ≤ ∫ X, Dfun κ X ∂P + G κ)
    (hg : Integrable g P) (hptw : ∀ᵐ X ∂P, ∑ κ ∈ S, Dfun κ X ≤ g X) (hZ : ∫ X, g X ∂P = Z) :
    ∑ κ ∈ S, Lc κ ≤ Z + ∑ κ ∈ S, G κ := by
  have h1 : ∑ κ ∈ S, Lc κ ≤ ∑ κ ∈ S, ∫ X, Dfun κ X ∂P + ∑ κ ∈ S, G κ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun κ hκ => (hcell κ hκ).2
  have h2 : ∑ κ ∈ S, ∫ X, Dfun κ X ∂P ≤ Z := by
    rw [← integral_finsetSum _ fun κ hκ => (hcell κ hκ).1, ← hZ]
    exact integral_mono_ae (integrable_finsetSum _ fun κ hκ => (hcell κ hκ).1) hg hptw
  linarith

lemma final_arith_core {Z CT CD c₁ X1 X2 X3 X4 Y3 : ℝ} (hZ : Z = 4 * CD * (1 + c₁) * X1)
    (hCD : 0 ≤ 4 * CD * (1 + c₁)) (hCT : 0 ≤ CT) (hY : Y3 ≤ X2) (h1 : 0 ≤ X1) (h2 : 0 ≤ X2)
    (h3 : 0 ≤ X3) (h4 : 0 ≤ X4) :
    Z + (CT * (X3 + Y3) + CT * (X4 + X2)) ≤
      (4 * CD * (1 + c₁) + 2 * CT) * (X1 + X2 + X3 + X4) := by
  rw [hZ]
  have := mul_le_mul_of_nonneg_left hY hCT
  nlinarith [mul_nonneg hCD h2, mul_nonneg hCD h3, mul_nonneg hCD h4, mul_nonneg hCT h1,
    mul_nonneg hCT h2, mul_nonneg hCT h3, mul_nonneg hCT h4]

/-- `H² n` is integrable for continuous `H` (compact support) and `n` under a finite measure
(explicit instance argument, so no instance search on a concrete Gibbs law is triggered). -/
theorem integrable_sq_mul_cont {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {P : Measure α} (hP : IsFiniteMeasure P) {H n : α → ℝ}
    (hH : Continuous H) (hHc : HasCompactSupport H) (hn : Continuous n) :
    Integrable (fun X => H X ^ 2 * n X) P := by
  have := hP
  have h1 : HasCompactSupport fun x => H x ^ 2 := hHc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have h2 : HasCompactSupport fun x => H x ^ 2 * n x := h1.mul_right
  have hc : Continuous fun x => H x ^ 2 * n x := (hH.pow 2).mul hn
  exact hc.integrable_of_hasCompactSupport h2

/-- One candidate cell (`sec:Rlocal#cell-weighted-ibp` before summation). -/
theorem cell_step {d N : ℕ} (hd : 2 ≤ d) (hN1 : 1 ≤ N) {s b β a T ξ b₀ : ℝ} {mexp j : ℕ}
    (hFL : FrequencyLimitStep) (hs1 : (d : ℝ) - 2 < s) (hs2 : s < d) (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hξ1 : s + 2 - d < ξ) (hξ2 : ξ < 2) (hb₀ : 0 < b₀)
    {V : OneParticle d → ℝ} (hV : ContDiff ℝ ∞ V) {f : ParticleConfig d N → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {κ : Fin d → ℤ}
    (hκ : κ ∈ cands d (wholeU d s) a T j) {W : OneParticle d → OneParticle d}
    (hW : ContDiff ℝ ∞ W)
    (hdiv : ∀ x, ∑ k, (fderiv ℝ W x (EuclideanSpace.single k 1)) k = psiQ j κ x)
    (hP : IsFiniteMeasure (wholeLaw d N s b β V)) :
    Integrable (fun X => hQ (wholeU d s) a T j κ f X ^ 2 *
        (dD (gibbsEnergy d N V s (s * b * β)) (commonField W) X +
          b₀ * side j ^ (2 - ξ) *
            (famSum (lamJ mexp j) (fun k m b' =>
                dD (dD (gibbsEnergy d N V s (s * b * β))
                  (commonField (locField ξ j (cellCenter j κ) k m b')))
                  (commonField (locField ξ j (cellCenter j κ) k m b')) X) -
              famSum (lamJ mexp j) (fun k m b' =>
                dD (cdiv (commonField (N := N) (locField ξ j (cellCenter j κ) k m b')))
                  (commonField (locField ξ j (cellCenter j κ) k m b')) X))))
        (wholeLaw d N s b β V) ∧
      ∫ X, f X ^ 2 * (wQ (wholeU d s) a T j κ X * nQ j κ X) ∂wholeLaw d N s b β V ≤
        ∫ X, hQ (wholeU d s) a T j κ f X ^ 2 *
          (dD (gibbsEnergy d N V s (s * b * β)) (commonField W) X +
            b₀ * side j ^ (2 - ξ) *
              (famSum (lamJ mexp j) (fun k m b' =>
                  dD (dD (gibbsEnergy d N V s (s * b * β))
                    (commonField (locField ξ j (cellCenter j κ) k m b')))
                    (commonField (locField ξ j (cellCenter j κ) k m b')) X) -
                famSum (lamJ mexp j) (fun k m b' =>
                  dD (cdiv (commonField (N := N) (locField ξ j (cellCenter j κ) k m b')))
                    (commonField (locField ξ j (cellCenter j κ) k m b')) X)))
          ∂wholeLaw d N s b β V +
        (2 * |∫ X, hQ (wholeU d s) a T j κ f X *
            dD (hQ (wholeU d s) a T j κ f) (commonField W) X ∂wholeLaw d N s b β V| +
          b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
            dD (hQ (wholeU d s) a T j κ f)
              (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
            ∂wholeLaw d N s b β V) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hcoup : 0 ≤ s * b * β := by positivity
  have hq0 : 0 ≤ b₀ * side j ^ (2 - ξ) :=
    mul_nonneg hb₀.le (Real.rpow_nonneg (side_pos j).le _)
  have hlam : 0 < lamJ mexp j := div_pos (pow_pos (JJ_pos j) _) (side_pos j)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_cast)
  set H := hQ (wholeU d s) a T j κ f with hH
  have hh1 : ContDiff ℝ 1 H := (contDiff_hQ hκ hf).of_le (by norm_cast)
  have hhc : HasCompactSupport H := hasCompactSupport_hQ (wholeU d s) a T j κ hfc
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_cast)
  obtain ⟨i1, -, e3⟩ := first_order_cell (N := N) (by omega) hs0 hcoup V hV1 H hh1 hhc
    W hW1 (psiQ j κ) hdiv
  obtain ⟨j1, -, e4⟩ := hFL d N s b β hd hN1 hs1 hs2 hb hβ0 V hV ξ hξ1 hξ2 (lamJ mexp j)
    hlam j (cellCenter j κ) H hh1 hhc
  have hn : Integrable (fun X => H X ^ 2 * nQ j κ X) (wholeLaw d N s b β V) :=
    integrable_sq_mul_cont hP hh1.continuous hhc (continuous_nQ j κ)
  have hc := cell_abstract (P := wholeLaw d N s b β V) (h := H) (n := fun X => nQ j κ X)
    (S := fun X => ∑ i, psiQ j κ (ParticlePosition X i))
    (dU := fun X => dD (gibbsEnergy d N V s (s * b * β)) (commonField W) X)
    (A := fun X => famSum (lamJ mexp j) (fun k m b' =>
      dD (cdiv (commonField (N := N) (locField ξ j (cellCenter j κ) k m b')))
        (commonField (locField ξ j (cellCenter j κ) k m b')) X))
    (Bf := fun X => famSum (lamJ mexp j) (fun k m b' =>
      dD (dD (gibbsEnergy d N V s (s * b * β))
        (commonField (locField ξ j (cellCenter j κ) k m b')))
        (commonField (locField ξ j (cellCenter j κ) k m b')) X))
    (F := fun X => famSum (lamJ mexp j) (fun k m b' =>
      dD H (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2))
    (hD := fun X => dD H (commonField W) X) hq0 hn i1 (fun X => rfl) e3 j1 e4
  refine ⟨hc.1, ?_⟩
  have hlhs : ∫ X, f X ^ 2 * (wQ (wholeU d s) a T j κ X * nQ j κ X) ∂wholeLaw d N s b β V =
      ∫ X, H X ^ 2 * nQ j κ X ∂wholeLaw d N s b β V := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hH]; rw [hQ_sq hκ]; ring
  rw [hlhs]; exact hc.2

/-! ### Assembly -/

/-- **`eq:eu-summed-selection`** from the four core steps and `eq:first`. -/
theorem summedSelection_of_core (hF : FieldStep) (hFL : FrequencyLimitStep) (hD : DriftStep)
    (hT : TestCostStep) : SummedSelectionStep := by
  intro d s b B Lam hd hs1 hs2 hb hLam a T η ha hη hηu
  obtain ⟨ξ, mexp, δ, hξ1, hξ2, hmξ, hδ, hD'⟩ := hD d s b B Lam hd hs1 hs2 hb hLam η hη hηu
  obtain ⟨CW, hCW, hW⟩ := hF d (by omega)
  obtain ⟨b₀, hb₀, r₀, hr₀, CD, hCD, hdrift⟩ := hD' CW hCW
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < ξ := by linarith
  obtain ⟨CT, hCT, hcost⟩ :=
    hT d s b B Lam hd hs1 hs2 hb hLam a T η ha hη hηu ξ mexp hξ0 hξ2 CW hCW b₀ hb₀
  have hu0 : 0 ≤ wholeU d s := by unfold wholeU; positivity
  have hc₁ : 0 ≤ |T| + Real.sqrt d + 1 + wholeU d s / a := by
    have := div_nonneg hu0 ha.le; positivity
  refine ⟨δ, ξ, mexp, hδ, hξ0, hmξ, min r₀ 1, lt_min hr₀ one_pos,
    4 * CD * (1 + (|T| + Real.sqrt d + 1 + wholeU d s / a)) + 2 * CT, by positivity, ?_⟩
  intro N hN2 β hβ0 hβB V hV f hf hfc j hlo hhi
  have hN1 : 1 ≤ N := by omega
  have hB : 0 ≤ B := hβ0.trans hβB
  have hr0 : side j ≤ r₀ := hhi.trans (min_le_left _ _)
  have hr1 : side j ≤ 1 := hhi.trans (min_le_right _ _)
  by_cases hint : Integrable fun x => Real.exp (-V x)
  swap
  · rw [wholeLaw_eq_zero_of_not_integrable hN1 hint]
    simp [PhysicalEnergy]
  have hProb : IsProbabilityMeasure (wholeLaw d N s b β V) :=
    (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (d := d) (N := N) (by omega) hs0
      (by positivity) V hint).1
  have hFin : IsFiniteMeasure (wholeLaw d N s b β V) :=
    ⟨by rw [hProb.measure_univ]; exact ENNReal.one_lt_top⟩
  choose Wf hWf using hW j
  have hTC := hcost N hN2 β hβ0 hβB V hV f hf hfc j hlo hr1 Wf fun κ => (hWf κ).1
  have hq0 : 0 ≤ b₀ * side j ^ (2 - ξ) :=
    mul_nonneg hb₀.le (Real.rpow_nonneg (side_pos j).le _)
  have hlam : 0 < lamJ mexp j := div_pos (pow_pos (JJ_pos j) _) (side_pos j)
  have hcell := fun κ (hκ : κ ∈ cands d (wholeU d s) a T j) =>
    cell_step (mexp := mexp) hd hN1 hFL hs1 hs2 hb hβ0 hξ1 hξ2 hb₀ hV.1 hf hfc hκ
      (hWf κ).1.1 (hWf κ).2 hFin
  -- pointwise bound of the summed drift
  have hae : ∀ᵐ X ∂wholeLaw d N s b β V, β = 0 ∨ X ∉ CollisionSet d N := by
    rcases hβ0.eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun X => Or.inl h0.symm
    · have h0 : wholeLaw d N s b β V (CollisionSet d N) = 0 :=
        gibbsLaw_collisionSet_eq_zero (by omega) hs0 (by positivity) V hV.1.continuous
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with X hX using Or.inr hX
  have hK0 : 0 ≤ Kj mexp j := pow_nonneg (JJ_pos j).le _
  have hptw : ∀ᵐ X ∂wholeLaw d N s b β V, ∑ κ ∈ cands d (wholeU d s) a T j,
      hQ (wholeU d s) a T j κ f X ^ 2 *
        (dD (gibbsEnergy d N V s (s * b * β)) (commonField (Wf κ)) X +
          b₀ * side j ^ (2 - ξ) *
            (famSum (lamJ mexp j) (fun k m b' =>
                dD (dD (gibbsEnergy d N V s (s * b * β))
                  (commonField (locField ξ j (cellCenter j κ) k m b')))
                  (commonField (locField ξ j (cellCenter j κ) k m b')) X) -
              famSum (lamJ mexp j) (fun k m b' =>
                dD (cdiv (commonField (N := N) (locField ξ j (cellCenter j κ) k m b')))
                  (commonField (locField ξ j (cellCenter j κ) k m b')) X))) ≤
      f X ^ 2 * (4 * CD * (1 + (|T| + Real.sqrt d + 1 + wholeU d s / a)) *
        (mr N (wholeU d s) j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ) +
          B * Kj mexp j ^ (s + 2) * side j ^ (wholeU d s - s)))) := by
    filter_upwards [hae] with X hX
    have hsum := sum_wQ_drift_le (d := d) hN1 (u := wholeU d s) (a := a) (T := T) hu0 ha j X
      (CD := CD) (B := B) (δ := δ) (ξ := ξ) (s := s) hCD hB hK0
    refine (Finset.sum_le_sum fun κ hκ => ?_).trans
      ((le_of_eq (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)))
    have hdr := hdrift N hN2 β hβ0 hβB V hV j hlo hr0 (cellCenter j κ) (Wf κ) (hWf κ).1 X hX
    rw [hQ_sq hκ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdr (wQ_pos hκ X).le)
      (sq_nonneg _)
  have hf2 : Integrable (fun X => f X ^ 2) (wholeLaw d N s b β V) := by
    have := integrable_sq_mul_cont hFin hf.continuous hfc (continuous_const (y := (1 : ℝ)))
    simpa using this
  have hsum := sum_abstract (cands d (wholeU d s) a T j) hcell (hf2.mul_const _) hptw
    (by rw [integral_mul_const])
  refine hsum.trans ?_
  -- final arithmetic
  have hE00 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw d N s b β V := integral_nonneg fun X => sq_nonneg _
  have hEn0 : 0 ≤ PhysicalEnergy (wholeLaw d N s b β V) f :=
    integral_nonneg fun X => sq_nonneg _
  have hJ := one_le_JJ j
  have hm0 : 0 ≤ mr N (wholeU d s) j := mr_nonneg _ _ _
  have hX1 : 0 ≤ mr N (wholeU d s) j * (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
      B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU d s - s)) *
      ∫ X, f X ^ 2 ∂wholeLaw d N s b β V := by
    have : 0 ≤ (JJ j ^ mexp) ^ (-ξ) := Real.rpow_nonneg (pow_nonneg (JJ_pos j).le _) _
    have : 0 ≤ (JJ j ^ mexp) ^ (s + 2) := Real.rpow_nonneg (pow_nonneg (JJ_pos j).le _) _
    have : 0 ≤ side j ^ δ := Real.rpow_nonneg (side_pos j).le _
    have : 0 ≤ side j ^ (wholeU d s - s) := Real.rpow_nonneg (side_pos j).le _
    have := JJ_pos j
    positivity
  have hX2 : 0 ≤ JJ j ^ 6 * ∫ X, f X ^ 2 ∂wholeLaw d N s b β V := by
    have := JJ_pos j; positivity
  have hX3 : 0 ≤ side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂wholeLaw d N s b β V) *
      PhysicalEnergy (wholeLaw d N s b β V) f) :=
    mul_nonneg (side_pos j).le (Real.sqrt_nonneg _)
  have hX4 : 0 ≤ mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f := by
    have := side_pos j; positivity
  have hY : JJ j ^ 3 * ∫ X, f X ^ 2 ∂wholeLaw d N s b β V ≤
      JJ j ^ 6 * ∫ X, f X ^ 2 ∂wholeLaw d N s b β V :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ (by norm_num)) hE00
  refine (add_le_add le_rfl hTC).trans ?_
  refine (final_arith_core (CD := CD) (c₁ := |T| + Real.sqrt d + 1 + wholeU d s / a) ?_
    (by positivity) hCT hY hX1 hX2 hX3 hX4).trans (le_of_eq ?_)
  · simp only [Kj]; ring
  · ring

/-- **`eq:Rmeso`** from the four core steps. -/
theorem rmeso_of_core (hF : FieldStep) (hFL : FrequencyLimitStep) (hD : DriftStep)
    (hT : TestCostStep) : RmesoStmt :=
  rmeso_of_summedSelection (summedSelection_of_core hF hFL hD hT)

end RieszPoincare.Providers.WholeRmeso
