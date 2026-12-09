module

public import Mathlib
public import UniformLSI.Lib.CondPI.Defs
public import UniformLSI.Lib.UpperLap.Main
public import UniformLSI.Lib.UpperLap.Lift
public import UniformLSI.Lib.Port.Collision

/-!
# Weighted Poincaré inequalities on the one-particle carrier

For a bounded measurable weight `W ≥ 0` on `Config d 1` with `∫ W > 0`, `WeightedPI W C` is the
unnormalized form `∫ W (f - m_W f)² ≤ C ∫ W |∇f|²` of `Var_ν f ≤ C ν|∇f|²`, `ν = W m / ∫ W`.
We prove: the smooth-potential case (upper-Laplacian Poincaré plus bounded multiplier
comparison), stability under `L¹` convergence of the weights, and the translation back to
`condRef`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace UniformLSI.Lib.CondPI

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap

variable {d : ℕ}

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def BddMeas (F : Config d 1 → ℝ) : Prop := Measurable F ∧ ∃ C, ∀ X, |F X| ≤ C

namespace BddMeas

theorem integrable {F : Config d 1 → ℝ} (hF : BddMeas F) : Integrable F (configHaar d 1) := by
  obtain ⟨hm, C, hC⟩ := hF
  exact integrable_of_bound hm hC

theorem mul {F G : Config d 1 → ℝ} (hF : BddMeas F) (hG : BddMeas G) :
    BddMeas (fun X => F X * G X) := by
  obtain ⟨hFm, CF, hCF⟩ := hF
  obtain ⟨hGm, CG, hCG⟩ := hG
  refine ⟨hFm.mul hGm, CF * CG, fun X => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hCF X) (hCG X) (abs_nonneg _) ((abs_nonneg _).trans (hCF X))

theorem sub {F G : Config d 1 → ℝ} (hF : BddMeas F) (hG : BddMeas G) :
    BddMeas (fun X => F X - G X) := by
  obtain ⟨hFm, CF, hCF⟩ := hF
  obtain ⟨hGm, CG, hCG⟩ := hG
  exact ⟨hFm.sub hGm, CF + CG, fun X => (abs_sub _ _).trans (add_le_add (hCF X) (hCG X))⟩

theorem const (a : ℝ) : BddMeas (fun _ : Config d 1 => a) := ⟨measurable_const, |a|, fun _ => le_rfl⟩

theorem pow {F : Config d 1 → ℝ} (hF : BddMeas F) (n : ℕ) : BddMeas (fun X => F X ^ n) := by
  induction n with
  | zero => simpa using const (d := d) 1
  | succ n ih =>
    have := ih.mul hF
    simpa [pow_succ] using this

theorem abs {F : Config d 1 → ℝ} (hF : BddMeas F) : BddMeas (fun X => |F X|) := by
  obtain ⟨hFm, CF, hCF⟩ := hF
  exact ⟨hFm.abs, CF, fun X => by rw [abs_abs]; exact hCF X⟩

theorem of_liftCont {F : Config d 1 → ℝ} (hF : LiftCont F) : BddMeas F := by
  obtain ⟨h, hc, hh⟩ := hF
  have e : F = fun X => h (coverRep X) := funext hh
  refine ⟨by rw [e]; exact hc.measurable.comp Calculus.measurable_coverRep, ?_⟩
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hc
  exact ⟨C, fun X => by rw [hh, ← Real.norm_eq_abs]; exact hC X⟩

end BddMeas

theorem exists_bound_bddMeas {F : Config d 1 → ℝ} (hF : BddMeas F) :
    ∃ C, 0 ≤ C ∧ ∀ X, |F X| ≤ C := by
  obtain ⟨_, C, hC⟩ := hF
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

/-! ### Weighted means and the weighted Poincaré inequality -/

/-- Weighted mean `m_W f = ∫ W f / ∫ W`. -/
noncomputable def wMean (W f : Config d 1 → ℝ) : ℝ :=
  (∫ X, W X * f X ∂configHaar d 1) / ∫ X, W X ∂configHaar d 1

/-- Unnormalized weighted Poincaré inequality with constant `C`. -/
def WeightedPI (W : Config d 1 → ℝ) (C : ℝ) : Prop :=
  ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
    ∫ X, W X * (f X - wMean W f) ^ 2 ∂configHaar d 1 ≤
      C * ∫ X, W X * ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1

theorem integral_weight_sq_sub {W f : Config d 1 → ℝ} (hW : BddMeas W) (hf : BddMeas f) (c : ℝ) :
    ∫ X, W X * (f X - c) ^ 2 ∂configHaar d 1 =
      ∫ X, W X * f X ^ 2 ∂configHaar d 1 - 2 * c * ∫ X, W X * f X ∂configHaar d 1 +
        c ^ 2 * ∫ X, W X ∂configHaar d 1 := by
  have I2 : Integrable (fun X => W X * f X ^ 2) (configHaar d 1) := (hW.mul (hf.pow 2)).integrable
  have I1 : Integrable (fun X => 2 * c * (W X * f X)) (configHaar d 1) :=
    (hW.mul hf).integrable.const_mul _
  have I0 : Integrable (fun X => c ^ 2 * W X) (configHaar d 1) := hW.integrable.const_mul _
  have I21 : Integrable (fun X => W X * f X ^ 2 - 2 * c * (W X * f X)) (configHaar d 1) :=
    I2.sub I1
  have e : ∀ X, W X * (f X - c) ^ 2 = W X * f X ^ 2 - 2 * c * (W X * f X) + c ^ 2 * W X :=
    fun X => by ring
  simp_rw [e]
  rw [integral_add I21 I0, integral_sub I2 I1, integral_const_mul, integral_const_mul]

/-- The weighted mean minimizes the weighted quadratic deviation. -/
theorem integral_weight_sq_sub_wMean_le {W f : Config d 1 → ℝ} (hW : BddMeas W) (hf : BddMeas f)
    (hpos : 0 < ∫ X, W X ∂configHaar d 1) (b : ℝ) :
    ∫ X, W X * (f X - wMean W f) ^ 2 ∂configHaar d 1 ≤
      ∫ X, W X * (f X - b) ^ 2 ∂configHaar d 1 := by
  rw [integral_weight_sq_sub hW hf, integral_weight_sq_sub hW hf]
  set S0 := ∫ X, W X ∂configHaar d 1
  set S1 := ∫ X, W X * f X ∂configHaar d 1
  set a := wMean W f with ha
  have hS1 : S1 = a * S0 := by
    rw [ha]; show S1 = S1 / S0 * S0; exact (div_mul_cancel₀ S1 hpos.ne').symm
  have key : (∫ X, W X * f X ^ 2 ∂configHaar d 1 - 2 * b * S1 + b ^ 2 * S0) -
      (∫ X, W X * f X ^ 2 ∂configHaar d 1 - 2 * a * S1 + a ^ 2 * S0) = S0 * (b - a) ^ 2 := by
    rw [hS1]; ring
  have : 0 ≤ S0 * (b - a) ^ 2 := mul_nonneg hpos.le (sq_nonneg _)
  linarith

theorem abs_wMean_le {W f : Config d 1 → ℝ} (hW : BddMeas W) (hW0 : ∀ X, 0 ≤ W X)
    (hf : BddMeas f) (hpos : 0 < ∫ X, W X ∂configHaar d 1) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    |wMean W f| ≤ M := by
  unfold wMean
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∫ X, W X * f X ∂configHaar d 1| ≤ ∫ X, |W X * f X| ∂configHaar d 1 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ X, M * W X ∂configHaar d 1 :=
        integral_mono (hW.mul hf).abs.integrable (hW.integrable.const_mul M) fun X => by
          rw [abs_mul, abs_of_nonneg (hW0 X), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM X) (hW0 X)
    _ = M * ∫ X, W X ∂configHaar d 1 := integral_const_mul _ _

/-! ### The smooth case -/

/-- Upper-Laplacian Poincaré for `e^{-V}` plus multiplier comparison for `q`. -/
theorem weightedPI_of_smooth {K L C0 : ℝ} (hC00 : 0 ≤ C0)
    (hC0 : ∀ (V : Config d 1 → ℝ) (_hV : IsSmoothTest V), (∀ X, 0 ≤ V X) →
      ∫ X, V X ∂configHaar d 1 ≤ K → (∀ X, covLap V X ≤ L) →
      ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
        ∫ X, (f X - ∫ Y, f Y ∂torusGroundRef V) ^ 2 ∂torusGroundRef V ≤
          C0 * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂torusGroundRef V)
    {V : Config d 1 → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X)
    (hVK : ∫ X, V X ∂configHaar d 1 ≤ K) (hVL : ∀ X, covLap V X ≤ L)
    {q : Torus d → ℝ} (hqm : Measurable q) {qm qp : ℝ} (hqm0 : 0 < qm)
    (hq : ∀ z, qm ≤ q z ∧ q z ≤ qp) :
    WeightedPI (fun X => q (X 0) * Real.exp (-V X)) (qp / qm * C0) := by
  intro f hf
  have hZ := torusGroundZ_pos hV
  set Z := torusGroundZ V
  set b := ∫ Y, f Y ∂torusGroundRef V with hb
  have hU := hC0 V hV hV0 hVK hVL f hf
  rw [← hb] at hU
  have h1 : ∫ X, (f X - b) ^ 2 ∂torusGroundRef V =
      (∫ X, Real.exp (-V X) * (f X - b) ^ 2 ∂configHaar d 1) / Z := by
    rw [integral_torusGroundRef hV, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
  have h2 : ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂torusGroundRef V =
      (∫ X, Real.exp (-V X) * ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1) / Z := by
    rw [integral_torusGroundRef hV, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
  rw [h1, h2, mul_div_assoc', div_le_div_iff_of_pos_right hZ] at hU
  -- bounded measurable pieces
  have bq : BddMeas (fun X : Config d 1 => q (X 0)) :=
    ⟨hqm.comp (measurable_pi_apply 0), max |qm| |qp|, fun X => by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le qm, le_max_left |qm| |qp|, (hq (X 0)).1]
      · linarith [le_abs_self qp, le_max_right |qm| |qp|, (hq (X 0)).2]⟩
  have be : BddMeas (fun X : Config d 1 => Real.exp (-V X)) :=
    ⟨(measurable_of_isSmoothTest hV).neg.exp, 1, fun X => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hV0 X))⟩
  have bW : BddMeas (fun X : Config d 1 => q (X 0) * Real.exp (-V X)) := bq.mul be
  have bf : BddMeas f := BddMeas.of_liftCont (liftCont_of_isSmoothTest hf)
  have bg : BddMeas (fun X => ‖labeledGradient f hf X‖) :=
    BddMeas.of_liftCont (liftCont_norm_labeledGradient hf)
  have hW0 : ∀ X : Config d 1, 0 < q (X 0) * Real.exp (-V X) := fun X =>
    mul_pos (hqm0.trans_le (hq (X 0)).1) (Real.exp_pos _)
  have hWpos : 0 < ∫ X, q (X 0) * Real.exp (-V X) ∂configHaar d 1 := by
    rw [integral_pos_iff_support_of_nonneg (fun X => (hW0 X).le) bW.integrable]
    have : Function.support (fun X : Config d 1 => q (X 0) * Real.exp (-V X)) = Set.univ :=
      Set.eq_univ_of_forall fun X => (hW0 X).ne'
    rw [this, measure_univ]
    exact zero_lt_one
  have hqp0 : 0 ≤ qp := hqm0.le.trans ((hq 0).1.trans (hq 0).2)
  calc ∫ X, q (X 0) * Real.exp (-V X) *
        (f X - wMean (fun X => q (X 0) * Real.exp (-V X)) f) ^ 2 ∂configHaar d 1
      ≤ ∫ X, q (X 0) * Real.exp (-V X) * (f X - b) ^ 2 ∂configHaar d 1 :=
        integral_weight_sq_sub_wMean_le bW bf hWpos b
    _ ≤ ∫ X, qp * (Real.exp (-V X) * (f X - b) ^ 2) ∂configHaar d 1 :=
        integral_mono (bW.mul ((bf.sub (BddMeas.const b)).pow 2)).integrable
          ((be.mul ((bf.sub (BddMeas.const b)).pow 2)).integrable.const_mul qp) fun X => by
            have := mul_le_mul_of_nonneg_right (hq (X 0)).2
              (mul_nonneg (Real.exp_pos (-V X)).le (sq_nonneg (f X - b)))
            simp only
            linarith [this, show q (X 0) * Real.exp (-V X) * (f X - b) ^ 2 =
              q (X 0) * (Real.exp (-V X) * (f X - b) ^ 2) by ring]
    _ = qp * ∫ X, Real.exp (-V X) * (f X - b) ^ 2 ∂configHaar d 1 := integral_const_mul _ _
    _ ≤ qp * (C0 * ∫ X, Real.exp (-V X) * ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1) :=
        mul_le_mul_of_nonneg_left hU hqp0
    _ ≤ qp * (C0 * ((1 / qm) * ∫ X, q (X 0) * Real.exp (-V X) *
          ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC00) hqp0
        rw [← integral_const_mul]
        refine integral_mono (be.mul (bg.pow 2)).integrable
          ((bW.mul (bg.pow 2)).integrable.const_mul _) fun X => ?_
        simp only
        have hq1 : 1 ≤ 1 / qm * q (X 0) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hqm0, one_mul]; exact (hq (X 0)).1
        have hnn : 0 ≤ Real.exp (-V X) * ‖labeledGradient f hf X‖ ^ 2 :=
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        have := mul_le_mul_of_nonneg_right hq1 hnn
        linarith [this, show 1 / qm * (q (X 0) * Real.exp (-V X) * ‖labeledGradient f hf X‖ ^ 2) =
          1 / qm * q (X 0) * (Real.exp (-V X) * ‖labeledGradient f hf X‖ ^ 2) by ring]
    _ = qp / qm * C0 * ∫ X, q (X 0) * Real.exp (-V X) *
          ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1 := by ring

/-! ### Stability under `L¹` convergence of the weights -/

theorem weightedPI_of_tendsto {W : Config d 1 → ℝ} {Wn : ℕ → Config d 1 → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hW : BddMeas W) (hWpos : 0 < ∫ X, W X ∂configHaar d 1)
    (hWn : ∀ n, BddMeas (Wn n)) (hWn0 : ∀ n X, 0 ≤ Wn n X)
    (hWnpos : ∀ n, 0 < ∫ X, Wn n X ∂configHaar d 1)
    (hlim : Tendsto (fun n => ∫ X, |Wn n X - W X| ∂configHaar d 1) atTop (𝓝 0))
    (hPI : ∀ n, WeightedPI (Wn n) C) : WeightedPI W C := by
  intro f hf
  have bf : BddMeas f := BddMeas.of_liftCont (liftCont_of_isSmoothTest hf)
  have bg : BddMeas (fun X => ‖labeledGradient f hf X‖) :=
    BddMeas.of_liftCont (liftCont_norm_labeledGradient hf)
  obtain ⟨Mf, hMf0, hMf⟩ := exists_bound_bddMeas bf
  obtain ⟨Mg, hMg0, hMg⟩ := exists_bound_bddMeas bg
  set a := wMean W f
  set δ : ℕ → ℝ := fun n => ∫ X, |Wn n X - W X| ∂configHaar d 1 with hδ
  set E := ∫ X, W X * ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1 with hE
  have key : ∀ n, ∫ X, W X * (f X - a) ^ 2 ∂configHaar d 1 ≤
      C * E + (C * Mg ^ 2 + 4 * Mf ^ 2) * δ n := by
    intro n
    set an := wMean (Wn n) f
    have han : |an| ≤ Mf := abs_wMean_le (hWn n) (hWn0 n) bf (hWnpos n) hMf
    have bd : BddMeas (fun X => |Wn n X - W X|) := ((hWn n).sub hW).abs
    have s1 := integral_weight_sq_sub_wMean_le hW bf hWpos an
    have s2 : ∫ X, W X * (f X - an) ^ 2 ∂configHaar d 1 ≤
        ∫ X, Wn n X * (f X - an) ^ 2 ∂configHaar d 1 + 4 * Mf ^ 2 * δ n := by
      have hsq : ∀ X, (f X - an) ^ 2 ≤ 4 * Mf ^ 2 := by
        intro X
        have : |f X - an| ≤ 2 * Mf := (abs_sub _ _).trans (by linarith [hMf X])
        nlinarith [abs_nonneg (f X - an), sq_abs (f X - an)]
      have I1 := (hW.mul ((bf.sub (BddMeas.const an)).pow 2)).integrable
      have I2 := ((hWn n).mul ((bf.sub (BddMeas.const an)).pow 2)).integrable
      have I12 : Integrable (fun X => W X * (f X - an) ^ 2 - Wn n X * (f X - an) ^ 2)
          (configHaar d 1) := I1.sub I2
      have h := integral_mono I12 (bd.integrable.mul_const (4 * Mf ^ 2)) fun X => by
        simp only
        rw [← sub_mul]
        calc (W X - Wn n X) * (f X - an) ^ 2 ≤ |Wn n X - W X| * (f X - an) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [abs_sub_comm]; exact le_abs_self _
          _ ≤ |Wn n X - W X| * (4 * Mf ^ 2) :=
              mul_le_mul_of_nonneg_left (hsq X) (abs_nonneg _)
      rw [integral_sub I1 I2, integral_mul_const] at h
      linarith
    have s3 := hPI n f hf
    have s4 : ∫ X, Wn n X * ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1 ≤ E + Mg ^ 2 * δ n := by
      have I1 := ((hWn n).mul (bg.pow 2)).integrable
      have I2 := (hW.mul (bg.pow 2)).integrable
      have I12 : Integrable (fun X => Wn n X * ‖labeledGradient f hf X‖ ^ 2 -
          W X * ‖labeledGradient f hf X‖ ^ 2) (configHaar d 1) := I1.sub I2
      have h := integral_mono I12 (bd.integrable.mul_const (Mg ^ 2)) fun X => by
        simp only
        rw [← sub_mul]
        have hg2 : ‖labeledGradient f hf X‖ ^ 2 ≤ Mg ^ 2 := by
          have := hMg X
          rw [abs_of_nonneg (norm_nonneg _)] at this
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        calc (Wn n X - W X) * ‖labeledGradient f hf X‖ ^ 2 ≤
            |Wn n X - W X| * ‖labeledGradient f hf X‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          _ ≤ |Wn n X - W X| * Mg ^ 2 := mul_le_mul_of_nonneg_left hg2 (abs_nonneg _)
      rw [integral_sub I1 I2, integral_mul_const] at h
      linarith
    have s34 := mul_le_mul_of_nonneg_left s4 hC
    nlinarith
  have hT : Tendsto (fun n => C * E + (C * Mg ^ 2 + 4 * Mf ^ 2) * δ n) atTop
      (𝓝 (C * E + (C * Mg ^ 2 + 4 * Mf ^ 2) * 0)) :=
    tendsto_const_nhds.add (hlim.const_mul _)
  rw [mul_zero, add_zero] at hT
  exact ge_of_tendsto' hT key

/-! ### Back to `condRef` -/

theorem condRef_pi_of_weightedPI {q U : Torus d → ℝ}
    (hW : BddMeas (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0))))
    (hW0 : ∀ X : Config d 1, 0 ≤ q (X 0) * Real.exp (-U (X 0))) (hZ : 0 < condZ q U) {C : ℝ}
    (hPI : WeightedPI (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0))) C)
    (f : Config d 1 → ℝ) (hf : IsSmoothTest f) :
    ∫ X, (f X - ∫ Y, f Y ∂condRef q U) ^ 2 ∂condRef q U ≤
      C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂condRef q U := by
  have hm : Measurable fun X : Config d 1 =>
      ENNReal.ofReal (q (X 0) * Real.exp (-U (X 0)) / condZ q U) :=
    ENNReal.measurable_ofReal.comp (hW.1.div_const _)
  have hint : ∀ F : Config d 1 → ℝ, ∫ X, F X ∂condRef q U =
      (∫ X, q (X 0) * Real.exp (-U (X 0)) * F X ∂configHaar d 1) / condZ q U := by
    intro F
    rw [condRef, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (hW0 X) hZ.le)]
    ring
  have hmean : ∫ Y, f Y ∂condRef q U = wMean (fun X => q (X 0) * Real.exp (-U (X 0))) f := by
    rw [hint, wMean]; rfl
  rw [hmean, hint, hint, mul_div_assoc', div_le_div_iff_of_pos_right hZ]
  exact hPI f hf

end UniformLSI.Lib.CondPI
