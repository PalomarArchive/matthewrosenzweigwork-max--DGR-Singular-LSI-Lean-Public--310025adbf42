module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Tilt
public import UniformLSI.Lib.SmoothTransfer.Emp
public import UniformLSI.Lib.SmoothTransfer.Quad
public import UniformLSI.Lib.SmoothTransfer.Calc

/-!
# The Gaussian channel

For a finite-feature kernel `K(x - x') = c₀ + Σ_j λ_j φ_j(x) φ_j(x')`, the single-law transfer
(`tilt_transfer`) is applied to `u_y = f e^{G_y}` with `u_y² = f² g_{μ(X)}(y)`, `μ_j = τ_j s_j/√N`,
at the empirical reference law of `u_y²`, and integrated over `y ∈ ℝ^ι`. Optimising the channel
widths gives the defect `Σ_j κ_j √λ_j · √((1+η) A β c₂ / 2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState UniformLSI.Lib.LSI

variable {d N : ℕ}

/-! ### Elementary facts -/

theorem integral_wmean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {w a : Ω → ℝ} (hw : BM w) (ha : BM a) (hW : 0 < ∫ x, w x ∂P) (c : ℝ) :
    ∫ x, w x * (a x - (∫ y, w y * a y ∂P) / ∫ y, w y ∂P) ^ 2 ∂P ≤
      ∫ x, w x * (a x - c) ^ 2 ∂P := by
  set W := ∫ y, w y ∂P
  set m := (∫ y, w y * a y ∂P) / W
  have hm : ∫ y, w y * a y ∂P = m * W := by simp only [m]; rw [div_mul_cancel₀ _ hW.ne']
  have key : (fun x => w x * (a x - c) ^ 2) = fun x => w x * (a x - m) ^ 2 +
      (2 * (m - c)) * (w x * a x) + (c ^ 2 - m ^ 2) * w x := by funext x; ring
  have i1 : Integrable (fun x => w x * (a x - m) ^ 2) P :=
    (hw.mul ((ha.sub (BM.const m)).pow 2)).integrable
  have i2 : Integrable (fun x => (2 * (m - c)) * (w x * a x)) P :=
    ((hw.mul ha).const_mul _).integrable
  have i12 : Integrable (fun x => w x * (a x - m) ^ 2 + (2 * (m - c)) * (w x * a x)) P :=
    i1.add i2
  have i3 : Integrable (fun x => (c ^ 2 - m ^ 2) * w x) P := (hw.const_mul _).integrable
  rw [key, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, hm]
  nlinarith [mul_nonneg hW.le (sq_nonneg (m - c))]

theorem norm_add_smul_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (w : E) (t : ℝ) (k : ι → ℝ) (V : ι → E) :
    ‖w + t • ∑ j, k j • V j‖ ^ 2 = ‖w‖ ^ 2 + ∑ j, 2 * t * k j * inner ℝ w (V j) +
      ∑ j, ∑ l, t ^ 2 * k j * k l * inner ℝ (V j) (V l) := by
  have h1 : 2 * inner ℝ w (t • ∑ j, k j • V j) = ∑ j, 2 * t * k j * inner ℝ w (V j) := by
    rw [real_inner_smul_right, inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]; ring
  have h2 : ‖t • ∑ j, k j • V j‖ ^ 2 = ∑ j, ∑ l, t ^ 2 * k j * k l * inner ℝ (V j) (V l) := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, sum_inner,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_right]; ring
  rw [norm_add_sq_real, h1, h2]

theorem sum_sum_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (δ z : ι → ℝ) (F : ℝ) :
    ∑ j, ∑ l, (if j = l then δ j else 0) * F * (z j * z l) = ∑ j, δ j * F * z j ^ 2 := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]

/-- `t ↦ X + a t + b / t` bounds give `X + 2 √(ab)`. -/
theorem le_add_two_sqrt_of_forall {E X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t, 0 < t → E ≤ X + a * t + b / t) : E ≤ X + 2 * Real.sqrt (a * b) := by
  have hε : ∀ ε, 0 < ε → E ≤ X + 2 * (Real.sqrt (a + ε) * Real.sqrt (b + ε)) := fun ε hε => by
    have hp : 0 < Real.sqrt (a + ε) := Real.sqrt_pos.2 (by linarith)
    have hq : 0 < Real.sqrt (b + ε) := Real.sqrt_pos.2 (by linarith)
    have hp2 := Real.sq_sqrt (show 0 ≤ a + ε by linarith)
    have hq2 := Real.sq_sqrt (show 0 ≤ b + ε by linarith)
    set p := Real.sqrt (a + ε)
    set q := Real.sqrt (b + ε)
    have h1 := h (q / p) (div_pos hq hp)
    have e1 : a * (q / p) ≤ p * q := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ hp]
      nlinarith [mul_pos hp hq]
    have e2 : b / (q / p) ≤ p * q := by
      rw [div_div_eq_mul_div, div_le_iff₀ hq]
      nlinarith [mul_pos hp hq]
    linarith
  have hc : Continuous fun ε : ℝ => X + 2 * (Real.sqrt (a + ε) * Real.sqrt (b + ε)) := by
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε (hε' : 0 < ε) => hε ε hε')
  simpa [Real.sqrt_mul ha] using this

/-! ### Gaussian channel potentials -/

/-- `c_ι = -(|ι| log √(2π)) / 2`, so that `e^{2 c_ι} = (2π)^{-|ι|/2}`. -/
noncomputable def gconst (ι : Type*) [Fintype ι] : ℝ :=
  -(Fintype.card ι * Real.log (Real.sqrt (2 * Real.pi))) / 2

theorem exp_sq_eq_gk {ι : Type*} [Fintype ι] (m y : ι → ℝ) :
    Real.exp (gconst ι + ∑ j, (-1 / 4 : ℝ) * (m j - y j) ^ 2) ^ 2 = gk m y := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [← Real.exp_nat_mul]
  have : ((2 : ℕ) : ℝ) * (gconst ι + ∑ j, (-1 / 4 : ℝ) * (m j - y j) ^ 2) =
      (Fintype.card ι : ℝ) * (-Real.log (Real.sqrt (2 * Real.pi))) +
        ∑ j, (-(y j - m j) ^ 2 / 2) := by
    unfold gconst
    rw [mul_add, Finset.mul_sum]
    push_cast
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hs, Real.exp_sum]
  unfold gk gpdf
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- `G_y(X) = c_ι - ¼ Σ_j (b_j s_j(X) - y_j)²`. -/
noncomputable def gaussPot {ι : Type*} [Fintype ι] (b : ι → ℝ) (s : ι → Config d N → ℝ)
    (y : ι → ℝ) (X : Config d N) : ℝ :=
  gconst ι + ∑ j, (-1 / 4 : ℝ) * (b j * s j X - y j) ^ 2

theorem isSmoothTest_gaussPot {ι : Type*} [Fintype ι] {s : ι → Config d N → ℝ}
    (hs : ∀ j, IsSmoothTest (s j)) (b y : ι → ℝ) : IsSmoothTest (gaussPot b s y) :=
  isSmoothTest_quad hs (gconst ι) (fun _ => -1 / 4) b y

theorem labeledGradient_gaussPot {ι : Type*} [Fintype ι] {s : ι → Config d N → ℝ}
    (hs : ∀ j, IsSmoothTest (s j)) (b y : ι → ℝ) (X : Config d N) :
    labeledGradient (gaussPot b s y) (isSmoothTest_gaussPot hs b y) X =
      ∑ j, (2 * (-1 / 4) * b j * (b j * s j X - y j)) • labeledGradient (s j) (hs j) X :=
  labeledGradient_quad hs (gconst ι) (fun _ => -1 / 4) b y X

theorem exp_gaussPot_sq {ι : Type*} [Fintype ι] (b : ι → ℝ) (s : ι → Config d N → ℝ)
    (y : ι → ℝ) (X : Config d N) :
    Real.exp (gaussPot b s y X) ^ 2 = gk (fun j => b j * s j X) y :=
  exp_sq_eq_gk _ _

theorem bm_inner_labeledGradient {f g : Config d N → ℝ} (hf : IsSmoothTest f)
    (hg : IsSmoothTest g) :
    BM (fun X => inner ℝ (labeledGradient f hf X) (labeledGradient g hg X)) := by
  obtain ⟨C1, hC1⟩ := exists_bound_labeledGradient hf
  obtain ⟨C2, hC2⟩ := exists_bound_labeledGradient hg
  refine ⟨(measurable_labeledGradient hf).inner (measurable_labeledGradient hg), C1 * C2,
    fun X => ?_⟩
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hC1 X) (hC2 X) (norm_nonneg _) ((norm_nonneg _).trans (hC1 X)))

/-! ### One channel -/

/-- **Transfer at the empirical law.** For any centres `c_j`. -/
theorem channel_step (hN : 0 < N) {S K : Torus d → ℝ} (hSm : Measurable S)
    (hS0 : ∀ x, 0 ≤ S x) (hKc : Continuous K) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) {φ : ι → Torus d → ℝ}
    (hφc : ∀ j, Continuous (φ j)) {c₀ : ℝ}
    (hK : ∀ x x', K (x - x') = c₀ + ∑ j, lam j * φ j x * φ j x')
    (hs : ∀ j, IsSmoothTest (featSum (N := N) φ j)) {L : ℝ}
    (hL : ∀ X v, ∑ j, lam j * inner ℝ (labeledGradient _ (hs j) X) v ^ 2 ≤ N * L ^ 2 * ‖v‖ ^ 2)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) {η : ℝ} (hη : 0 < η)
    (hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw S K β q r)] (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw S K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw S K β q r +
          D * ∫ X, u X ^ 2 ∂tiltLaw S K β q r))
    [hP : IsProbabilityMeasure (repLaw (fun z => S z + K z) β q)]
    (u : Config d N → ℝ) (hu : IsSmoothTest u) (c : ι → ℝ) :
    entR (repLaw (fun z => S z + K z) β q) (fun X => u X ^ 2) ≤
      (1 + η) * A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂repLaw (fun z => S z + K z) β q +
        D * ∫ X, u X ^ 2 ∂repLaw (fun z => S z + K z) β q +
        (1 + (1 + η⁻¹) * A * β * L ^ 2 / 2) * (β / (2 * N) * ∑ j, lam j *
          ∫ X, u X ^ 2 * (featSum φ j X - c j) ^ 2 ∂repLaw (fun z => S z + K z) β q) := by
  set P := repLaw (fun z => S z + K z) β q
  have hu2 : BM (fun X => u X ^ 2) := bm_sq (bm_of_isSmoothTest hu)
  have hc2 : 0 ≤ 1 + (1 + η⁻¹) * A * β * L ^ 2 / 2 := by
    have : 0 ≤ (1 + η⁻¹) * A * β * L ^ 2 / 2 := by
      have := inv_pos.2 hη
      positivity
    linarith
  have hE0 : 0 ≤ (1 + η) * A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂P :=
    mul_nonneg (mul_nonneg (by linarith) hA) (integral_nonneg fun _ => sq_nonneg _)
  have hD0 : 0 ≤ D * ∫ X, u X ^ 2 ∂P := mul_nonneg hD (integral_nonneg fun _ => sq_nonneg _)
  have hM0 : 0 ≤ β / (2 * N) * ∑ j, lam j * ∫ X, u X ^ 2 * (featSum φ j X - c j) ^ 2 ∂P :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (hlam j)
      (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hcM := mul_nonneg hc2 hM0
  rcases (integral_nonneg (μ := P) fun X => sq_nonneg (u X)).eq_or_lt with h0 | hpos
  · have hae : (fun X => u X ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun X => sq_nonneg (u X)) hu2.integrable).1 h0.symm
    have hlog : ∫ X, u X ^ 2 * Real.log (u X ^ 2) ∂P = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae.mono fun X hX => by
        simp only [Pi.zero_apply] at hX; simp [hX])]
      simp
    have : entR P (fun X => u X ^ 2) = 0 := by
      unfold entR; rw [hlog, ← h0]; simp
    rw [this]; linarith
  · set r := empMeasure P (fun X => u X ^ 2)
    have : IsProbabilityMeasure r :=
      isProbabilityMeasure_empMeasure hN hu2 (fun X => sq_nonneg _) hpos
    have : IsProbabilityMeasure (tiltLaw S K β q r) :=
      isProbabilityMeasure_tiltLaw hSm hS0 hKc hβ hqm (fun i => ae_of_all _ (hq0 i)) hq1 r
    have ht := tilt_transfer hN hSm hKc hβ hqm hq0 hq1 hlam hφc hK hs hL hA hD hη r (hQ r) u hu
    have hρ : ∀ j, (N : ℝ) * ∫ y, φ j y ∂r =
        (∫ X, u X ^ 2 * featSum φ j X ∂P) / ∫ X, u X ^ 2 ∂P := fun j => by
      rw [integral_empMeasure hu2 (fun X => sq_nonneg _) (hφc j)]
      unfold featSum
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
    have hi : ∀ j, Integrable (fun X => lam j *
        (u X ^ 2 * (featSum φ j X - N * ∫ y, φ j y ∂r) ^ 2)) P := fun j =>
      ((hu2.mul (((bm_featSum hφc j).sub (BM.const _)).pow 2)).const_mul _).integrable
    have hsplit : ∫ X, u X ^ 2 * tiltPot β lam φ (fun j => ∫ y, φ j y ∂r) X ∂P =
        β / (2 * N) * ∑ j, lam j * ∫ X, u X ^ 2 * (featSum φ j X - N * ∫ y, φ j y ∂r) ^ 2 ∂P := by
      calc _ = ∫ X, β / (2 * N) * ∑ j, lam j *
            (u X ^ 2 * (featSum φ j X - N * ∫ y, φ j y ∂r) ^ 2) ∂P := by
            refine integral_congr_ae (ae_of_all _ fun X => ?_)
            simp only [tiltPot, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]
            simp_rw [integral_const_mul]
    have hle : ∫ X, u X ^ 2 * tiltPot β lam φ (fun j => ∫ y, φ j y ∂r) X ∂P ≤
        β / (2 * N) * ∑ j, lam j * ∫ X, u X ^ 2 * (featSum φ j X - c j) ^ 2 ∂P := by
      rw [hsplit]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (hlam j)) (by positivity)
      rw [hρ j]
      exact integral_wmean_le hu2 (bm_featSum hφc j) hpos (c j)
    have := mul_le_mul_of_nonneg_left hle hc2
    linarith

end UniformLSI.Lib.SmoothTransfer
