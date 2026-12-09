module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Channel

/-!
# The channel average

Integrating `channel_step` for `u_y = f e^{G_y}` over `y ∈ ℝ^ι` against Lebesgue measure, with
centres `c_j(y) = √N y_j / τ_j`, gives for every smooth `f` and widths `τ_j > 0`
`Ent_P(f²) ≤ (1+η) A 𝓔_P(f) + D P(f²) + ((1+η) A/4 Σ τ_j² g_j + c₂ β/2 Σ λ_j/τ_j²) P(f²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState UniformLSI.Lib.LSI

variable {d N : ℕ}

/-- **Channel average.** -/
theorem channel_core (hN : 0 < N) {S K : Torus d → ℝ} (hSm : Measurable S)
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
    (g : ι → ℝ) (hgr : ∀ j X, ‖labeledGradient _ (hs j) X‖ ^ 2 ≤ N * g j)
    (τ : ι → ℝ) (hτ : ∀ j, 0 < τ j) (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    entR (repLaw (fun z => S z + K z) β q) (fun X => f X ^ 2) ≤
      (1 + η) * A * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (fun z => S z + K z) β q +
        D * ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q +
        ((1 + η) * A / 4 * ∑ j, τ j ^ 2 * g j +
          (1 + (1 + η⁻¹) * A * β * L ^ 2 / 2) * β / 2 * ∑ j, lam j / τ j ^ 2) *
          ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q := by
  classical
  set P := repLaw (fun z => S z + K z) β q
  set c₂ := 1 + (1 + η⁻¹) * A * β * L ^ 2 / 2 with hc₂
  have hc2 : 0 ≤ c₂ := by
    have : 0 ≤ (1 + η⁻¹) * A * β * L ^ 2 / 2 := by
      have := inv_pos.2 hη
      positivity
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNr.le
  obtain ⟨b, hb⟩ : ∃ b : ι → ℝ, b = fun j => τ j / Real.sqrt N := ⟨_, rfl⟩
  have hμ : Measurable fun (X : Config d N) (j : ι) => b j * featSum φ j X :=
    measurable_pi_iff.2 fun j => (bm_featSum hφc j).1.const_mul _
  have hfb := bm_of_isSmoothTest hf
  have hf2 : BM fun X => f X ^ 2 := bm_sq hfb
  have hG : ∀ y, IsSmoothTest (gaussPot b (featSum φ) y) := fun y => isSmoothTest_gaussPot hs b y
  have hu : ∀ y, IsSmoothTest (fun X => f X * Real.exp (gaussPot b (featSum φ) y X)) :=
    fun y => isSmoothTest_mul_exp hf (hG y)
  obtain ⟨J, hJ⟩ : ∃ J : (Config d N → ℝ) → (Config d N → ι → ℝ) →
      (Config d N → ι → ι → ℝ) → (ι → ℝ) → ℝ, ∀ α β γ y, J α β γ y =
        ∫ X, gk (fun j => b j * featSum φ j X) y * qf (α X) (β X) (γ X)
          (y - fun j => b j * featSum φ j X) ∂P := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨β1, hβ1⟩ : ∃ β1 : Config d N → ι → ℝ, β1 = fun X j =>
      f X * b j * inner ℝ (labeledGradient f hf X) (labeledGradient _ (hs j) X) := ⟨_, rfl⟩
  obtain ⟨γ1, hγ1⟩ : ∃ γ1 : Config d N → ι → ι → ℝ, γ1 = fun X j l =>
      f X ^ 2 * (b j * b l / 4) *
        inner ℝ (labeledGradient _ (hs j) X) (labeledGradient _ (hs l) X) := ⟨_, rfl⟩
  obtain ⟨γ3, hγ3⟩ : ∃ γ3 : Config d N → ι → ι → ℝ, γ3 = fun X j l =>
      (if j = l then lam j * N / τ j ^ 2 else 0) * f X ^ 2 := ⟨_, rfl⟩
  -- pointwise identities
  have hu2 : ∀ y X, (f X * Real.exp (gaussPot b (featSum φ) y X)) ^ 2 =
      gk (fun j => b j * featSum φ j X) y * f X ^ 2 := fun y X => by
    rw [mul_pow, exp_gaussPot_sq]; ring
  have P1 : ∀ y X, ‖labeledGradient _ (hu y) X‖ ^ 2 =
      gk (fun j => b j * featSum φ j X) y * qf (‖labeledGradient f hf X‖ ^ 2) (β1 X) (γ1 X)
        (y - fun j => b j * featSum φ j X) := fun y X => by
    subst hβ1 hγ1
    rw [labeledGradient_mul_exp hf (hG y), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      exp_gaussPot_sq, labeledGradient_gaussPot hs, norm_add_smul_sum_sq]
    congr 1
    unfold qf
    simp only [Pi.sub_apply]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have P0 : ∀ (H : Config d N → ℝ) y X,
      (f X * Real.exp (gaussPot b (featSum φ) y X)) ^ 2 * H X =
        gk (fun j => b j * featSum φ j X) y * qf (f X ^ 2 * H X) (fun _ => 0) (fun _ _ => 0)
          (y - fun j => b j * featSum φ j X) := fun H y X => by
    rw [hu2]; simp [qf]; ring
  have P3 : ∀ y X, ∑ j, lam j * ((f X * Real.exp (gaussPot b (featSum φ) y X)) ^ 2 *
      (featSum φ j X - Real.sqrt N * y j / τ j) ^ 2) =
        gk (fun j => b j * featSum φ j X) y * qf 0 (fun _ => 0) (γ3 X)
          (y - fun j => b j * featSum φ j X) := fun y X => by
    subst hγ3 hb
    rw [hu2]
    unfold qf
    simp only [Pi.sub_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [sum_sum_diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hτj := (hτ j).ne'
    have e : featSum φ j X - Real.sqrt N * y j / τ j =
        -(Real.sqrt N / τ j) * (y j - τ j / Real.sqrt N * featSum φ j X) := by
      field_simp
      ring
    rw [e, mul_pow, neg_sq, div_pow, hsN2]
    ring
  -- the dual bound
  obtain ⟨Cf, -, hCf⟩ := hfb.exists_bound
  refine entR_le_of_dual P ((measurable_of_isSmoothTest hf).pow_const 2) (fun X => sq_nonneg _)
    (K := Cf ^ 2) (fun X => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2)
    fun h hhm hhb hh1 => ?_
  have hhB : BM h := ⟨hhm, hhb⟩
  have F0 := integral_integral_gk_qf (P := P) hμ (α := fun X => f X ^ 2 * h X)
    (β := fun _ _ => 0) (γ := fun _ _ _ => 0) (hf2.mul hhB) (fun _ => BM.const 0)
    (fun _ _ => BM.const 0)
  have F1 := integral_integral_gk_qf (P := P) hμ (α := fun X => ‖labeledGradient f hf X‖ ^ 2)
    (β := β1) (γ := γ1) (bm_normSq_labeledGradient hf)
    (fun j => by subst hβ1; exact (hfb.mul (BM.const (b j))).mul (bm_inner_labeledGradient hf (hs j)))
    (fun j l => by
      subst hγ1; exact (hf2.mul (BM.const _)).mul (bm_inner_labeledGradient (hs j) (hs l)))
  have F2 := integral_integral_gk_qf (P := P) hμ (α := fun X => f X ^ 2)
    (β := fun _ _ => 0) (γ := fun _ _ _ => 0) hf2 (fun _ => BM.const 0) (fun _ _ => BM.const 0)
  have F3 := integral_integral_gk_qf (P := P) hμ (α := fun _ => 0)
    (β := fun _ _ => 0) (γ := γ3) (BM.const 0) (fun _ => BM.const 0)
    (fun j l => by subst hγ3; exact hf2.const_mul _)
  simp only [← hJ] at F0 F1 F2 F3
  -- per-`y` bound
  have hy : ∀ y, J (fun X => f X ^ 2 * h X) (fun _ _ => 0) (fun _ _ _ => 0) y ≤
      (1 + η) * A * J (fun X => ‖labeledGradient f hf X‖ ^ 2) β1 γ1 y +
        D * J (fun X => f X ^ 2) (fun _ _ => 0) (fun _ _ _ => 0) y +
        c₂ * (β / (2 * N) * J (fun _ => 0) (fun _ _ => 0) γ3 y) := fun y => by
    have hstep := channel_step hN hSm hS0 hKc hβ hqm hq0 hq1 hlam hφc hK hs hL hA hD hη hQ _
      (hu y) (fun j => Real.sqrt N * y j / τ j)
    obtain ⟨Cu, -, hCu⟩ := (bm_of_isSmoothTest (hu y)).exists_bound
    have hent := integral_mul_le_entR P ((measurable_of_isSmoothTest (hu y)).pow_const 2)
      (fun X => sq_nonneg _) (K := Cu ^ 2)
      (fun X => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCu X) 2) h hhm hhb hh1
    have e0 : J (fun X => f X ^ 2 * h X) (fun _ _ => 0) (fun _ _ _ => 0) y =
        ∫ X, (f X * Real.exp (gaussPot b (featSum φ) y X)) ^ 2 * h X ∂P := by
      rw [hJ]; exact integral_congr_ae (ae_of_all _ fun X => (P0 h y X).symm)
    have e1 : ∫ X, ‖labeledGradient _ (hu y) X‖ ^ 2 ∂P =
        J (fun X => ‖labeledGradient f hf X‖ ^ 2) β1 γ1 y := by
      rw [hJ]; exact integral_congr_ae (ae_of_all _ fun X => P1 y X)
    have e2 : ∫ X, (f X * Real.exp (gaussPot b (featSum φ) y X)) ^ 2 ∂P =
        J (fun X => f X ^ 2) (fun _ _ => 0) (fun _ _ _ => 0) y := by
      rw [hJ]; exact integral_congr_ae (ae_of_all _ fun X => by simpa using P0 (fun _ => 1) y X)
    have e3 : ∑ j, lam j * ∫ X, (f X * Real.exp (gaussPot b (featSum φ) y X)) ^ 2 *
        (featSum φ j X - Real.sqrt N * y j / τ j) ^ 2 ∂P = J (fun _ => 0) (fun _ _ => 0) γ3 y := by
      rw [hJ, ← integral_congr_ae (ae_of_all _ fun X => P3 y X),
        integral_finsetSum _ fun j _ => (((bm_sq (bm_of_isSmoothTest (hu y))).mul
          (((bm_featSum hφc j).sub (BM.const _)).pow 2)).const_mul _).integrable]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [e0]
    rw [e1, e2, e3] at hstep
    exact hent.trans hstep
  -- integrate over `y`
  have iR : Integrable (fun y => (1 + η) * A * J (fun X => ‖labeledGradient f hf X‖ ^ 2) β1 γ1 y +
      D * J (fun X => f X ^ 2) (fun _ _ => 0) (fun _ _ _ => 0) y) :=
    (F1.1.const_mul _).add (F2.1.const_mul _)
  have iR3 : Integrable (fun y => c₂ * (β / (2 * N) * J (fun _ => 0) (fun _ _ => 0) γ3 y)) :=
    (F3.1.const_mul _).const_mul _
  have iRR : Integrable (fun y =>
      (1 + η) * A * J (fun X => ‖labeledGradient f hf X‖ ^ 2) β1 γ1 y +
        D * J (fun X => f X ^ 2) (fun _ _ => 0) (fun _ _ _ => 0) y +
        c₂ * (β / (2 * N) * J (fun _ => 0) (fun _ _ => 0) γ3 y)) := iR.add iR3
  have hint := integral_mono F0.1 iRR hy
  rw [integral_add iR iR3, integral_add (F1.1.const_mul _) (F2.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    F0.2, F1.2, F2.2, F3.2] at hint
  simp only [Finset.sum_const_zero, add_zero, zero_add] at hint
  -- evaluate the diagonal sums
  have hd3 : ∫ X, ∑ j, γ3 X j j ∂P = N * (∑ j, lam j / τ j ^ 2) * ∫ X, f X ^ 2 ∂P := by
    subst hγ3
    simp only [↓reduceIte]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only
    rw [← Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hT : 0 ≤ ∑ j, τ j ^ 2 * g j / 4 := Finset.sum_nonneg fun j _ => by
    have := hgr j 0
    have : 0 ≤ g j := by
      have h0 : 0 ≤ (N : ℝ) * g j := (sq_nonneg _).trans this
      exact nonneg_of_mul_nonneg_right (by linarith) hNr
    positivity
  have hd1 : ∫ X, (‖labeledGradient f hf X‖ ^ 2 + ∑ j, γ1 X j j) ∂P ≤
      ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P + (∑ j, τ j ^ 2 * g j / 4) * ∫ X, f X ^ 2 ∂P := by
    have i1 : Integrable (fun X => ‖labeledGradient f hf X‖ ^ 2) P :=
      (bm_normSq_labeledGradient hf).integrable
    have i2 : Integrable (fun X => (∑ j, τ j ^ 2 * g j / 4) * f X ^ 2) P :=
      (hf2.const_mul _).integrable
    rw [← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono_of_nonneg (ae_of_all _ fun X => ?_) (i1.add i2)
      (ae_of_all _ fun X => ?_)
    · subst hγ1
      beta_reduce
      refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
      rw [real_inner_self_eq_norm_sq]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (b j)])) (sq_nonneg _)
    · subst hγ1 hb
      beta_reduce
      refine add_le_add le_rfl ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [real_inner_self_eq_norm_sq]
      have hg := hgr j X
      have e : τ j / Real.sqrt N * (τ j / Real.sqrt N) / 4 = τ j ^ 2 / (4 * N) := by
        rw [div_mul_div_comm, ← sq, ← sq, hsN2]; ring
      rw [e]
      have h4 : τ j ^ 2 / (4 * N) * ‖labeledGradient (featSum φ j) (hs j) X‖ ^ 2 ≤
          τ j ^ 2 * g j / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg (τ j)]
      nlinarith [sq_nonneg (f X)]
  rw [hd3] at hint
  have hAη : 0 ≤ (1 + η) * A := mul_nonneg (by linarith) hA
  have k1 := mul_le_mul_of_nonneg_left hd1 hAη
  have k3 : c₂ * (β / (2 * N) * (N * (∑ j, lam j / τ j ^ 2) * ∫ X, f X ^ 2 ∂P)) =
      c₂ * β / 2 * (∑ j, lam j / τ j ^ 2) * ∫ X, f X ^ 2 ∂P := by
    field_simp
  have k4 : (1 + η) * A / 4 * ∑ j, τ j ^ 2 * g j = (1 + η) * A * ∑ j, τ j ^ 2 * g j / 4 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [k4]
  linear_combination hint + k1 + k3

/-- **Optimised channel bound** for a finite-feature kernel with `λ_j > 0` and
`|∇s_j|² ≤ N κ_j²`: the defect is `Σ_j κ_j √λ_j · √((1+η) A β/2 · c₂)`. -/
theorem channel_opt (hN : 0 < N) {S K : Torus d → ℝ} (hSm : Measurable S)
    (hS0 : ∀ x, 0 ≤ S x) (hKc : Continuous K) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {φ : ι → Torus d → ℝ}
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
    (kk : ι → ℝ) (hkk : ∀ j, 0 < kk j)
    (hgr : ∀ j X, ‖labeledGradient _ (hs j) X‖ ^ 2 ≤ N * kk j ^ 2)
    (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    entR (repLaw (fun z => S z + K z) β q) (fun X => f X ^ 2) ≤
      (1 + η) * A * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (fun z => S z + K z) β q +
        D * ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q +
        (∑ j, kk j * Real.sqrt (lam j)) *
          Real.sqrt ((1 + η) * A * β / 2 * (1 + (1 + η⁻¹) * A * β * L ^ 2 / 2)) *
          ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q := by
  have hc2 : 0 ≤ 1 + (1 + η⁻¹) * A * β * L ^ 2 / 2 := by
    have : 0 ≤ (1 + η⁻¹) * A * β * L ^ 2 / 2 := by
      have := inv_pos.2 hη
      positivity
    linarith
  have hDι : 0 ≤ ∑ j, kk j * Real.sqrt (lam j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hkk j).le (Real.sqrt_nonneg _)
  have hI : 0 ≤ ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q :=
    integral_nonneg fun _ => sq_nonneg _
  have hAη : 0 ≤ (1 + η) * A := mul_nonneg (by linarith) hA
  have hmain := le_add_two_sqrt_of_forall
    (a := (1 + η) * A / 4 * (∑ j, kk j * Real.sqrt (lam j)) *
      ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q)
    (b := (1 + (1 + η⁻¹) * A * β * L ^ 2 / 2) * β / 2 * (∑ j, kk j * Real.sqrt (lam j)) *
      ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q)
    (by positivity) (by positivity)
    (E := entR (repLaw (fun z => S z + K z) β q) fun X => f X ^ 2)
    (X := (1 + η) * A * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (fun z => S z + K z) β q +
      D * ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q) fun t ht => by
      have hτ : ∀ j, 0 < Real.sqrt (t * Real.sqrt (lam j) / kk j) := fun j =>
        Real.sqrt_pos.2 (div_pos (mul_pos ht (Real.sqrt_pos.2 (hlam j))) (hkk j))
      have hτ2 : ∀ j, Real.sqrt (t * Real.sqrt (lam j) / kk j) ^ 2 =
          t * Real.sqrt (lam j) / kk j := fun j =>
        Real.sq_sqrt (div_pos (mul_pos ht (Real.sqrt_pos.2 (hlam j))) (hkk j)).le
      have hc := channel_core hN hSm hS0 hKc hβ hqm hq0 hq1 (fun j => (hlam j).le) hφc hK hs hL
        hA hD hη hQ (fun j => kk j ^ 2) hgr _ hτ f hf
      have e1 : ∑ j, Real.sqrt (t * Real.sqrt (lam j) / kk j) ^ 2 * kk j ^ 2 =
          t * ∑ j, kk j * Real.sqrt (lam j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hτ2]
        have := (hkk j).ne'
        field_simp
      have e2 : ∑ j, lam j / Real.sqrt (t * Real.sqrt (lam j) / kk j) ^ 2 =
          (∑ j, kk j * Real.sqrt (lam j)) / t := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hτ2]
        have h1 := (hkk j).ne'
        have h2 := (Real.sqrt_pos.2 (hlam j)).ne'
        have h3 := ht.ne'
        have h4 := Real.sq_sqrt (hlam j).le
        generalize Real.sqrt (lam j) = σ at h2 h4 ⊢
        rw [← h4]
        field_simp
      rw [e1, e2] at hc
      refine hc.trans (le_of_eq ?_)
      field_simp
      ring
  refine hmain.trans (le_of_eq ?_)
  generalize ∑ j, kk j * Real.sqrt (lam j) = Dι at hDι ⊢
  generalize ∫ X, f X ^ 2 ∂repLaw (fun z => S z + K z) β q = I at hI ⊢
  have e : (1 + η) * A / 4 * Dι * I * ((1 + (1 + η⁻¹) * A * β * L ^ 2 / 2) * β / 2 * Dι * I) =
      (Dι * I / 2) ^ 2 * ((1 + η) * A * β / 2 * (1 + (1 + η⁻¹) * A * β * L ^ 2 / 2)) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end UniformLSI.Lib.SmoothTransfer
