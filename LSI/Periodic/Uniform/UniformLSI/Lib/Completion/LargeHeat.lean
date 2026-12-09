module

public import Mathlib
public import UniformLSI.Lib.Completion.ProdLSI
public import UniformLSI.Lib.Completion.HeatFacts
public import UniformLSI.Lib.Completion.Defs

/-!
# `prop:common-completion#large-heat`

For `ε ≥ R²` apply smooth transfer with `S = 0`, `K = g_ε`: the norms of `g_ε` are bounded by
those of `g_{R²}`, and the tilted references are uniformly bounded above and below, so the
product laws satisfy the tensorized one-particle LSI by bounded comparison with Haar
(`prod_lsi`).  Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ComplexOrder

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.Kernel
  UniformLSI.Lib.GroundState

variable {d : ℕ}

/-- **Defective LSI for interaction-free tilted laws** with a bounded tilt kernel: the
hypothesis `hQ` of `smooth_transfer` with `S = 0`. -/
theorem zero_tilt_lsi :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {d N : ℕ} {K : Torus d → ℝ} (_hKc : Continuous K) {M : ℝ}
      (_hKM : ∀ x, |K x| ≤ M) {B β : ℝ} (_hβ : 0 ≤ β) (_hβB : β ≤ B)
      {q : Fin N → Torus d → ℝ} (_hqm : ∀ i, Measurable (q i)) {qlo qhi : ℝ} (_hqlo : 0 < qlo)
      (_hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi)
      (_hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
      (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw (fun _ => (0 : ℝ)) K β q r)]
      (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (tiltLaw (fun _ => (0 : ℝ)) K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (C₀ * (max (|qhi| * Real.exp (2 * max B 0 * max M 0))
            (qlo * Real.exp (-2 * max B 0 * max M 0)) /
              (qlo * Real.exp (-2 * max B 0 * max M 0))) *
            ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw (fun _ => (0 : ℝ)) K β q r +
          0 * ∫ X, u X ^ 2 ∂tiltLaw (fun _ => (0 : ℝ)) K β q r) := by
  obtain ⟨C₀, hC₀, hC⟩ := prod_lsi
  refine ⟨C₀, hC₀, fun {d N} {K} hKc {M} hKM {B β} hβ hβB {q} hqm {qlo qhi} hqlo hqb hq1 r _ hT
    u hu => ?_⟩
  set B' := max B 0 with hB'
  set M' := max M 0 with hM'
  set lo := qlo * Real.exp (-2 * B' * M') with hlo
  set hi := max (|qhi| * Real.exp (2 * B' * M')) lo with hhi
  have hlo0 : 0 < lo := mul_pos hqlo (Real.exp_pos _)
  have hKM' : ∀ x, |K x| ≤ M' := fun x => (hKM x).trans (le_max_left _ _)
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hb := fun i => tiltRef_bounds hKc hKM' hβ hqm hqlo.le hqb hq1 r i
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x := fun i =>
    (hqb i).mono fun _ hx => hqlo.le.trans hx.1
  set ρ : Fin N → Torus d → ℝ := tiltRef K β q r with hρ
  set ρ' : Fin N → Torus d → ℝ := fun i x => max lo (min (ρ i x) hi) with hρ'
  have hρm : ∀ i, Measurable (ρ i) := measurable_tiltRef hKc β hqm r
  have hρ'm : ∀ i, Measurable (ρ' i) := fun i =>
    measurable_const.max ((hρm i).min measurable_const)
  have hρ'b : ∀ i x, lo ≤ ρ' i x ∧ ρ' i x ≤ hi := fun i x =>
    ⟨le_max_left _ _, max_le (le_max_right _ _) (min_le_right _ _)⟩
  have hae : ∀ i, ρ i =ᵐ[torusHaar d] ρ' i := by
    intro i
    filter_upwards [hb i] with x hx
    have h1 : lo ≤ ρ i x := by
      refine le_trans ?_ hx.1
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hqlo.le
      nlinarith
    have h2 : ρ i x ≤ hi := by
      refine le_trans hx.2 (le_trans ?_ (le_max_left _ _))
      calc qhi * Real.exp (2 * β * M') ≤ |qhi| * Real.exp (2 * β * M') :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |qhi| * Real.exp (2 * B' * M') :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg _)
    simp only [hρ']
    rw [min_eq_left h2, max_eq_right h1]
  have hρ'1 : ∀ i, ∫ x, ρ' i x ∂torusHaar d = 1 := fun i => by
    rw [← integral_congr_ae (hae i)]
    exact integral_tiltRef hKc β hqm hq0 hq1 r i
  have heq : tiltLaw (fun _ => (0 : ℝ)) K β q r = Measure.pi fun i => siteMeas (ρ' i) := by
    unfold tiltLaw
    rw [GlobalPI.repLaw_congr_ae _ β hae]
    exact repLaw_zero_eq_pi β ρ' hρ'm (fun i x => hlo0.le.trans (hρ'b i x).1)
      (fun i x => (hρ'b i x).2) hρ'1
  revert hT
  rw [heq]
  intro hT
  have h := hC ρ' hρ'm hlo0 hρ'b hρ'1 u hu
  rw [zero_mul, add_zero]
  exact h

/-- **`prop:common-completion#large-heat`.** -/
theorem large_heat (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (hqlo : 0 < qlo) {R : ℝ} (hR : 0 < R) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ N : ℕ, ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
      R ^ 2 ≤ (ε : ℝ) →
      ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
        ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
        ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
        let P := gibbsLaw s a hd hs hsd ha ε β hβ q
          hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
        ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
          (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (A * ‖v‖ ^ 2 + D * ‖f‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hC⟩ := zero_tilt_lsi
  set τ : ℝ≥0 := ⟨R ^ 2, sq_nonneg R⟩ with hτ
  have hτ0 : 0 < (τ : ℝ) := by show 0 < R ^ 2; positivity
  set M : ℝ := (∑' k, tailCoeff (d := d) (τ : ℝ) k + 1) *
    ∫ w, |kernel d s a hd hs hsd ha 0 w| ∂torusHaar d with hM
  set B' := max B 0 with hB'
  set M' := max M 0 with hM'
  set lo := qlo * Real.exp (-2 * B' * M') with hlo
  set A₀ : ℝ := C₀ * (max (|qhi| * Real.exp (2 * B' * M')) lo / lo) with hA₀
  have hlo0 : 0 < lo := mul_pos hqlo (Real.exp_pos _)
  have hA₀0 : 0 ≤ A₀ := mul_nonneg hC₀.le
    (div_nonneg (hlo0.le.trans (le_max_right _ _)) hlo0.le)
  set Dst := fourierDefect (kernel d s a hd hs hsd ha τ) with hDst
  set Lst := fourierLip (kernel d s a hd hs hsd ha τ) with hLst
  have hKFτ := kernel_fourierNonneg s a hd hs hsd ha τ
  have hKsτ := summable_kernel s a hd hs hsd ha hτ0
  have hDst0 : 0 ≤ Dst := tsum_nonneg fun k => by
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨2 * A₀, Dst * Real.sqrt (A₀ * B' + A₀ ^ 2 * B' ^ 2 * Lst ^ 2), by positivity,
    by positivity, fun N β hβ hβB ε hε q hqm hqb hq1 => ?_⟩
  intro P
  have hε0 : 0 < (ε : ℝ) := hτ0.trans_le hε
  have hτε : τ ≤ ε := NNReal.coe_le_coe.1 hε
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x := fun i =>
    (hqb i).mono fun _ hx => hqlo.le.trans hx.1
  set K := kernel d s a hd hs hsd ha ε with hK
  have hKc : Continuous K := continuous_kernel s a hd hs hsd ha hε0
  have hKM : ∀ x, |K x| ≤ M := fun x => abs_kernel_le s a hd hs hsd ha hτ0 hε x
  obtain ⟨hKs, hDle, hLle⟩ := fourier_mono hKFτ hKsτ (fcoef_kernel_nonneg s a hd hs hsd ha ε)
    (fcoef_kernel_anti s a hd hs hsd ha hτε)
  have hQ : ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (tiltLaw (fun _ => (0 : ℝ)) K β q r)] (u : Config d N → ℝ)
      (hu : IsSmoothTest u),
      entropyExt (tiltLaw (fun _ => (0 : ℝ)) K β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A₀ * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂tiltLaw (fun _ => (0 : ℝ)) K β q r +
          0 * ∫ X, u X ^ 2 ∂tiltLaw (fun _ => (0 : ℝ)) K β q r) := by
    intro r _ _ u hu
    exact hC hKc hKM hβ hβB hqm hqlo hqb hq1 r u hu
  have key := smooth_transfer (S := fun _ => (0 : ℝ)) (K := K) measurable_const
    (fun _ => le_rfl) hKc (fun x => GlobalPI.kernel_neg d s a hd hs hsd ha ε x)
    (kernel_fourierNonneg s a hd hs hsd ha ε) hKs hβ hqm hq0 hq1 hA₀0 le_rfl hQ
  have hPeq : repLaw (fun z => (fun _ => (0 : ℝ)) z + K z) β q = P := by
    show _ = repLaw (kernel d s a hd hs hsd ha ε) β q
    congr 1
    funext z
    simp [hK]
  rw [hPeq] at key
  obtain ⟨hP, hb⟩ := key
  refine ⟨hP, fun f v hfv => (hb f v hfv).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hL0 : 0 ≤ fourierLip K := Real.iSup_nonneg fun v => Real.sqrt_nonneg _
  have hD0 : 0 ≤ fourierDefect K := tsum_nonneg fun k => by
    split_ifs
    · exact le_rfl
    · positivity
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hsq : Real.sqrt (A₀ * β + A₀ ^ 2 * β ^ 2 * fourierLip K ^ 2) ≤
      Real.sqrt (A₀ * B' + A₀ ^ 2 * B' ^ 2 * Lst ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : A₀ * β ≤ A₀ * B' := mul_le_mul_of_nonneg_left hβB' hA₀0
    have h2 : β ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ hβ hβB' 2
    have h3 : fourierLip K ^ 2 ≤ Lst ^ 2 := pow_le_pow_left₀ hL0 hLle 2
    have h4 : A₀ ^ 2 * β ^ 2 * fourierLip K ^ 2 ≤ A₀ ^ 2 * B' ^ 2 * Lst ^ 2 := by
      gcongr
    linarith
  have hfn : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
  have hmain : fourierDefect K * Real.sqrt (A₀ * β + A₀ ^ 2 * β ^ 2 * fourierLip K ^ 2) ≤
      Dst * Real.sqrt (A₀ * B' + A₀ ^ 2 * B' ^ 2 * Lst ^ 2) :=
    mul_le_mul hDle hsq (Real.sqrt_nonneg _) hDst0
  nlinarith

end UniformLSI.Lib.Completion

end
