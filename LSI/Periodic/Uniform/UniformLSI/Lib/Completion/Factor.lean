module

public import Mathlib
public import UniformLSI.Lib.Completion.Lsi
public import UniformLSI.Lib.CoreFact.Main

/-!
# `prop:common-completion`

The factorization half: the tilted references `q_{i,r}` of the core laws are bounded by a
constant `Q₊` depending only on `d, s, a, p, B, q₊` (lower bound and `L¹` bound of `K_R`,
preserved by the heat flow, and a Jensen-type lower bound on the normalizer), so the entropy
factorization of the short core (`CoreFact.core_factorization`) applies with `Qp = Q₊`.
Combined with `completion_lsi`.  Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.PosSplit
  UniformLSI.Lib.CondPI UniformLSI.Lib.Reveal UniformLSI.Lib.Kernel

variable {d N : ℕ}

theorem heatSmooth_add_const {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) (c : ℝ)
    (ε : ℝ≥0) : heatSmooth (fun x => G x + c) ε = fun x => heatSmooth G ε x + c := by
  by_cases hε : 0 < (ε : ℝ)
  · rw [heatSmooth_of_pos _ hε, heatSmooth_of_pos _ hε]
    funext z
    have h1 := integrable_hk_sub_mul hGi hε z
    have h2 : Integrable (fun w => hk d ε (z - w) * c) (torusHaar d) :=
      (integrable_hk_sub hε z).mul_const c
    have e : (fun w => hk d ε (z - w) * (G w + c)) =
        fun w => hk d ε (z - w) * G w + hk d ε (z - w) * c := funext fun w => mul_add _ _ _
    rw [e, integral_add h1 h2, integral_mul_const, integral_hk_sub hε z, one_mul]
  · rw [heatSmooth_of_not_pos _ hε, heatSmooth_of_not_pos _ hε]

/-- `∫ (K * r) dm = ∫ K dm` for continuous `K` and a probability measure `r`. -/
theorem integral_convMeas {K : Torus d → ℝ} (hKc : Continuous K) (r : Measure (Torus d))
    [IsProbabilityMeasure r] :
    ∫ x, convMeas K r x ∂torusHaar d = ∫ x, K x ∂torusHaar d := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  have hint : Integrable (Function.uncurry fun x y => K (x - y)) ((torusHaar d).prod r) :=
    Integrable.of_bound (hKc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM _)
  unfold convMeas
  rw [integral_integral_swap hint]
  simp_rw [integral_sub_right_eq_self (fun x => K x)]
  simp

/-- Upper bound on the tilted reference from a lower bound and the mean of `K`. -/
theorem tiltRef_le {K : Torus d → ℝ} (hKc : Continuous K) {c₀ L : ℝ} (hc₀ : 0 ≤ c₀)
    (hK0 : ∀ x, -c₀ ≤ K x) (hKint : ∫ x, K x ∂torusHaar d ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} {qhi : ℝ}
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ qhi)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (r : Measure (Torus d)) [IsProbabilityMeasure r]
    (i : Fin N) :
    ∀ᵐ x ∂torusHaar d, tiltRef K β q r i x ≤ qhi * Real.exp (β * (c₀ + qhi * (L + c₀))) := by
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x := fun i => (hqb i).mono fun _ hx => hx.1
  have hqi := SmoothTransfer.integrable_of_integral_eq_one (hq1 i)
  have hqhi : 0 ≤ qhi := by
    obtain ⟨x, hx⟩ := (hqb i).exists
    exact hx.1.trans hx.2
  set c := convMeas K r with hc
  have hcc : Continuous c := continuous_convMeas hKc r
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  have hcM : ∀ x, |c x| ≤ M := abs_convMeas_le hKc hM r
  have hci : Integrable c (torusHaar d) :=
    Integrable.of_bound hcc.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hcM x)
  have hclo : ∀ x, -c₀ ≤ c x := by
    intro x
    have hi : Integrable (fun y => K (x - y)) r :=
      Integrable.of_bound (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM _)
    have h := integral_mono (integrable_const (-c₀)) hi fun y => hK0 (x - y)
    simpa [hc, convMeas] using h
  have hqc : Integrable (fun x => q i x * c x) (torusHaar d) :=
    hqi.mul_bdd (c := M) hcc.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hcM x)
  set m := ∫ x, q i x * c x ∂torusHaar d with hm
  -- `m ≤ q₊ (L + c₀)`
  have hmle : m ≤ qhi * (L + c₀) := by
    have h1 : m ≤ ∫ x, qhi * (c x + c₀) ∂torusHaar d := by
      refine integral_mono_ae hqc ((hci.add (integrable_const c₀)).const_mul qhi) ?_
      filter_upwards [hqb i] with x hx
      have := hclo x
      nlinarith [hx.1, hx.2]
    have e : ∫ x, qhi * (c x + c₀) ∂torusHaar d = qhi * (∫ x, K x ∂torusHaar d + c₀) := by
      rw [integral_const_mul, integral_add hci (integrable_const c₀), hc, integral_convMeas hKc r]
      simp
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hqhi)
  -- Jensen-type lower bound on the normalizer
  set Z := ∫ z, q i z * Real.exp (-β * c z) ∂torusHaar d with hZ
  set a := -β * m with ha
  have hZlo : Real.exp a ≤ Z := by
    have hL : Integrable (fun x => Real.exp a * q i x + (-(β * Real.exp a)) * (q i x * c x) +
        (β * m * Real.exp a) * q i x) (torusHaar d) :=
      ((hqi.const_mul _).add (hqc.const_mul _)).add (hqi.const_mul _)
    have hle := integral_mono_ae hL (integrable_mul_exp_convMeas hKc β hqi r) (by
      filter_upwards [hq0 i] with x hx
      have h := Real.add_one_le_exp (-β * c x - a)
      calc Real.exp a * q i x + (-(β * Real.exp a)) * (q i x * c x) +
            (β * m * Real.exp a) * q i x
          = Real.exp a * q i x * (-β * c x - a + 1) := by rw [ha]; ring
        _ ≤ Real.exp a * q i x * Real.exp (-β * c x - a) :=
            mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos a).le hx)
        _ = q i x * Real.exp (-β * convMeas K r x) := by
            rw [mul_comm (Real.exp a) (q i x), mul_assoc, ← Real.exp_add, hc]
            congr 2
            ring)
    have hI1 : Integrable (fun x => Real.exp a * q i x + (-(β * Real.exp a)) * (q i x * c x))
        (torusHaar d) := (hqi.const_mul _).add (hqc.const_mul _)
    rw [integral_add hI1 (hqi.const_mul _), integral_add (hqi.const_mul _) (hqc.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hq1 i, ← hm] at hle
    calc Real.exp a = Real.exp a * 1 + -(β * Real.exp a) * m + β * m * Real.exp a * 1 := by ring
      _ ≤ Z := hle
  have hZpos : 0 < Z := (Real.exp_pos a).trans_le hZlo
  filter_upwards [hqb i] with x hx
  show q i x * Real.exp (-β * c x) / Z ≤ _
  have hnum : q i x * Real.exp (-β * c x) ≤ qhi * Real.exp (β * c₀) := by
    refine mul_le_mul hx.2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hqhi
    have := hclo x
    nlinarith
  calc q i x * Real.exp (-β * c x) / Z ≤ qhi * Real.exp (β * c₀) / Real.exp a :=
        div_le_div₀ (mul_nonneg hqhi (Real.exp_pos _).le) hnum (Real.exp_pos a) hZlo
    _ = qhi * Real.exp (β * c₀ + β * m) := by
        rw [mul_div_assoc, ← Real.exp_sub, ha]
        congr 2
        ring
    _ ≤ qhi * Real.exp (β * (c₀ + qhi * (L + c₀))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hqhi
        have := mul_le_mul_of_nonneg_left hmle hβ
        nlinarith

/-- **`prop:common-completion`.** There is `R ∈ (0, 1/16]`, depending only on `d, s, a, p, B, q₊`,
such that (i) the core laws for `ε ≤ R²` over the enlarged family satisfy the entropy
factorization (3.6), and (ii) a common defective core LSI over that family implies the root's LSI
conjunct at all heat times. -/
theorem common_completion (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 16 ∧
      (∃ Cat : ℝ, 1 ≤ Cat ∧
        ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
        ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
        (∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ qhi) →
        (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
        ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
          [IsProbabilityMeasure (coreLaw d s a p R ε β q r)]
          (F : Config d N → ℝ≥0) (hFm : Measurable F),
          Integrable (fun X => (F X : ℝ)) (coreLaw d s a p R ε β q r) →
          entropyExt (coreLaw d s a p R ε β q r) F hFm.aemeasurable ≤
            ENNReal.ofReal Cat *
              ∑ i : Fin N, ∫⁻ xA, condEnt (X := fun _ : Fin N => Torus d)
                  (coreLaw d s a p R ε β q r) F hFm {i}ᶜ xA
                ∂(splitMeasure (X := fun _ : Fin N => Torus d)
                    (coreLaw d s a p R ε β q r) {i}ᶜ).fst) ∧
      ∀ Acore Dcore : ℝ, CoreDefectiveLSI d s a p B qlo qhi R Acore Dcore →
        ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
          ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
            ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
            ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
            let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q
              hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
            ∃ _ : IsProbabilityMeasure P,
            ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
              (f, v) ∈ gradientGraphClosure P →
              entropyExt P (fun X => ‖f X‖₊ ^ 2)
                  ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
                ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c₀, c₁, hc₀, hc₁, hb⟩ := long_bounds d s a hd hs hsd' ha p hp
  set B' := max B 0 with hB'
  set Q' := max qhi 0 with hQ'
  set Qp := Q' * Real.exp (B' * (c₀ + Q' * (c₁ + c₀))) with hQp
  obtain ⟨R, hR, hR16, Cat, hCat, hfact⟩ :=
    CoreFact.core_factorization d s a hd hs hsd' ha p hp B Qp
  refine ⟨R, hR, hR16, ⟨Cat, hCat, ?_⟩, fun Acore Dcore hcore =>
    completion_lsi d hd s a B qlo qhi hs hsd ha hqlo p hp hR hcore⟩
  intro N β hβ hβB ε hεR q hqm hqb hq1 r _ hP F hFm hFi
  obtain ⟨hlo, hL1⟩ := hb R hR hR16
  set KR := longKernel d s a p R with hKR
  set K := heatSmooth KR ε with hK
  have hKRi : Integrable KR (torusHaar d) := integrable_longKernel a hsd' p R
  have hKc : Continuous K := by
    by_cases hε : 0 < (ε : ℝ)
    · exact continuous_heatSmooth hKRi hε
    · rw [hK, heatSmooth_of_not_pos _ hε]
      exact continuous_longKernel hsd' p hR hd1
  have hG0 : ∀ x, 0 ≤ KR x + c₀ := fun x => by linarith [hlo x]
  have hGm : Measurable fun x => KR x + c₀ :=
    (continuous_longKernel hsd' p hR hd1).measurable.add_const c₀
  have hGi : Integrable (fun x => KR x + c₀) (torusHaar d) := hKRi.add (integrable_const c₀)
  have hadd := heatSmooth_add_const hKRi c₀ ε
  have hK0 : ∀ x, -c₀ ≤ K x := fun x => by
    have h := heatSmooth_nonneg (G := fun x => KR x + c₀) hG0 ε x
    rw [hadd] at h
    simp only [hK]
    linarith
  have hKi : Integrable K (torusHaar d) := by
    obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
    exact Integrable.of_bound hKc.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hKint : ∫ x, K x ∂torusHaar d ≤ c₁ := by
    have h := integral_heatSmooth hGm hG0 hGi ε
    rw [hadd, integral_add hKi (integrable_const c₀), integral_add hKRi (integrable_const c₀)]
      at h
    have h2 : ∫ x, KR x ∂torusHaar d ≤ ∫ x, |KR x| ∂torusHaar d :=
      integral_mono hKRi hKRi.abs fun x => le_abs_self _
    linarith
  have hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x := fun i => (hqb i).mono fun _ hx => hx.1
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hbd : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ tiltRef K β q r i x ∧ tiltRef K β q r i x ≤ Qp := by
    intro i
    have hqhi : 0 ≤ qhi := by
      obtain ⟨x, hx⟩ := (hqb i).exists
      exact hx.1.trans hx.2
    have hQ'e : Q' = qhi := max_eq_left hqhi
    filter_upwards [tiltRef_nonneg_ae hKc β hq0 hq1 r i,
      tiltRef_le hKc hc₀ hK0 hKint hβ hqb hq1 r i] with x h0 h1
    refine ⟨h0, h1.trans ?_⟩
    rw [hQp, hQ'e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hqhi
    have : 0 ≤ c₀ + qhi * (c₁ + c₀) := by positivity
    exact mul_le_mul_of_nonneg_right hβB' this
  exact hfact N β hβ hβB ε hεR (tiltRef K β q r) (measurable_tiltRef hKc β hqm r) hbd
    (integral_tiltRef hKc β hqm hq0 hq1 r) (coreLaw d s a p R ε β q r) rfl F hFm hFi

end UniformLSI.Lib.Completion

end
